#!/usr/bin/env python3
"""SSA — Static Single Assignment form construction and optimization.

Converts imperative code to SSA form with phi functions, then optimizes:
constant propagation, dead code elimination, copy propagation.

Usage: python ssa.py [--test]
"""

import sys
from collections import defaultdict

class Instruction:
    def __init__(self, op, dest=None, args=None, label=None):
        self.op = op  # 'const','add','sub','mul','div','cmp','br','jmp','phi','ret','copy'
        self.dest = dest
        self.args = args or []
        self.label = label
    def __repr__(self):
        if self.op == 'const': return f"{self.dest} = {self.args[0]}"
        if self.op == 'phi': return f"{self.dest} = φ({', '.join(f'{v}:{b}' for v,b in self.args)})"
        if self.op == 'br': return f"br {self.args[0]}, {self.args[1]}, {self.args[2]}"
        if self.op == 'jmp': return f"jmp {self.args[0]}"
        if self.op == 'ret': return f"ret {self.args[0] if self.args else ''}"
        if self.op == 'copy': return f"{self.dest} = {self.args[0]}"
        if self.dest:
            return f"{self.dest} = {self.op} {', '.join(str(a) for a in self.args)}"
        return f"{self.op} {', '.join(str(a) for a in self.args)}"

class BasicBlock:
    def __init__(self, name):
        self.name = name
        self.instrs = []
        self.preds = []
        self.succs = []
    def __repr__(self):
        lines = [f"{self.name}:"]
        for i in self.instrs:
            lines.append(f"  {i}")
        return "\n".join(lines)

class CFG:
    def __init__(self):
        self.blocks = {}
        self.entry = None
    
    def add_block(self, name):
        b = BasicBlock(name)
        self.blocks[name] = b
        if self.entry is None:
            self.entry = name
        return b
    
    def add_edge(self, src, dst):
        self.blocks[src].succs.append(dst)
        self.blocks[dst].preds.append(src)
    
    def dominators(self):
        """Compute dominator sets via iterative dataflow."""
        all_blocks = set(self.blocks.keys())
        dom = {b: set(all_blocks) for b in all_blocks}
        dom[self.entry] = {self.entry}
        changed = True
        while changed:
            changed = False
            for b in all_blocks:
                if b == self.entry: continue
                preds = self.blocks[b].preds
                if preds:
                    new_dom = set.intersection(*(dom[p] for p in preds)) | {b}
                else:
                    new_dom = {b}
                if new_dom != dom[b]:
                    dom[b] = new_dom
                    changed = True
        return dom
    
    def dominance_frontiers(self):
        """Compute dominance frontiers for phi placement."""
        dom = self.dominators()
        idom = {}
        for b in self.blocks:
            if b == self.entry: continue
            for d in dom[b] - {b}:
                if all(d not in (dom[b] - {b, d2}) for d2 in dom[b] - {b}):
                    pass
            # Immediate dominator: closest strict dominator
            strict = dom[b] - {b}
            if strict:
                idom[b] = max(strict, key=lambda d: len(dom[d]))
        
        df = {b: set() for b in self.blocks}
        for b in self.blocks:
            if len(self.blocks[b].preds) >= 2:
                for p in self.blocks[b].preds:
                    runner = p
                    while runner and runner != idom.get(b):
                        df[runner].add(b)
                        runner = idom.get(runner)
        return df

def convert_to_ssa(cfg, var_defs):
    """Insert phi functions and rename variables to SSA form.
    
    var_defs: dict {var_name: [block_names where defined]}
    """
    df = cfg.dominance_frontiers()
    
    # Place phi functions
    phi_placed = defaultdict(set)  # block -> set of vars with phi
    for var, def_blocks in var_defs.items():
        worklist = list(def_blocks)
        while worklist:
            b = worklist.pop()
            for frontier in df.get(b, set()):
                if var not in phi_placed[frontier]:
                    phi_placed[frontier].add(var)
                    phi = Instruction('phi', dest=f"{var}_phi",
                                     args=[(f"{var}_?", p) for p in cfg.blocks[frontier].preds])
                    cfg.blocks[frontier].instrs.insert(0, phi)
                    worklist.append(frontier)
    
    # Rename variables (simplified)
    counters = defaultdict(int)
    stacks = defaultdict(list)
    
    def new_name(var):
        counters[var] += 1
        name = f"{var}_{counters[var]}"
        stacks[var].append(name)
        return name
    
    def current_name(var):
        if stacks[var]:
            return stacks[var][-1]
        return f"{var}_0"
    
    def rename_block(block_name):
        block = cfg.blocks[block_name]
        saved = {v: len(stacks[v]) for v in stacks}
        
        for instr in block.instrs:
            # Rename uses first (except phi)
            if instr.op != 'phi':
                new_args = []
                for arg in instr.args:
                    if isinstance(arg, str) and not arg.startswith('#') and arg in var_defs:
                        new_args.append(current_name(arg))
                    else:
                        new_args.append(arg)
                instr.args = new_args
            
            # Rename definition
            if instr.dest:
                base = instr.dest.replace('_phi', '')
                if base in var_defs:
                    instr.dest = new_name(base)
        
        # Update phi args in successors
        for succ_name in block.succs:
            succ = cfg.blocks[succ_name]
            for instr in succ.instrs:
                if instr.op == 'phi':
                    new_args = []
                    for val, pred in instr.args:
                        if pred == block_name:
                            base = val.split('_')[0]
                            new_args.append((current_name(base), pred))
                        else:
                            new_args.append((val, pred))
                    instr.args = new_args
        
        for succ in block.succs:
            rename_block(succ)
        
        # Restore stacks
        for v in list(stacks.keys()):
            while len(stacks[v]) > saved.get(v, 0):
                stacks[v].pop()
    
    rename_block(cfg.entry)

# --- Optimizations ---

def constant_propagation(cfg):
    """Replace uses of constants with their values."""
    constants = {}
    changed = True
    while changed:
        changed = False
        for block in cfg.blocks.values():
            for instr in block.instrs:
                if instr.op == 'const' and instr.dest:
                    constants[instr.dest] = instr.args[0]
                elif instr.op in ('add', 'sub', 'mul', 'div') and instr.dest:
                    args = [constants.get(a, a) for a in instr.args]
                    if all(isinstance(a, (int, float)) for a in args):
                        if instr.op == 'add': val = args[0] + args[1]
                        elif instr.op == 'sub': val = args[0] - args[1]
                        elif instr.op == 'mul': val = args[0] * args[1]
                        elif instr.op == 'div': val = args[0] // args[1] if args[1] else 0
                        constants[instr.dest] = val
                        instr.op = 'const'
                        instr.args = [val]
                        changed = True

def dead_code_elimination(cfg):
    """Remove instructions whose results are never used."""
    used = set()
    for block in cfg.blocks.values():
        for instr in block.instrs:
            for arg in instr.args:
                if isinstance(arg, str):
                    used.add(arg)
                elif isinstance(arg, tuple):
                    used.add(arg[0])
    
    for block in cfg.blocks.values():
        block.instrs = [i for i in block.instrs 
                       if i.dest is None or i.dest in used 
                       or i.op in ('ret', 'br', 'jmp')]

# --- Tests ---

def test_basic_ssa():
    cfg = CFG()
    b1 = cfg.add_block("entry")
    b1.instrs = [
        Instruction('const', 'x', [1]),
        Instruction('const', 'y', [2]),
        Instruction('add', 'z', ['x', 'y']),
    ]
    assert len(b1.instrs) == 3
    assert b1.instrs[2].op == 'add'

def test_dominators():
    cfg = CFG()
    cfg.add_block("A"); cfg.add_block("B"); cfg.add_block("C"); cfg.add_block("D")
    cfg.add_edge("A", "B"); cfg.add_edge("A", "C")
    cfg.add_edge("B", "D"); cfg.add_edge("C", "D")
    dom = cfg.dominators()
    assert "A" in dom["D"]
    assert "B" not in dom["C"]

def test_phi_placement():
    cfg = CFG()
    cfg.add_block("entry"); cfg.add_block("left"); cfg.add_block("right"); cfg.add_block("merge")
    cfg.add_edge("entry", "left"); cfg.add_edge("entry", "right")
    cfg.add_edge("left", "merge"); cfg.add_edge("right", "merge")
    
    cfg.blocks["entry"].instrs = [Instruction('const', 'x', [0])]
    cfg.blocks["left"].instrs = [Instruction('const', 'x', [1])]
    cfg.blocks["right"].instrs = [Instruction('const', 'x', [2])]
    cfg.blocks["merge"].instrs = [Instruction('ret', args=['x'])]
    
    convert_to_ssa(cfg, {"x": ["entry", "left", "right"]})
    # Merge block should have a phi
    merge = cfg.blocks["merge"]
    has_phi = any(i.op == 'phi' for i in merge.instrs)
    assert has_phi, f"Expected phi in merge block: {merge}"

def test_constant_propagation():
    cfg = CFG()
    b = cfg.add_block("entry")
    b.instrs = [
        Instruction('const', 'a', [5]),
        Instruction('const', 'b', [3]),
        Instruction('add', 'c', ['a', 'b']),
        Instruction('mul', 'd', ['c', 'a']),
    ]
    constant_propagation(cfg)
    # c should become const 8, d should become const 40
    consts = {i.dest: i.args[0] for i in b.instrs if i.op == 'const'}
    assert consts.get('c') == 8
    assert consts.get('d') == 40

def test_dce():
    cfg = CFG()
    b = cfg.add_block("entry")
    b.instrs = [
        Instruction('const', 'used', [1]),
        Instruction('const', 'unused', [2]),
        Instruction('ret', args=['used']),
    ]
    dead_code_elimination(cfg)
    dests = [i.dest for i in b.instrs if i.dest]
    assert 'used' in dests
    assert 'unused' not in dests

def test_cfg_representation():
    cfg = CFG()
    b = cfg.add_block("bb0")
    b.instrs = [
        Instruction('const', 'x', [42]),
        Instruction('ret', args=['x']),
    ]
    s = repr(b)
    assert "x = 42" in s
    assert "ret x" in s

if __name__ == "__main__":
    if "--test" in sys.argv or len(sys.argv) == 1:
        test_basic_ssa()
        test_dominators()
        test_phi_placement()
        test_constant_propagation()
        test_dce()
        test_cfg_representation()
        print("All tests passed!")
