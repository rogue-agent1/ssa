#!/usr/bin/env python3
"""SSA (Static Single Assignment) form IR builder."""
import sys
class SSA:
    def __init__(self): self.instrs=[]; self.ver={}; self.counter=0
    def new_var(self,base):
        self.ver[base]=self.ver.get(base,0)+1
        return f"{base}_{self.ver[base]}"
    def emit(self,op,dst,*args):
        name=self.new_var(dst)
        self.instrs.append((name,op,list(args))); return name
    def show(self):
        for name,op,args in self.instrs:
            print(f"  {name} = {op} {', '.join(str(a) for a in args)}")
# Demo: compile "x = 1; y = x + 2; x = y * 3; z = x + y"
ssa=SSA()
x1=ssa.emit('const','x',1)
y1=ssa.emit('add','y',x1,2)
x2=ssa.emit('mul','x',y1,3)
z1=ssa.emit('add','z',x2,y1)
print("SSA Form:"); ssa.show()
print(f"\nNote: x has 2 versions (x_1, x_2) — no mutation!")
