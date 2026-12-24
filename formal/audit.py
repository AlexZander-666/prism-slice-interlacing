"""Check every primary declaration in the current flat Prism namespace."""
import re
from pathlib import Path
import sys

def need(ok,hint):
    if not ok:
        raise ValueError(hint)

def names():
    order=re.findall(r'^import Prism\.(\w+)$',Path("Prism.lean").read_text(),re.M)
    need(sorted(order)==sorted(p.stem for p in Path("Prism").glob("*.lean")),"module coverage")
    seen=set()
    ns=[]
    for mod in order:
        s=Path("Prism",mod+".lean").read_text()
        need(not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|sorryAx)\b',s),mod)
        need(re.findall(r"^namespace (.*)$",s,re.M)==["Prism"],"namespace "+mod)
        need(all(m in seen for m in re.findall(r"^import Prism\.(\w+)$",s,re.M)),mod)
        decl=re.findall(r"^(?:noncomputable )?(?:lemma|theorem|def|structure|abbrev|inductive) ([^\s(:]+)",s,re.M)
        need(decl,mod)
        ns.extend("Prism."+v for v in decl)
        seen.add(mod)
    need(len(ns)==len(set(ns)),"duplicate")
    return ns

def emit(ns):
    return "import Prism\n\n"+"".join("#check "+n+"\n#print axioms "+n+"\n" for n in ns)

def check(ns,s):
    need(s.strip().startswith("Executing lean -DwarningAsError=true Audit.lean\n"),"start")
    s=s.strip().split("\n",1)[1]
    for name in ns:
        need(s.startswith(name+" ") or s.startswith(name+"."),"type "+name)
        q=s.find("\n'"+name+"' ")
        need(q>=len(name) and ":" in s[:q] and "\n'" not in s[:q],"type boundary "+name)
        s=s[q+len(name)+4:]
        if s.startswith("does not depend on any axioms\n"):
            s=s.split("\n",1)[1]
        else:
            m=re.match(r"depends on axioms:\s*\[([^\]]*)\]\n",s)
            need(m is not None,"axiom boundary "+name)
            deps=[x.strip() for x in m.group(1).split(",")]
            need(all(x in {"propext","Classical.choice","Quot.sound"} for x in deps),name)
            need(len(set(deps))==len(deps),name)
            s=s[m.end():]
    need(s=="exit=0","final status")

if __name__=="__main__":
    ns=names()
    if sys.argv[1:]==["--prepare"]:
        Path("Audit.lean").write_text(emit(ns))
        print("auditing",len(ns),"declarations")
    else:
        need(Path("Audit.lean").read_text()==emit(ns),"audit source mismatch")
        raw=Path(sys.argv[1]).read_text()
        check(ns,raw)
        multi=raw.replace("propext, Classical.choice, Quot.sound","propext,\n Classical.choice,\n Quot.sound")
        check(ns,multi)
        for bad in [multi.replace("Quot.sound","sorryAx",1),multi.replace("]","",1),
                    multi.replace(ns[-1],"X.hidden",1),multi[:-4],multi+multi]:
            try:
                check(ns,bad)
            except ValueError:
                continue
            raise RuntimeError("bad audit was accepted")
        print("PASS",len(ns),"names, standard axiom sets, multiline audit and five corruptions")
