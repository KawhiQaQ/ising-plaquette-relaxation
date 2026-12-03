from concurrent.futures import ThreadPoolExecutor
import csv
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import numpy as np

ROOT=Path(__file__).resolve().parent
def run(args):
    binary,folder,K,count,spread,rep=args
    L=32; M=L**2//4; w=.04
    path=folder/f"{K}-{count}-{spread}-{rep}.bin"
    n=16384
    seed=890213+rep*37007+int(100*K)*173+count*19+spread
    subprocess.run([str(binary),str(L),str(K),str(w),"0",str(seed),"2048",str(n),str(rep%2),str(path),str(count),str(spread)],check=True)
    x=np.fromfile(path,dtype=np.int8).reshape(n,-1)
    path.unlink()
    m=min(32,4*count);f=count/M;rows=[]
    for b in (256,1024):
        v=x.reshape(-1,b,x.shape[1]).sum(axis=1).var(axis=0,ddof=1)/b
        vt=float(v[:m].mean()) if m else 0
        vb=float(v[m:].mean()) if m<len(v) else 0
        rows.append((L,K,w,count,int(spread),rep,b,f*vt+(1-f)*vb,vt if m else "",vb if m<len(v) else ""))
    return rows
if __name__=="__main__":
    (ROOT / "results").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d);exe=tmp/"checkerboard"
        subprocess.run(["clang++","-std=c++17","-O3",str(ROOT/"checkerboard.cpp"),"-o",str(exe)],check=True)
        jobs=[(exe,tmp,K,r,s,i) for K,r,s,i in product([.8,1.2,1.6],[0,2,8,32,128,256],range(2),range(6)) if r not in (0,256) or s==0]
        with (ROOT/"results"/"density.csv").open("w",newline="") as out,ThreadPoolExecutor(4) as pool:
            wr=csv.writer(out);wr.writerow(["L","K","w","even_tiles","dispersed","rep","batch","mean_site_iat","even_site_iat","odd_site_iat"])
            for rows in pool.map(run,jobs): wr.writerows(rows);out.flush()
