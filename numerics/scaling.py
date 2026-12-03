"""Paired-defect joint limit: e^(4K)=L and f=8/L^2, at fixed connected w."""
from concurrent.futures import ThreadPoolExecutor
import csv
from itertools import product
from pathlib import Path
import subprocess
import tempfile
import numpy as np

ROOT=Path(__file__).resolve().parent
def run(job):
    exe,tmp,L,rep=job;K=np.log(L)/4;seed=9300003+L*103+rep*1309
    p=tmp/f"{L}-{rep}.bin";n=16384
    subprocess.run([str(exe),str(L),str(K),".04","1",str(seed),"2048",str(n),str(rep%2),str(p)],check=True)
    x=np.fromfile(p,dtype=np.int8).reshape(n,-1);p.unlink();res=[]
    for m in (256,1024):
        v=x.reshape(-1,m,x.shape[1]).sum(1).var(0,ddof=1)/m
        t,b=v[:8].mean(),v[8:].mean()
        res.append((L,K,.04,rep,n,m,t,b,t*8/L**2+b*(1-8/L**2)))
    return res
if __name__=="__main__":
    (ROOT / "results").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        d=Path(d);exe=d/"sim"
        subprocess.run(["clang++","-std=c++17","-O3",str(ROOT/"checkerboard.cpp"),"-o",str(exe)],check=True)
        with (ROOT/"results"/"joint_scaling.csv").open("w",newline="") as out,ThreadPoolExecutor(4) as pool:
            wr=csv.writer(out);wr.writerow(["L","K","w","rep","sweeps","batch","tag_iat","background_iat","mean_site_iat"])
            for rr in pool.map(run,[(exe,d,L,r) for L,r in product([8,16,32,64,128,256],range(8))]):
                wr.writerows(rr);out.flush()
