"""Exact color marginalization on a 4x4 torus and independent finite motif checks."""
import csv
import itertools
from pathlib import Path
import numpy as np
from scipy.linalg import eigvalsh, svdvals
from scipy.special import logsumexp

OUT = Path(__file__).parent / "results"
def spins(n):
    return 2 * ((np.arange(2**n)[:, None] >> np.arange(n)) & 1) - 1

def coupling(L, K, w, layout):
    # Strong 2x2 tiles; negative top edge in each. Move the first negative
    # edge to the bottom edge of the next tile for the paired defect.
    edges = []
    for r,c in itertools.product(range(L), repeat=2):
        for dr,dc in [(0,1),(1,0)]:
            strong = (c % 2 == 0) if dc else (r % 2 == 0)
            neg = bool(dc and strong and r % 2 == 0)
            if layout == "defect" and dc and ((r,c)==(0,0) or (r,c)==(1,2)):
                neg = not neg
            weight = (-K if neg else K) if strong else w
            edges.append((r*L+c,((r+dr)%L)*L+(c+dc)%L,weight))
    return edges

def enumerate_torus():
    L=4
    a=[i for i in range(16) if sum(divmod(i,L))%2==0]
    b=[i for i in range(16) if i not in a]
    s=spins(8)
    rows=[]
    for K,w,layout in itertools.product([0.5,0.8,1.1,1.4,1.7,2.0,2.5,3.0],[0.,0.04,0.10],["odd","defect"]):
        J=np.zeros((8,8))
        for i,j,v in coupling(L,K,w,layout):
            if i not in a: i,j=j,i
            J[a.index(i),b.index(j)] += v
        E=np.einsum("ai,ij,bj->ab",s,J,s,optimize=False)
        # The normalized joint table is the conditional-expectation operator
        # in Euclidean coordinates. Squared nontrivial singular values give sweep eigenvalues.
        joint=np.exp(E-(logsumexp(E,axis=0)[None,:]+logsumexp(E,axis=1)[:,None])/2)
        ss=svdvals(joint)
        assert abs(ss[0]-1)<1e-12
        squared=ss[1]**2
        # Exact site-averaged IAT on each color via the symmetric marginal sweep kernel.
        # Sum the Rayleigh quotients of its resolvent, with spin mean zero by symmetry.
        total=0.
        for kernel,logp in [(np.einsum("ik,jk->ij",joint,joint),logsumexp(E,axis=1)),(np.einsum("ki,kj->ij",joint,joint),logsumexp(E,axis=0))]:
            root=np.exp((logp-logsumexp(logp))/2)
            centered=s*root[:,None]
            sol=np.linalg.solve(np.eye(len(s))-kernel+np.outer(root,root),centered)
            total+=2*np.sum(centered*sol)-8
        iat=total/16
        if w==0:
            lam=np.tanh(2*K)**2
            expected=lam/(2 if layout=="odd" else 1)
            f=0 if layout=="odd" else 0.5
            expected_tau=(2+lam)/(2-lam)+f*2*lam**2/((2-lam)*(1-lam))
            assert abs(squared-expected)<1e-12
            assert np.isclose(iat,expected_tau,atol=2e-10,rtol=2e-9), (K,layout,iat,expected_tau)
        # At observation times both colors have the Gibbs joint distribution.
        # For any joint observable F, lag-one factors through the two conditional means.
        prob=np.exp(E-logsumexp(E))
        pa,pb=prob.sum(axis=1),prob.sum(axis=0)
        kernel=np.einsum("ik,jk->ij",joint,joint)
        inv=np.eye(len(s))-kernel+np.outer(np.sqrt(pa),np.sqrt(pa))
        obs_iats=[]
        for obs in (s.sum(1)[:,None]+s.sum(1)[None,:],-E):
            z=obs-np.sum(prob*obs)
            va=(prob*z).sum(axis=1)/np.sqrt(pa)
            ub=(prob*z).sum(axis=0)/np.sqrt(pb)
            sol=np.linalg.solve(inv,va)
            corr_sum=np.einsum("j,ij,i",ub,joint,sol)
            obs_iats.append(1+2*corr_sum/np.sum(prob*z*z))
        rows.append((L,K,w,layout,1-squared,iat,*obs_iats))
    write("torus_spectra.csv",["L","K","w","layout","sweep_gap","mean_site_iat","total_mag_iat","total_energy_iat"],rows)

def write(name,header,rows):
    with (OUT/name).open("w",newline="") as f:
        out=csv.writer(f);out.writerow(header);out.writerows(rows)

def motif():
    s=spins(4)
    rows=[]
    for K,mask in itertools.product([0.,.4,1.,1.6,2.5,4.],[*range(16)]):
        J=np.array([(-1 if mask>>j&1 else 1)*K for j in range(4)])
        energy=np.sum(J*s*np.roll(s,-1,axis=1),axis=1)
        H=np.zeros((16,16))
        for j in range(4):
            i=np.arange(16);other=i^(1<<j)
            rate=1/(1+np.exp(energy-energy[other]))
            H[i,i]+=rate;H[i,other]=-np.sqrt(rate*rate[other])
        gap=eigvalsh(H)[1]
        parity=bin(mask).count("1")%2
        expected=1-np.tanh(2*K)/(np.sqrt(2) if parity else 1)
        assert abs(gap-expected)<5e-13
        rows.append((K,mask,gap,expected))
    write("motif_spectra.csv",["K","negative_mask","ct_gap","analytic"],rows)

if __name__=="__main__":
    OUT.mkdir(exist_ok=True)
    motif();enumerate_torus()
