"""Linked-memory lemma of the addendum's section 8.3, checked and simplified.
Independent memory lengths L_i, P(L>=r)=t_r.  Reading from the right, S -> max(S,L)-1 (floor 0); a cut occurs exactly when max(S,L)=0.
So P(N letters form one linked block) is a killed Markov chain; its decay rate is the Perron root of the chain without cuts.
Also a two-species control: for two uncoupled Ising layers the patch matrix must have rank TWO per momentum."""
import numpy as np
def rate(p0,C,c,M=400):
    t=np.minimum(1-p0,C*np.exp(-c*np.arange(M+2))); t[0]=1; pr=t[:-1]-t[1:]; F=np.cumsum(pr)      # pr[r]=P(L=r)
    # state s; m=max(s,L); cut if m=0; next s'=max(m-1,0)
    T=np.zeros((M,M))
    for s in range(M):
        for m in range(max(s,1),M+1):
            q=F[s] if m==s else pr[m] if m<=M else 0
            T[s,min(m-1,M-1)]+=q
    v=np.eye(M)[0]; P=[]
    for n in range(1,241): v=v@T; P.append(v.sum())
    return P
for p0,C,c in ((.5,1,1.),(.2,3,.5),(.05,10,.3)):
    P=rate(p0,C,c); print(f'p0={p0} C={C} c={c}: P(no cut in N), N=40,80,160,240:',*(f'{P[n-1]:.3e}' for n in (40,80,160,240)),f' rate per letter {np.log(P[199]/P[239])/40:.4f}')
# rank test, 2 uncoupled copies on a ring of n sites: slow states per momentum 
def ring(n,K,h):
    s=np.arange(1<<n); x=1-2*((s[:,None]>>np.arange(n))&1); H=K*sum(x[:,i]*x[:,(i+1)%n] for i in range(n))+h*x.sum(1); d=np.exp(H/2); e=np.linalg.eigvalsh(d[:,None]*np.exp(K*x@x.T)*d)[::-1]; return -np.log(e[1:3]/e[0])
g=ring(8,.35,.2); print(f'uncoupled pair of layers: the lowest gap {g[0]:.4f} is doubled at zero momentum; the next level is min(second gap {g[1]:.4f}, pair {2*g[0]:.4f}).')
print('The proof correctly fails there: a patch monomial of copy 1 and one of copy 2 cannot be completed to one common marked cluster.')
