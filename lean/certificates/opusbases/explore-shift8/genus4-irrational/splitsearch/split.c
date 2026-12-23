// Search primes p in [L,U) such that integer polynomial g (degree 12) splits into distinct
// linear factors mod p, i.e. x^p == x mod (g,p) with lc(g) != 0 mod p.
// (x^p == x mod g with g monic of degree 12 means g | x^p - x, so g splits with distinct roots.)
// usage: split L U c0 c1 ... c12
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;
#define D 12
static u64 P, PINV, R1; // R1 = R mod p (Montgomery one)
static inline u64 redc(u128 T){ u64 m=(u64)T*PINV; u128 t=(T+(u128)m*P)>>64; u64 r=(u64)t; return r>=P? r-P : r; }
static inline u64 tomont(u64 a){ return (u64)(((u128)a<<64)%P); }
static u64 G[D]; // monic g mod p, Montgomery form, coefficients 0..11 (negated: NG[j] = p - g_j)
static u64 NG[D];
static void sqr(u64 *a){
  u128 acc[2*D-1]; memset(acc,0,sizeof(acc));
  for(int i=0;i<D;i++){ acc[2*i]+=(u128)a[i]*a[i]; for(int j=i+1;j<D;j++){ u128 pr=(u128)a[i]*a[j]; acc[i+j]+=pr; acc[i+j]+=pr; } }
  for(int i=2*D-2;i>=D;i--){ u64 c=redc(acc[i]); if(!c) continue; for(int j=0;j<D;j++) acc[i-D+j]+=(u128)c*NG[j]; }
  for(int k=0;k<D;k++) a[k]=redc(acc[k]);
}
static void mulx(u64 *a){
  u64 top=a[D-1];
  for(int k=D-1;k>=1;k--){ u64 t=redc((u128)top*NG[k]); u64 s=a[k-1]+t; if(s>=P) s-=P; a[k]=s; }
  a[0]=redc((u128)top*NG[0]);
}
static u64 invmod(u64 a, u64 m){ __int128 t=0,nt=1; __int128 r=m, nr=a%m; while(nr){ __int128 q=r/nr, tmp; tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp;} if(t<0) t+=m; return (u64)t; }
int main(int argc, char**argv){
  if(argc<3+D+1){ fprintf(stderr,"usage\n"); return 1; }
  u64 L=strtoull(argv[1],0,10), U=strtoull(argv[2],0,10);
  long long c[D+1]; for(int i=0;i<=D;i++) c[i]=strtoll(argv[3+i],0,10);
  u64 sq=(u64)sqrt((double)U)+2;
  char *small=calloc(sq+1,1); u64 *sp=malloc(sizeof(u64)*sq); int ns=0;
  for(u64 i=2;i<=sq;i++){ if(!small[i]){ sp[ns++]=i; for(u64 j=i*i;j<=sq;j+=i) small[j]=1; } }
  const u64 SEG=1<<24; char *seg=malloc(SEG);
  u64 count=0, found=0;
  for(u64 lo=L; lo<U; lo+=SEG){
    u64 hi=lo+SEG; if(hi>U) hi=U;
    memset(seg,0,hi-lo);
    for(int k=0;k<ns;k++){ u64 q=sp[k]; if(q*q>=hi) break; u64 st=((lo+q-1)/q)*q; if(st<q*q) st=q*q; for(u64 j=st;j<hi;j+=q) seg[j-lo]=1; }
    for(u64 n=lo;n<hi;n++){ if(seg[n-lo]||n<3) continue;
      P=n; count++;
      // pinv = -P^{-1} mod 2^64
      u64 inv=P; for(int i=0;i<6;i++) inv*=2-P*inv; PINV=-inv;
      R1=tomont(1);
      long long lcm_=c[D]%(long long)P; if(lcm_<0) lcm_+=P; if(lcm_==0) continue;
      u64 il=invmod((u64)lcm_,P);
      for(int j=0;j<D;j++){ long long v=c[j]%(long long)P; if(v<0) v+=P; u64 gj=(u64)((u128)(u64)v*il%P); u64 m=tomont(gj); NG[j]= m? P-m : 0; }
      u64 a[D]; memset(a,0,sizeof(a)); a[1]=R1;
      int hb=63-__builtin_clzll(P);
      for(int b=hb-1;b>=0;b--){ sqr(a); if((P>>b)&1) mulx(a); }
      int ok = (a[1]==R1); for(int k=0;k<D&&ok;k++) if(k!=1 && a[k]) ok=0;
      if(ok){ printf("SPLIT %llu\n",(unsigned long long)P); fflush(stdout); found++; }
    }
  }
  printf("DONE L=%llu U=%llu primes=%llu found=%llu\n",(unsigned long long)L,(unsigned long long)U,(unsigned long long)count,(unsigned long long)found);
  return 0;
}
