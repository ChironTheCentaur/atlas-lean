/* fasttm: GMP port of the TM2/SI hot path of the P46-C2B emitter (emit_l15_fast_cert.SI/TM2.mul/add,
   horner_tm2, emit_c3_cert.even_head_scalar_go). Exact integer semantics: floor for lo, ceil for hi. */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <gmp.h>
typedef struct { mpz_t lo, hi; } SI;
typedef struct { SI c[4]; } TM; /* c0 c1 c2 rem */
static mpz_t gS, t1,t2,t3,t4,mn,mx;
static SI sa,sb,sx,sy,d3,d4,z3,z4,h2,h3,h4,rM,rN,zh;
static void si_init(SI*a){mpz_init(a->lo);mpz_init(a->hi);}
static void tm_init(TM*a){for(int i=0;i<4;i++)si_init(&a->c[i]);}
static void tm_clear(TM*a){for(int i=0;i<4;i++){mpz_clear(a->c[i].lo);mpz_clear(a->c[i].hi);}}
static void tm_zero(TM*a){for(int i=0;i<4;i++){mpz_set_ui(a->c[i].lo,0);mpz_set_ui(a->c[i].hi,0);}}
static void tm_set(TM*r,const TM*a){for(int i=0;i<4;i++){mpz_set(r->c[i].lo,a->c[i].lo);mpz_set(r->c[i].hi,a->c[i].hi);}}
static void si_add(SI*r,const SI*a,const SI*b){mpz_add(r->lo,a->lo,b->lo);mpz_add(r->hi,a->hi,b->hi);}
static void si_mul(SI*r,const SI*a,const SI*b){
  mpz_mul(t1,a->lo,b->lo);mpz_mul(t2,a->lo,b->hi);mpz_mul(t3,a->hi,b->lo);mpz_mul(t4,a->hi,b->hi);
  mpz_set(mn,t1);mpz_set(mx,t1);
  if(mpz_cmp(t2,mn)<0)mpz_set(mn,t2); if(mpz_cmp(t2,mx)>0)mpz_set(mx,t2);
  if(mpz_cmp(t3,mn)<0)mpz_set(mn,t3); if(mpz_cmp(t3,mx)>0)mpz_set(mx,t3);
  if(mpz_cmp(t4,mn)<0)mpz_set(mn,t4); if(mpz_cmp(t4,mx)>0)mpz_set(mx,t4);
  mpz_fdiv_q(r->lo,mn,gS); mpz_cdiv_q(r->hi,mx,gS);}
static void si_mulz(SI*r,const SI*a,const SI*b){ /* b = [0, bh], bh >= 0: products {0, a.lo*bh, 0, a.hi*bh} */
  mpz_mul(t2,a->lo,b->hi); mpz_mul(t4,a->hi,b->hi);
  if(mpz_sgn(t2)<0) mpz_fdiv_q(r->lo,t2,gS); else mpz_set_ui(r->lo,0);   /* min(0, lo*bh, hi*bh): lo*bh <= hi*bh */
  if(mpz_sgn(t4)>0) mpz_cdiv_q(r->hi,t4,gS); else mpz_set_ui(r->hi,0);}
static void tm_add(TM*r,const TM*a,const TM*b){for(int i=0;i<4;i++)si_add(&r->c[i],&a->c[i],&b->c[i]);}
static void poly_range(SI*r,const TM*a){ /* zh=[0,h.hi] set by caller */
  si_mulz(&sa,&a->c[2],&zh); si_add(&sa,&a->c[1],&sa); si_mulz(&sa,&sa,&zh); si_add(r,&a->c[0],&sa);}
static void set_h(const SI*hI){ /* h powers, depend only on hI */
  si_mul(&h2,hI,hI); si_mul(&h3,&h2,hI); si_mul(&h4,&h2,&h2);
  mpz_set_ui(z3.lo,0);mpz_set(z3.hi,h3.hi); mpz_set_ui(z4.lo,0);mpz_set(z4.hi,h4.hi);
  mpz_set_ui(zh.lo,0);mpz_set(zh.hi,hI->hi);}
static TM tR;
static void tm_mul(TM*r,const TM*a,const TM*o){ /* r may alias a or o; set_h first */
  TM*R=&tR;
  si_mul(&R->c[0],&a->c[0],&o->c[0]);
  si_mul(&sx,&a->c[0],&o->c[1]); si_mul(&sy,&a->c[1],&o->c[0]); si_add(&R->c[1],&sx,&sy);
  si_mul(&sx,&a->c[0],&o->c[2]); si_mul(&sy,&a->c[1],&o->c[1]); si_add(&R->c[2],&sx,&sy);
  si_mul(&sy,&a->c[2],&o->c[0]); si_add(&R->c[2],&R->c[2],&sy);
  si_mul(&sx,&a->c[1],&o->c[2]); si_mul(&sy,&a->c[2],&o->c[1]); si_add(&d3,&sx,&sy);
  si_mul(&d4,&a->c[2],&o->c[2]);
  poly_range(&rM,a); poly_range(&rN,o);
  si_mulz(&sx,&d3,&z3); si_mulz(&sy,&d4,&z4); si_add(&sx,&sx,&sy);
  si_mul(&sy,&rM,&o->c[3]); si_mul(&sb,&a->c[3],&rN); si_add(&sy,&sy,&sb); si_add(&sx,&sx,&sy);
  si_mul(&sy,&a->c[3],&o->c[3]); si_add(&R->c[3],&sx,&sy);
  for(int i=0;i<4;i++){mpz_swap(r->c[i].lo,R->c[i].lo);mpz_swap(r->c[i].hi,R->c[i].hi);}}
/* ---- Python int <-> mpz ---- */
static int py2mpz(mpz_t z,PyObject*o){
  if(!PyLong_Check(o)){PyErr_SetString(PyExc_TypeError,"int expected");return -1;}
  int ov=0; long long v=PyLong_AsLongLongAndOverflow(o,&ov);
  if(!ov){ if(v==-1&&PyErr_Occurred())return -1; if(v>=0) mpz_set_ui(z,(unsigned long)v); else {mpz_set_ui(z,(unsigned long)(-(v+1)));mpz_add_ui(z,z,1);mpz_neg(z,z);} return 0;}
  PyObject*a=PyNumber_Absolute(o); if(!a)return -1;
  Py_ssize_t n=PyLong_AsNativeBytes(a,NULL,0,Py_ASNATIVEBYTES_LITTLE_ENDIAN|Py_ASNATIVEBYTES_UNSIGNED_BUFFER);
  if(n<0){Py_DECREF(a);return -1;}
  unsigned char*buf=PyMem_Malloc(n+1);
  PyLong_AsNativeBytes(a,buf,n,Py_ASNATIVEBYTES_LITTLE_ENDIAN|Py_ASNATIVEBYTES_UNSIGNED_BUFFER);
  mpz_import(z,n,-1,1,0,0,buf); PyMem_Free(buf); Py_DECREF(a);
  if(ov<0) mpz_neg(z,z); return 0;}
static PyObject* mpz2py(const mpz_t z){
  if(mpz_fits_slong_p(z)) return PyLong_FromLong(mpz_get_si(z));
  size_t n=(mpz_sizeinbase(z,2)+7)/8; unsigned char*buf=PyMem_Malloc(n+1); size_t cnt=0;
  mpz_export(buf,&cnt,-1,1,0,0,z);
  PyObject*r=PyLong_FromUnsignedNativeBytes(buf,cnt,Py_ASNATIVEBYTES_LITTLE_ENDIAN); PyMem_Free(buf);
  if(r&&mpz_sgn(z)<0){PyObject*q=PyNumber_Negative(r);Py_DECREF(r);r=q;} return r;}
static int seq2tms(PyObject*seq,TM**out,Py_ssize_t*nout){ /* flat sequence of 8k ints */
  PyObject*f=PySequence_Fast(seq,"seq"); if(!f)return -1; Py_ssize_t n=PySequence_Fast_GET_SIZE(f);
  if(n%8){Py_DECREF(f);PyErr_SetString(PyExc_ValueError,"len%8");return -1;}
  TM*t=PyMem_Malloc(sizeof(TM)*(n/8+1)); PyObject**it=PySequence_Fast_ITEMS(f);
  for(Py_ssize_t k=0;k<n/8;k++){tm_init(&t[k]); for(int i=0;i<4;i++){ if(py2mpz(t[k].c[i].lo,it[8*k+2*i])||py2mpz(t[k].c[i].hi,it[8*k+2*i+1])){Py_DECREF(f);return -1;}}}
  Py_DECREF(f); *out=t; *nout=n/8; return 0;}
static void free_tms(TM*t,Py_ssize_t n){for(Py_ssize_t k=0;k<n;k++)tm_clear(&t[k]);PyMem_Free(t);}
static PyObject* tm2py(const TM*a){PyObject*r=PyTuple_New(8);for(int i=0;i<4;i++){PyTuple_SET_ITEM(r,2*i,mpz2py(a->c[i].lo));PyTuple_SET_ITEM(r,2*i+1,mpz2py(a->c[i].hi));}return r;}
static TM acc,hr,w,tmp;
static void horner(TM*out,const TM*qs,Py_ssize_t nq,const TM*p){
  tm_zero(out); for(Py_ssize_t i=nq-1;i>=0;i--){ tm_mul(out,out,p); tm_add(out,out,&qs[i]); }}
/* horner(S, hlo, hhi, qs_flat, p_flat) */
static PyObject* py_horner(PyObject*self,PyObject*args){
  PyObject*S,*hl,*hh,*qsf,*pf; if(!PyArg_ParseTuple(args,"OOOOO",&S,&hl,&hh,&qsf,&pf))return NULL;
  SI hI; si_init(&hI); TM*qs=NULL,*p=NULL; Py_ssize_t nq=0,np=0; PyObject*res=NULL;
  if(py2mpz(gS,S)||py2mpz(hI.lo,hl)||py2mpz(hI.hi,hh)||seq2tms(qsf,&qs,&nq)||seq2tms(pf,&p,&np)) goto done;
  set_h(&hI); horner(&acc,qs,nq,&p[0]); res=tm2py(&acc);
 done: mpz_clear(hI.lo);mpz_clear(hI.hi); if(qs)free_tms(qs,nq); if(p)free_tms(p,np); return res;}
/* even_head(S, hlo, hhi, d_flat, qs_flat, rho2_flat(2 per), cs_flat, K) */
static PyObject* py_even_head(PyObject*self,PyObject*args){
  PyObject*S,*hl,*hh,*df,*qsf,*rf,*csf; long K; if(!PyArg_ParseTuple(args,"OOOOOOOl",&S,&hl,&hh,&df,&qsf,&rf,&csf,&K))return NULL;
  SI hI; si_init(&hI); TM*qs=NULL,*d=NULL,*cs=NULL; Py_ssize_t nq=0,nd=0,nc=0; PyObject*res=NULL,*rfast=NULL; SI*rho=NULL; Py_ssize_t nr=0;
  if(py2mpz(gS,S)||py2mpz(hI.lo,hl)||py2mpz(hI.hi,hh)||seq2tms(df,&d,&nd)||seq2tms(qsf,&qs,&nq)||seq2tms(csf,&cs,&nc)) goto done;
  rfast=PySequence_Fast(rf,"rho"); if(!rfast) goto done; nr=PySequence_Fast_GET_SIZE(rfast)/2;
  rho=PyMem_Malloc(sizeof(SI)*(nr+1));
  for(Py_ssize_t k=0;k<nr;k++){si_init(&rho[k]); if(py2mpz(rho[k].lo,PySequence_Fast_ITEMS(rfast)[2*k])||py2mpz(rho[k].hi,PySequence_Fast_ITEMS(rfast)[2*k+1])) goto done;}
  if(K>nc||K>nr){PyErr_SetString(PyExc_ValueError,"K too big");goto done;}
  set_h(&hI); tm_zero(&acc);
  for(long k=K-1;k>=0;k--){
    for(int i=0;i<4;i++) si_mul(&w.c[i],&rho[k],&cs[k].c[i]);   /* cs[k].smul_i(S, rho2Pows[k]) = rho.mul(S, comp) */
    tm_set(&tmp,&d[0]); mpz_set_ui(sa.lo,2*k); mpz_mul(sa.lo,sa.lo,gS);
    mpz_add(tmp.c[0].lo,tmp.c[0].lo,sa.lo); mpz_add(tmp.c[0].hi,tmp.c[0].hi,sa.lo); /* dTM.add(of_int(S,2k)) */
    horner(&hr,qs,nq,&tmp); tm_mul(&w,&w,&hr); tm_add(&acc,&acc,&w);}
  res=tm2py(&acc);
 done: mpz_clear(hI.lo);mpz_clear(hI.hi); if(qs)free_tms(qs,nq); if(d)free_tms(d,nd); if(cs)free_tms(cs,nc);
  if(rho){for(Py_ssize_t k=0;k<nr;k++){mpz_clear(rho[k].lo);mpz_clear(rho[k].hi);}PyMem_Free(rho);} Py_XDECREF(rfast); return res;}

/* ---- stage 2: diag_ode_even_tm2 + collapse_with_cpows ---- */
static void si_sub(SI*r,const SI*a,const SI*b){ mpz_sub(t1,a->lo,b->hi); mpz_sub(r->hi,a->hi,b->lo); mpz_swap(r->lo,t1);}
static void si_neg(SI*r,const SI*a){ mpz_neg(t1,a->hi); mpz_neg(r->hi,a->lo); mpz_swap(r->lo,t1);}
static void si_smul(SI*r,const SI*a,long c){ if(c>=0){mpz_mul_si(r->lo,a->lo,c);mpz_mul_si(r->hi,a->hi,c);}
  else {mpz_mul_si(t1,a->hi,c); mpz_mul_si(r->hi,a->lo,c); mpz_swap(r->lo,t1);} }
static int si_nz(const SI*a){return mpz_sgn(a->lo)>0||mpz_sgn(a->hi)<0;}
static void si_divpos(SI*r,const SI*a,const SI*o){ /* o.lo>0 */
  mpz_mul(t1,a->lo,gS); mpz_mul(t2,a->hi,gS);
  if(mpz_sgn(a->lo)>=0){ mpz_fdiv_q(t3,t1,o->hi); mpz_cdiv_q(t4,t2,o->lo);}
  else if(mpz_sgn(a->hi)<0){ mpz_fdiv_q(t3,t1,o->lo); mpz_cdiv_q(t4,t2,o->hi);}
  else { mpz_fdiv_q(t3,t1,o->lo); mpz_cdiv_q(t4,t2,o->lo);}
  mpz_set(r->lo,t3); mpz_set(r->hi,t4);}
static SI dvA,dvB;
static void si_div(SI*r,const SI*a,const SI*o){
  if(mpz_sgn(o->lo)>0){si_divpos(r,a,o);return;}
  si_neg(&dvA,a); si_neg(&dvB,o); si_divpos(r,&dvA,&dvB);}
static void tm_sub(TM*r,const TM*a,const TM*b){for(int i=0;i<4;i++)si_sub(&r->c[i],&a->c[i],&b->c[i]);}
static void tm_neg(TM*r,const TM*a){for(int i=0;i<4;i++)si_neg(&r->c[i],&a->c[i]);}
static void tm_smul(TM*r,const TM*a,long c){for(int i=0;i<4;i++)si_smul(&r->c[i],&a->c[i],c);}
static void tm_addint(TM*r,const TM*a,long c){ tm_set(r,a); mpz_mul_si(t1,gS,c); mpz_add(r->c[0].lo,r->c[0].lo,t1); mpz_add(r->c[0].hi,r->c[0].hi,t1);}
static void tm_range(SI*r,const TM*a){ poly_range(r,a); si_add(r,r,&a->c[3]); }
static TM Q0,dfT,dfU; static SI rNs,qa,qb,qc;
static int tm_div(TM*r,const TM*a,const TM*o){ /* returns ok */
  tm_range(&rNs,o);
  if(!(si_nz(&o->c[0])&&si_nz(&rNs))) return 0;
  SI*q0=&Q0.c[0],*q1=&Q0.c[1],*q2=&Q0.c[2];
  si_div(q0,&a->c[0],&o->c[0]);
  si_mul(&qa,q0,&o->c[1]); si_sub(&qa,&a->c[1],&qa); si_div(q1,&qa,&o->c[0]);
  si_mul(&qa,q0,&o->c[2]); si_sub(&qa,&a->c[2],&qa); si_mul(&qb,q1,&o->c[1]); si_sub(&qa,&qa,&qb); si_div(q2,&qa,&o->c[0]);
  mpz_set_ui(Q0.c[3].lo,0); mpz_set_ui(Q0.c[3].hi,0);
  tm_mul(&dfT,&Q0,o); tm_sub(&dfU,a,&dfT); tm_range(&qc,&dfU);
  for(int i=0;i<3;i++){mpz_set(r->c[i].lo,Q0.c[i].lo);mpz_set(r->c[i].hi,Q0.c[i].hi);}
  si_div(&r->c[3],&qc,&rNs); return 1;}
static TM e1,e2,e3,e4,e5,e6;
static void R0(TM*out,const TM*r,const TM*twoC2,const TM*c4){
  /* r1=r-1,r2=r-2,r3=r-3; r12=r1*r2; out = (r*r3)*r12 - twoC2*r12 + c4 */
  tm_addint(&e1,r,-1); tm_addint(&e2,r,-2); tm_mul(&e1,&e1,&e2);   /* e1=r12 */
  tm_addint(&e3,r,-3); tm_mul(&e3,r,&e3); tm_mul(&e3,&e3,&e1);     /* e3=(r*r3)*r12 */
  tm_mul(&e4,twoC2,&e1); tm_sub(&e3,&e3,&e4); tm_add(out,&e3,c4);}
static void R2(TM*out,const TM*r,const TM*twoC2,const TM*c4){
  /* u=r*(r-1); out = (u*(u+2))*(-3) + twoC2*(3u+2) - 3*c4 */
  tm_addint(&e1,r,-1); tm_mul(&e1,r,&e1);                     /* u */
  tm_addint(&e2,&e1,2); tm_mul(&e2,&e1,&e2); tm_smul(&e2,&e2,-3);
  tm_smul(&e3,&e1,3); tm_addint(&e3,&e3,2); tm_mul(&e3,twoC2,&e3); tm_add(&e2,&e2,&e3);
  tm_smul(&e4,c4,3); tm_sub(out,&e2,&e4);}
static void piv(TM*out,const TM*d,long n,long ell){
  tm_smul(&e5,d,2); tm_addint(&e5,&e5,n-3); tm_addint(&e6,d,n-ell-2); tm_mul(&e5,&e5,&e6);
  tm_addint(&e6,d,n+ell-1); tm_mul(&e5,&e5,&e6); tm_smul(out,&e5,n);}
static TM T1,T2,T3,Ra,Pv;
/* diag_even(S,hlo,hhi,d_flat,twoC2_flat,c4_flat,ell,K) -> flat tuple of K TM2s, or None on failure */
static PyObject* py_diag_even(PyObject*self,PyObject*args){
  PyObject*S,*hl,*hh,*df,*tf,*cf; long ell,K; if(!PyArg_ParseTuple(args,"OOOOOOll",&S,&hl,&hh,&df,&tf,&cf,&ell,&K))return NULL;
  SI hI; si_init(&hI); TM*d=NULL,*tc=NULL,*c4=NULL; Py_ssize_t nd=0,nt=0,nc=0; PyObject*res=NULL; TM*cs=NULL; long ncs=0;
  if(py2mpz(gS,S)||py2mpz(hI.lo,hl)||py2mpz(hI.hi,hh)||seq2tms(df,&d,&nd)||seq2tms(tf,&tc,&nt)||seq2tms(cf,&c4,&nc)) goto done;
  set_h(&hI);
  cs=PyMem_Malloc(sizeof(TM)*(K>0?K:1)); 
  if(K>0){tm_init(&cs[0]); tm_zero(&cs[0]); mpz_set(cs[0].c[0].lo,gS); mpz_set(cs[0].c[0].hi,gS); ncs=1;}
  int ok=1;
  for(long cur=1;cur<K;cur++){
    long n=2*cur;
    tm_addint(&Ra,&d[0],n-2); R2(&T1,&Ra,&tc[0],&c4[0]); tm_mul(&T1,&T1,&cs[cur-1]);
    if(cur>=2){ tm_addint(&Ra,&d[0],n-4); tm_neg(&Ra,&Ra); R2(&T2,&Ra,&tc[0],&c4[0]); tm_neg(&T2,&T2); tm_mul(&T2,&T2,&cs[cur-2]); } else tm_zero(&T2);
    if(cur>=3){ tm_addint(&Ra,&d[0],n-6); tm_neg(&Ra,&Ra); R0(&T3,&Ra,&tc[0],&c4[0]); tm_neg(&T3,&T3); tm_mul(&T3,&T3,&cs[cur-3]); } else tm_zero(&T3);
    tm_add(&T1,&T1,&T2); tm_add(&T1,&T1,&T3); tm_neg(&T1,&T1);
    piv(&Pv,&d[0],n,ell);
    tm_init(&cs[cur]); ncs=cur+1;
    if(!tm_div(&cs[cur],&T1,&Pv)){ok=0;break;}
  }
  if(!ok){ Py_INCREF(Py_None); res=Py_None; }
  else { res=PyTuple_New(8*ncs); for(long k=0;k<ncs;k++)for(int i=0;i<4;i++){PyTuple_SET_ITEM(res,8*k+2*i,mpz2py(cs[k].c[i].lo));PyTuple_SET_ITEM(res,8*k+2*i+1,mpz2py(cs[k].c[i].hi));} }
 done: mpz_clear(hI.lo);mpz_clear(hI.hi); if(d)free_tms(d,nd); if(tc)free_tms(tc,nt); if(c4)free_tms(c4,nc); if(cs)free_tms(cs,ncs); return res;}

/* collapse(S, L, W_flat[(L//2+1)*(L+1) SI pairs, zero-padded], cPows_flat) -> qs flat (L+1 TM2) */
static PyObject* py_collapse(PyObject*self,PyObject*args){
  PyObject*S,*wf,*cf; long L; if(!PyArg_ParseTuple(args,"OlOO",&S,&L,&wf,&cf))return NULL;
  TM*cp=NULL; Py_ssize_t ncp=0; PyObject*res=NULL,*wfast=NULL; long I=L/2+1,J=L+1; SI*W=NULL; TM*qs=NULL;
  if(py2mpz(gS,S)||seq2tms(cf,&cp,&ncp)) goto done;
  wfast=PySequence_Fast(wf,"W"); if(!wfast) goto done;
  if(PySequence_Fast_GET_SIZE(wfast)!=2*I*J){PyErr_SetString(PyExc_ValueError,"W size");goto done;}
  W=PyMem_Malloc(sizeof(SI)*I*J); for(long k=0;k<I*J;k++){si_init(&W[k]); if(py2mpz(W[k].lo,PySequence_Fast_ITEMS(wfast)[2*k])||py2mpz(W[k].hi,PySequence_Fast_ITEMS(wfast)[2*k+1])) goto done;}
  qs=PyMem_Malloc(sizeof(TM)*J);
  for(long j=0;j<J;j++){ tm_init(&qs[j]); tm_zero(&qs[j]);
    for(long i=0;i<=(L-j)/2;i++){ if(i>=ncp){PyErr_SetString(PyExc_ValueError,"cPows short");goto done;}
      for(int c=0;c<4;c++){ si_mul(&sx,&W[i*J+j],&cp[i].c[c]); si_add(&qs[j].c[c],&qs[j].c[c],&sx);} } }
  res=PyTuple_New(8*J); for(long k=0;k<J;k++)for(int i=0;i<4;i++){PyTuple_SET_ITEM(res,8*k+2*i,mpz2py(qs[k].c[i].lo));PyTuple_SET_ITEM(res,8*k+2*i+1,mpz2py(qs[k].c[i].hi));}
 done: if(cp)free_tms(cp,ncp); Py_XDECREF(wfast); if(W){for(long k=0;k<I*J;k++){mpz_clear(W[k].lo);mpz_clear(W[k].hi);}PyMem_Free(W);} if(qs)free_tms(qs,J); return res;}

/* ---- stage 3: verify_bi_q2_l15.tm2_quad_mul ---- */
static void tm_smuli(TM*r,const TM*a,const SI*iv){for(int i=0;i<4;i++)si_mul(&r->c[i],iv,&a->c[i]);}
static TM qm1,qm2,qacc,qt;
static void qmul(TM*r,const TM*a,const TM*b){tm_mul(r,a,b);}
static void sym(SI*r,const SI*x){mpz_neg(r->lo,x->hi);mpz_set(r->hi,x->hi);}
static void zup(SI*r,const SI*x){mpz_set_ui(r->lo,0);mpz_set(r->hi,x->hi);}
/* sum of products sum_k A[i_k]*B[j_k] into r */
static void sumprod(TM*r,const TM*A,const TM*B,const int*ij,int n){
  qmul(r,&A[ij[0]],&B[ij[1]]); for(int k=1;k<n;k++){qmul(&qt,&A[ij[2*k]],&B[ij[2*k+1]]); tm_add(r,r,&qt);} }
static SI qs1,qe1,qs2,qe2,qs3,qs2e,qse2,qe3,qs4,qs3e,qs2e2,qse3,qe4,wv,qs1e1;
static TM R7[7],rr,pA,pB;
static void poly_rng(TM*r,const TM*X){ /* X0 + X1*qs1 + X2*qe1 + X3*[0,qs2] + X4*(qs1*qe1) + X5*[0,qe2] */
  tm_set(r,&X[0]);
  tm_smuli(&qt,&X[1],&qs1); tm_add(r,r,&qt); tm_smuli(&qt,&X[2],&qe1); tm_add(r,r,&qt);
  zup(&wv,&qs2); tm_smuli(&qt,&X[3],&wv); tm_add(r,r,&qt);
  tm_smuli(&qt,&X[4],&qs1e1); tm_add(r,r,&qt);
  zup(&wv,&qe2); tm_smuli(&qt,&X[5],&wv); tm_add(r,r,&qt);}
static void quad_mul(TM*out,const TM*A,const TM*B,const SI*hs,const SI*he){
  /* out[0..6] */
  {int ij[]={0,0}; sumprod(&out[0],A,B,ij,1);}
  {int ij[]={0,1,1,0}; sumprod(&out[1],A,B,ij,2);}
  {int ij[]={0,2,2,0}; sumprod(&out[2],A,B,ij,2);}
  {int ij[]={0,3,1,1,3,0}; sumprod(&out[3],A,B,ij,3);}
  {int ij[]={0,4,1,2,2,1,4,0}; sumprod(&out[4],A,B,ij,4);}
  {int ij[]={0,5,2,2,5,0}; sumprod(&out[5],A,B,ij,3);}
  sym(&qs1,hs); sym(&qe1,he);
  si_mul(&qs2,hs,hs); si_mul(&qe2,he,he);
  si_mul(&qs3,&qs2,hs); si_mul(&qs2e,&qs2,he); si_mul(&qse2,hs,&qe2); si_mul(&qe3,&qe2,he);
  si_mul(&qs4,&qs2,&qs2); si_mul(&qs3e,&qs3,he); si_mul(&qs2e2,&qs2,&qe2); si_mul(&qse3,hs,&qe3); si_mul(&qe4,&qe2,&qe2);
  si_mul(&qs1e1,&qs1,&qe1);
  TM*rem=&qacc;
  {int ij[]={1,3,3,1}; sumprod(&rr,A,B,ij,2); sym(&wv,&qs3); tm_smuli(rem,&rr,&wv);}
  {int ij[]={1,4,2,3,3,2,4,1}; sumprod(&rr,A,B,ij,4); sym(&wv,&qs2e); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  {int ij[]={1,5,2,4,4,2,5,1}; sumprod(&rr,A,B,ij,4); sym(&wv,&qse2); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  {int ij[]={2,5,5,2}; sumprod(&rr,A,B,ij,2); sym(&wv,&qe3); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  {int ij[]={3,3}; sumprod(&rr,A,B,ij,1); zup(&wv,&qs4); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  {int ij[]={3,4,4,3}; sumprod(&rr,A,B,ij,2); sym(&wv,&qs3e); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  {int ij[]={3,5,4,4,5,3}; sumprod(&rr,A,B,ij,3); zup(&wv,&qs2e2); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  {int ij[]={4,5,5,4}; sumprod(&rr,A,B,ij,2); sym(&wv,&qse3); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  {int ij[]={5,5}; sumprod(&rr,A,B,ij,1); zup(&wv,&qe4); tm_smuli(&qm1,&rr,&wv); tm_add(rem,rem,&qm1);}
  poly_rng(&pA,A); poly_rng(&pB,B);
  qmul(&qm1,&pA,&B[6]); qmul(&qm2,&A[6],&pB); tm_add(&qm1,&qm1,&qm2); qmul(&qm2,&A[6],&B[6]); tm_add(&qm1,&qm1,&qm2);
  tm_add(&out[6],rem,&qm1);}
/* quad_mul(S, hD_lo, hD_hi, hs_lo, hs_hi, he_lo, he_hi, A_flat(56), B_flat(56)) -> flat 56 */
static PyObject* py_quad_mul(PyObject*self,PyObject*args){
  PyObject*S,*a1,*a2,*a3,*a4,*a5,*a6,*af,*bf; if(!PyArg_ParseTuple(args,"OOOOOOOOO",&S,&a1,&a2,&a3,&a4,&a5,&a6,&af,&bf))return NULL;
  SI hD,hs,he; si_init(&hD);si_init(&hs);si_init(&he); TM*A=NULL,*B=NULL; Py_ssize_t na=0,nb=0; PyObject*res=NULL;
  if(py2mpz(gS,S)||py2mpz(hD.lo,a1)||py2mpz(hD.hi,a2)||py2mpz(hs.lo,a3)||py2mpz(hs.hi,a4)||py2mpz(he.lo,a5)||py2mpz(he.hi,a6)||seq2tms(af,&A,&na)||seq2tms(bf,&B,&nb)) goto done;
  if(na!=7||nb!=7){PyErr_SetString(PyExc_ValueError,"need 7 TM2");goto done;}
  set_h(&hD); quad_mul(R7,A,B,&hs,&he);
  res=PyTuple_New(56); for(int k=0;k<7;k++)for(int i=0;i<4;i++){PyTuple_SET_ITEM(res,8*k+2*i,mpz2py(R7[k].c[i].lo));PyTuple_SET_ITEM(res,8*k+2*i+1,mpz2py(R7[k].c[i].hi));}
 done: mpz_clear(hD.lo);mpz_clear(hD.hi);mpz_clear(hs.lo);mpz_clear(hs.hi);mpz_clear(he.lo);mpz_clear(he.hi); if(A)free_tms(A,na); if(B)free_tms(B,nb); return res;}
static PyMethodDef M[]={{"horner",py_horner,METH_VARARGS,""},{"even_head",py_even_head,METH_VARARGS,""},{"diag_even",py_diag_even,METH_VARARGS,""},{"collapse",py_collapse,METH_VARARGS,""},{"quad_mul",py_quad_mul,METH_VARARGS,""},{NULL,NULL,0,NULL}};
static struct PyModuleDef D={PyModuleDef_HEAD_INIT,"fasttm",NULL,-1,M};
PyMODINIT_FUNC PyInit_fasttm(void){
  mpz_init(gS);mpz_init(t1);mpz_init(t2);mpz_init(t3);mpz_init(t4);mpz_init(mn);mpz_init(mx);
  SI*all[]={&sa,&sb,&sx,&sy,&d3,&d4,&z3,&z4,&h2,&h3,&h4,&rM,&rN,&zh}; for(int i=0;i<14;i++)si_init(all[i]);
  tm_init(&tR);tm_init(&acc);si_init(&dvA);si_init(&dvB);si_init(&rNs);si_init(&qa);si_init(&qb);si_init(&qc);tm_init(&Q0);tm_init(&dfT);tm_init(&dfU);tm_init(&e1);tm_init(&e2);tm_init(&e3);tm_init(&e4);tm_init(&e5);tm_init(&e6);tm_init(&T1);tm_init(&T2);tm_init(&T3);tm_init(&Ra);tm_init(&Pv);tm_init(&qm1);tm_init(&qm2);tm_init(&qacc);tm_init(&qt);tm_init(&rr);tm_init(&pA);tm_init(&pB);for(int k=0;k<7;k++)tm_init(&R7[k]);{SI*q[]={&qs1,&qe1,&qs2,&qe2,&qs3,&qs2e,&qse2,&qe3,&qs4,&qs3e,&qs2e2,&qse3,&qe4,&wv,&qs1e1};for(int k=0;k<15;k++)si_init(q[k]);}tm_init(&hr);tm_init(&w);tm_init(&tmp);
  return PyModule_Create(&D);}
