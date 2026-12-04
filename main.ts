import{readFileSync as R,readdirSync as D,writeFileSync as W,mkdirSync as M}from'node:fs';
import{join as J}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
let wk=0,WM=0,rs=1;
const rnd=()=>(rs=(rs*1103515245+12345)&0x7fffffff)/0x80000000;
function masks(cl){
  let cf=0n,gp=0n,be=0n,s=0;
  const CT=[];
  for(const c of cl){
    gp|=1n<<BigInt(s);CT[s]=0;
    for(let r=0;r<c;r++){cf|=1n<<BigInt(s+r);if(r)CT[s+r]=1;}
    be|=1n<<BigInt(s+c);CT[s+c]=2;
    s+=c+1;
  }
  gp|=1n<<BigInt(s);CT[s]=3;
  let ac=1n<<BigInt(s);
  const AC=[];AC[s]=1;
  if(cl.length){ac|=1n<<BigInt(s-1);AC[s-1]=1;}
  const oc=cl.reduce((a,c)=>a+c,0)+Math.max(0,cl.length-1);
  const CT8=new Int8Array(s+1),AC8=new Int8Array(s+1);
  for(let i=0;i<=s;i++){CT8[i]=CT[i]||0;AC8[i]=AC[i]?1:0;}
  const lo=x=>Number(x&0xffffffffn),hi=x=>Number((x>>32n)&0xffffffffn);
  return{S:s+1,cf,gp,be,ac,AC:AC8,CT:CT8,oc,cfL:lo(cf),cfH:hi(cf),gpL:lo(gp),gpH:hi(gp),beL:lo(be),beH:hi(be),acL:lo(ac),acH:hi(ac)};
}
const LF=new Array(72),LB=new Array(72);
const LFL=new Int32Array(72),LFH=new Int32Array(72),LBL=new Int32Array(72),LBH=new Int32Array(72);
function lsBig(g,L,ch){
  const{idx,cf,gp,be,ac}=L,n=idx.length;
  let m=1n;LF[0]=1n;
  for(let i=0;i<n;i++){
    const c=g[idx[i]];
    m=(c==2?0n:(m&cf)<<1n)|(c==1?0n:(m&gp)|((m&be)<<1n));
    if(!m)return false;
    LF[i+1]=m;
  }
  if(!(m&ac))return false;
  LB[n]=ac;
  let b=ac;
  for(let i=n-1;i>=0;i--){
    const c=g[idx[i]];
    b=(c==2?0n:(b>>1n)&cf)|(c==1?0n:(b&gp)|((b>>1n)&be));
    LB[i]=b;
  }
  for(let i=0;i<n;i++){
    const id=idx[i];
    if(g[id])continue;
    const f=LF[i],bb=LB[i+1];
    const c1=((f&cf)<<1n)&bb,c0=((f&gp)|((f&be)<<1n))&bb;
    if(!c1&&!c0)return false;
    if(!c1){g[id]=2;ch.push(id);}
    else if(!c0){g[id]=1;ch.push(id);}
  }
  return true;
}
function ls(g,L,ch){
  wk+=L.idx.length*3;
  if(L.S>64)return lsBig(g,L,ch);
  const{idx,cfL,cfH,gpL,gpH,beL,beH,acL,acH}=L,n=idx.length;
  let mL=1,mH=0;LFL[0]=1;LFH[0]=0;
  for(let i=0;i<n;i++){
    const c=g[idx[i]];
    let nL=0,nH=0;
    if(c!=2){nL=(mL&cfL)<<1;nH=((mH&cfH)<<1)|((mL&cfL)>>>31);}
    if(c!=1){
      const eL=mL&beL,eH=mH&beH;
      nL|=(mL&gpL)|(eL<<1);nH|=(mH&gpH)|((eH<<1)|(eL>>>31));
    }
    mL=nL;mH=nH;
    if(!(mL|mH))return false;
    LFL[i+1]=mL;LFH[i+1]=mH;
  }
  if(!((mL&acL)|(mH&acH)))return false;
  LBL[n]=acL;LBH[n]=acH;
  let bL=acL,bH=acH;
  for(let i=n-1;i>=0;i--){
    const c=g[idx[i]];
    let nL=0,nH=0;
    if(c!=2){nL=((bL>>>1)|((bH&1)<<31))&cfL;nH=(bH>>>1)&cfH;}
    if(c!=1){
      const sL=(bL>>>1)|((bH&1)<<31),sH=bH>>>1;
      nL|=(bL&gpL)|(sL&beL);nH|=(bH&gpH)|(sH&beH);
    }
    bL=nL;bH=nH;
    LBL[i]=bL;LBH[i]=bH;
  }
  for(let i=0;i<n;i++){
    const id=idx[i];
    if(g[id])continue;
    const fL=LFL[i],fH=LFH[i],bL2=LBL[i+1],bH2=LBH[i+1];
    const c1=((fL&cfL)<<1)&bL2|(((fH&cfH)<<1)|((fL&cfL)>>>31))&bH2;
    const eL=fL&beL,eH=fH&beH;
    const c0=((fL&gpL)|(eL<<1))&bL2|((fH&gpH)|((eH<<1)|(eL>>>31)))&bH2;
    if(!c1&&!c0)return false;
    if(!c1){g[id]=2;ch.push(id);}
    else if(!c0){g[id]=1;ch.push(id);}
  }
  return true;
}
function prop(g,P,q,tr,dt){
  const inQ=new Uint8Array(P.lines.length),ch=[];
  for(const li of q)inQ[li]=1;
  while(q.length){
    if(wk>WM)return -1;
    const li=q.pop();
    inQ[li]=0;ch.length=0;
    if(!ls(g,P.lines[li],ch))return 0;
    for(const id of ch){
      tr.push(id);
      const r=P.ro[id],c=P.co[id];
      dt.add(r);dt.add(c);
      if(!inQ[r]){inQ[r]=1;q.push(r);}
      if(!inQ[c]){inQ[c]=1;q.push(c);}
    }
  }
  return 1;
}
const BLO=new Int32Array(72),BHI=new Int32Array(72),CLO=new Int32Array(72),CHI=new Int32Array(72);
function marg(g,L,out,sc){
  const{idx,S,AC,CT}=L,n=idx.length;
  wk+=n*S>>1;
  const fw=sc.fw,bw=sc.bw;
  fw[0]=1;
  BLO[0]=0;BHI[0]=0;
  for(let i=0;i<n;i++){
    const c=g[idx[i]],a=i*S,b=(i+1)*S;
    fw.fill(0,b+BLO[i],b+Math.min(S-1,BHI[i]+1)+1);
    let lo=S,hi=-1;
    for(let s=BLO[i];s<=BHI[i];s++){
      const v=fw[a+s];if(!v)continue;
      const t=CT[s];
      if(t<2&&c!=2){fw[b+s+1]+=v;if(s+1<lo)lo=s+1;if(s+1>hi)hi=s+1;}
      if(c!=1){
        if(t==0||t==3){fw[b+s]+=v;if(s<lo)lo=s;if(s>hi)hi=s;}
        else if(t==2){fw[b+s+1]+=v;if(s+1<lo)lo=s+1;if(s+1>hi)hi=s+1;}
      }
    }
    BLO[i+1]=lo;BHI[i+1]=hi;
  }
  let tot=0,bLo=S,bHi=-1;
  for(let s=0;s<S;s++)if(AC[s]){bw[n*S+s]=1;tot+=fw[n*S+s];if(s<bLo)bLo=s;if(s>bHi)bHi=s;}
  if(!tot)return 0;
  if(bHi+1<S)bw[n*S+bHi+1]=0;
  if(bLo>0)bw[n*S+bLo-1]=0;
  CLO[n]=bLo;CHI[n]=bHi;
  for(let i=n-1;i>=0;i--){
    const c=g[idx[i]],a=i*S,b=(i+1)*S;
    let lo=S,hi=-1;
    const s0=Math.max(0,CLO[i+1]-1),s1=CHI[i+1];
    for(let s=s0;s<=s1;s++){
      let v=0;
      const t=CT[s];
      if(t<2&&c!=2)v+=bw[b+s+1];
      if(c!=1){if(t==0||t==3)v+=bw[b+s];else if(t==2)v+=bw[b+s+1];}
      bw[a+s]=v;
      if(v){if(s<lo)lo=s;if(s>hi)hi=s;}
    }
    CLO[i]=lo;CHI[i]=hi;
    if(hi+1<S)bw[a+hi+1]=0;
    if(lo>0)bw[a+lo-1]=0;
  }
  for(let i=0;i<n;i++){
    const id=idx[i];
    if(g[id])continue;
    let f=0;
    const a=i*S,b=(i+1)*S;
    const fs0=Math.max(BLO[i],CLO[i+1]-1),fs1=Math.min(BHI[i],CHI[i+1]);
    for(let s=fs0;s<=fs1;s++)if(CT[s]<2)f+=fw[a+s]*bw[b+s+1];
    out[id]=f/tot;
  }
  return tot;
}
function lineMsg(g,L,wi,out,sc){
  const{idx,S,AC,CT}=L,n=idx.length;
  wk+=n*S>>1;
  const fw=sc.fw,bw=sc.bw;
  fw[0]=1;
  BLO[0]=0;BHI[0]=0;
  for(let i=0;i<n;i++){
    const c=g[idx[i]],a1=c==2?0:wi[i],a0=c==1?0:1-wi[i],a=i*S,b=(i+1)*S;
    fw.fill(0,b+BLO[i],b+Math.min(S-1,BHI[i]+1)+1);
    let sum=0,lo=S,hi=-1;
    for(let s=BLO[i];s<=BHI[i];s++){
      const v=fw[a+s];if(!v)continue;
      const t=CT[s];
      if(t==0){
        if(a1){fw[b+s+1]+=v*a1;sum+=v*a1;if(s+1<lo)lo=s+1;if(s+1>hi)hi=s+1;}
        if(a0){fw[b+s]+=v*a0;sum+=v*a0;if(s<lo)lo=s;if(s>hi)hi=s;}
      }
      else if(t==1){if(a1){fw[b+s+1]+=v*a1;sum+=v*a1;if(s+1<lo)lo=s+1;if(s+1>hi)hi=s+1;}}
      else if(t==2){if(a0){fw[b+s+1]+=v*a0;sum+=v*a0;if(s+1<lo)lo=s+1;if(s+1>hi)hi=s+1;}}
      else if(a0){fw[b+s]+=v*a0;sum+=v*a0;if(s<lo)lo=s;if(s>hi)hi=s;}
    }
    if(!sum)return false;
    BLO[i+1]=lo;BHI[i+1]=hi;
    const inv=1/sum;for(let s=lo;s<=hi;s++)fw[b+s]*=inv;
  }
  let tot=0;
  let bLo=S,bHi=-1;
  for(let s=0;s<S;s++)if(AC[s]){bw[n*S+s]=1;tot+=fw[n*S+s];if(s<bLo)bLo=s;if(s>bHi)bHi=s;}
  if(bHi+1<S)bw[n*S+bHi+1]=0;
  if(bLo>0)bw[n*S+bLo-1]=0;
  if(!tot)return false;
  CLO[n]=bLo;CHI[n]=bHi;
  for(let i=n-1;i>=0;i--){
    const c=g[idx[i]],a1=c==2?0:wi[i],a0=c==1?0:1-wi[i],a=i*S,b=(i+1)*S;
    let sum=0,lo=S,hi=-1;
    const s0=Math.max(0,CLO[i+1]-1),s1=CHI[i+1];
    for(let s=s0;s<=s1;s++){
      const t=CT[s];
      const v=t==0?a1*bw[b+s+1]+a0*bw[b+s]:t==1?a1*bw[b+s+1]:t==2?a0*bw[b+s+1]:a0*bw[b+s];
      bw[a+s]=v;sum+=v;
      if(v){if(s<lo)lo=s;if(s>hi)hi=s;}
    }
    if(!sum)return false;
    CLO[i]=lo;CHI[i]=hi;
    if(hi+1<S)bw[a+hi+1]=0;
    if(lo>0)bw[a+lo-1]=0;
    const inv=1/sum;for(let s=lo;s<=hi;s++)bw[a+s]*=inv;
  }
  for(let i=0;i<n;i++){
    const id=idx[i];
    if(g[id]){out[i]=g[id]==1?1:0;continue;}
    let m1=0,m0=0;
    const a=i*S,b=(i+1)*S;
    const s0=Math.max(BLO[i],CLO[i]),s1=Math.min(BHI[i],CHI[i]);
    for(let s=s0;s<=s1;s++){
      const fv=fw[a+s];if(!fv)continue;
      const t=CT[s];
      if(t==0){m1+=fv*bw[b+s+1];m0+=fv*bw[b+s];}
      else if(t==1)m1+=fv*bw[b+s+1];
      else if(t==2)m0+=fv*bw[b+s+1];
      else m0+=fv*bw[b+s];
    }
    out[i]=m1+m0>0?m1/(m1+m0):0.5;
  }
  return true;
}
function bp(g,P,st,it,dp,bias){
  for(let k=0;k<it;k++){
    let dl=0;
    for(let li=0;li<P.lines.length;li++){
      const L=P.lines[li],src=li<P.h?st.mc:st.mr,dst=li<P.h?st.mr:st.mc;
      let has=false;
      for(let i=0;i<L.idx.length;i++){const id=L.idx[i];{const v=src[id]+(bias?bias[id]:0);st.wi[i]=v<1e-9?1e-9:v>1-1e-9?1-1e-9:v;}if(!g[id])has=true;}
      if(!has)continue;
      if(!lineMsg(g,L,st.wi,st.out,st.sc))return false;
      for(let i=0;i<L.idx.length;i++){
        const id=L.idx[i],nv=dp*dst[id]+(1-dp)*st.out[i];
        dl=Math.max(dl,Math.abs(nv-dst[id]));
        dst[id]=nv;
      }
    }
    if(wk>WM)return false;
    if(dl<1e-4)break;
  }
  return true;
}
const blf=(st,id)=>{
  const a=st.mr[id]*st.mc[id],b=(1-st.mr[id])*(1-st.mc[id]);
  return a+b>0?a/(a+b):0.5;
};
function pls(g,L,cap){
  const{idx,S,AC,CT}=L,n=idx.length;
  wk+=n*S>>1;
  const bw=new Array(n+1);
  let cur=new Uint8Array(S);
  for(let s=0;s<S;s++)if(AC[s])cur[s]=1;
  bw[n]=cur;
  for(let i=n-1;i>=0;i--){
    const c=g[idx[i]],pr=new Uint8Array(S);
    for(let s=0;s<S;s++){
      const t=CT[s];
      if(t<2&&c!=2&&cur[s+1])pr[s]=1;
      if(c!=1){
        if((t==0||t==3)&&cur[s])pr[s]=1;
        if(t==2&&cur[s+1])pr[s]=1;
      }
    }
    bw[i]=pr;cur=pr;
  }
  const res=[],path=[];
  (function walk(i,s){
    if(res.length>=cap)return;
    if(i==n){res.push(path.slice());return;}
    const c=g[idx[i]],id=idx[i],t=CT[s];
    if(t<2&&c!=2&&bw[i+1][s+1]){path.push([id,1]);walk(i+1,s+1);path.pop();}
    if(c!=1){
      if((t==0||t==3)&&bw[i+1][s]){path.push([id,2]);walk(i+1,s);path.pop();}
      if(t==2&&bw[i+1][s+1]){path.push([id,2]);walk(i+1,s+1);path.pop();}
    }
  })(0,0);
  return res;
}
function probe(g,P,id,pcap){
  const res={};
  for(const v of[1,2]){
    const tr=[],dt=new Set(),sv=WM;
    WM=Math.min(sv,wk+(pcap||30000));
    g[id]=v;
    const r=prop(g,P,[P.ro[id],P.co[id]],tr,dt);
    WM=sv;
    let unk=0;
    for(const x of g)if(!x)unk++;
    res[v==1?'f':'e']={st:r==0?0:r<0?(wk>sv?3:2):unk==0?1:2,g:r!=0?g.slice():null,gn:tr.length};
    g[id]=0;
    for(const c of tr)g[c]=0;
  }
  return res;
}
function vfy(g,P){
  const t=g.slice(),tr=[],dt=new Set();
  if(prop(t,P,P.al.slice(),tr,dt)!=1)return null;
  for(const v of t)if(!v)return null;
  return t;
}
const hk=(st,i)=>(i*2654435761+st.rs*2246822519)>>>0;
function rLines(g,P){
  const out=[];
  for(let li=0;li<P.lines.length;li++){
    const L=P.lines[li];
    let u=0;
    for(const id of L.idx)if(!g[id])u++;
    if(u>0)out.push([u,li,u*100+(L.idx.length-L.oc)]);
  }
  out.sort((a,b)=>a[2]-b[2]||a[1]-b[1]);
  return out;
}
const nU=g=>{let u=0;for(const v of g)if(!v)u++;return u;};
const INF=1e9;
function lineCosts(g,L,sc,c1,c0){
  const{idx,S,AC,CT}=L,n=idx.length;
  wk+=n*S>>1;
  const fw=sc.cf,bw=sc.cb;
  fw[0]=0;
  BLO[0]=0;BHI[0]=0;
  for(let i=0;i<n;i++){
    const c=g[idx[i]],a=i*S,b=(i+1)*S,cf=c==2?1:0,ce=c==1?1:0;
    fw.fill(INF,b+BLO[i],b+Math.min(S-1,BHI[i]+1)+1);
    let lo=S,hi=-1;
    for(let s=BLO[i];s<=BHI[i];s++){
      const v=fw[a+s];if(v>=INF)continue;
      const t=CT[s];
      if(t<2){if(v+cf<fw[b+s+1])fw[b+s+1]=v+cf;if(s+1<lo)lo=s+1;if(s+1>hi)hi=s+1;}
      if(t==0||t==3){if(v+ce<fw[b+s])fw[b+s]=v+ce;if(s<lo)lo=s;if(s>hi)hi=s;}
      else if(t==2){if(v+ce<fw[b+s+1])fw[b+s+1]=v+ce;if(s+1<lo)lo=s+1;if(s+1>hi)hi=s+1;}
    }
    BLO[i+1]=lo;BHI[i+1]=hi;
  }
  let cost=INF,bLo=S,bHi=-1;
  for(let s=0;s<S;s++)if(AC[s]){bw[n*S+s]=0;if(fw[n*S+s]<cost)cost=fw[n*S+s];if(s<bLo)bLo=s;if(s>bHi)bHi=s;}
  if(bHi+1<S)bw[n*S+bHi+1]=INF;
  if(bLo>0)bw[n*S+bLo-1]=INF;
  CLO[n]=bLo;CHI[n]=bHi;
  for(let i=n-1;i>=0;i--){
    const c=g[idx[i]],a=i*S,b=(i+1)*S,cf=c==2?1:0,ce=c==1?1:0;
    let lo=S,hi=-1;
    const s0=Math.max(0,CLO[i+1]-1),s1=CHI[i+1];
    for(let s=s0;s<=s1;s++){
      const t=CT[s];let v=INF;
      if(t<2&&bw[b+s+1]+cf<v)v=bw[b+s+1]+cf;
      if(t==0||t==3){if(bw[b+s]+ce<v)v=bw[b+s]+ce;}
      else if(t==2&&bw[b+s+1]+ce<v)v=bw[b+s+1]+ce;
      bw[a+s]=v;
      if(v<INF){if(s<lo)lo=s;if(s>hi)hi=s;}
    }
    CLO[i]=lo;CHI[i]=hi;
    if(hi+1<S)bw[a+hi+1]=INF;
    if(lo>0)bw[a+lo-1]=INF;
  }
  for(let i=0;i<n;i++){
    const c=g[idx[i]],a=i*S,b=(i+1)*S;
    let b1=INF,b0=INF;
    const s0=Math.max(BLO[i],CLO[i]),s1=Math.min(BHI[i],CHI[i]);
    for(let s=s0;s<=s1;s++){
      const fv=fw[a+s];if(fv>=INF)continue;
      const t=CT[s];
      if(t<2&&fv+bw[b+s+1]<b1)b1=fv+bw[b+s+1];
      if(t==0||t==3){if(fv+bw[b+s]<b0)b0=fv+bw[b+s];}
      else if(t==2&&fv+bw[b+s+1]<b0)b0=fv+bw[b+s+1];
    }
    c1[i]=b1+(c==2?1:0);
    c0[i]=b0+(c==1?1:0);
  }
  return cost;
}
function gridCost(g,P,st){
  let tot=0;
  for(let li=0;li<P.lines.length;li++)tot+=lineCosts(g,P.lines[li],st.sc,st.c1,st.c0);
  return tot;
}
function complete(g,P,st){
  const t=g.slice();
  let need=false;
  for(const v of t)if(!v){need=true;break;}
  if(!need)return t;
  for(let i=0;i<t.length;i++){st.mr[i]=0.5;st.mc[i]=0.5;}
  const ok=bp(t,P,st,20,0.5);
  for(let i=0;i<t.length;i++)if(!t[i])t[i]=ok?(blf(st,i)>=0.5?1:2):(rnd()<0.5?1:2);
  return t;
}
function repair(g0,P,st,lim,lock){
  const g=g0.slice();
  const nl=P.lines.length;
  const cache=[];
  for(let li=0;li<nl;li++)cache.push({c1:new Int32Array(71),c0:new Int32Array(71),cost:0,dirty:true});
  const refresh=li=>{
    const c=cache[li];
    c.cost=lineCosts(g,P.lines[li],st.sc,c.c1,c.c0);
    c.dirty=false;
    return c.cost;
  };
  let total=0;
  for(let li=0;li<nl;li++)total+=refresh(li);
  if(!total)return{g,tot:0};
  let bestTot=total,bestG=g.slice();
  const tabu=new Int32Array(g.length).fill(-1);
  let step=0,lastImprove=0;
  const viol=[];
  while(wk<lim){
    wk+=400;step++;
    viol.length=0;
    for(let li=0;li<nl;li++)if(cache[li].cost>0)viol.push(li);
    if(!viol.length)return{g,tot:0};
    let pick=viol[0],acc=0;
    const target=rnd()*total;
    for(const li of viol){acc+=cache[li].cost;if(acc>=target){pick=li;break;}}
    const L=P.lines[pick];
    if(cache[pick].dirty)refresh(pick);
    const pc=cache[pick];
    let bId=-1,bDelta=INF,bRow=0,bCol=0;
    const noise=rnd()<0.04;
    for(let i=0;i<L.idx.length;i++){
      const id=L.idx[i];
      if(lock[id])continue;
      const other=pick<P.h?P.co[id]:P.ro[id];
      if(cache[other].dirty)refresh(other);
      const oc=cache[other];
      const oi=pick<P.h?P.cp[id]:P.rp[id];
      const dRow=(g[id]==1?pc.c0[i]:pc.c1[i])-pc.cost;
      const dCol=(g[id]==1?oc.c0[oi]:oc.c1[oi])-oc.cost;
      const delta=dRow+dCol;
      if(noise){if(rnd()<0.2){bId=id;bDelta=delta;}}
      else if(delta<bDelta&&!(tabu[id]>step&&total+delta>=bestTot)){bDelta=delta;bId=id;bRow=pick;bCol=other;}
    }
    if(bId<0){lastImprove=step;continue;}
    const r=P.ro[bId],c=P.co[bId];
    const oldR=cache[r].cost,oldC=cache[c].cost;
    g[bId]=3-g[bId];
    tabu[bId]=step+8+Math.floor(rnd()*24);
    total+=refresh(r)+refresh(c)-oldR-oldC;
    if(total<bestTot){bestTot=total;bestG=g.slice();lastImprove=step;}
    if(!total)return{g,tot:0};
    if(step-lastImprove>900&&bestTot<=6){
      lastImprove=step;
      wk+=2000000;
      g.set(bestG);
      for(let li=0;li<nl;li++)refresh(li);
      total=bestTot;
      viol.length=0;
      for(let li=0;li<nl;li++)if(cache[li].cost>0)viol.push(li);
      let improved=false;
      outer:
      for(const li of viol){
        const L2=P.lines[li];
        const cells=L2.idx.filter(id=>!lock[id]);
        for(let a=0;a<cells.length;a++)for(let b=a+1;b<cells.length;b++){
          const i1=cells[a],i2=cells[b];
          const aff=[...new Set([P.ro[i1],P.co[i1],P.ro[i2],P.co[i2]])];
          const old=aff.map(x=>cache[x].cost);
          g[i1]=3-g[i1];g[i2]=3-g[i2];
          let nt=total;
          aff.forEach((x,j)=>{nt+=refresh(x)-old[j];});
          if(nt<total){total=nt;improved=true;break outer;}
          g[i1]=3-g[i1];g[i2]=3-g[i2];
          for(const x of aff)refresh(x);
        }
      }
      if(improved){
        if(total<bestTot){bestTot=total;bestG=g.slice();}
        if(!total)return{g,tot:0};
        continue;
      }
    }
    if(step-lastImprove>2500){
      lastImprove=step;
      const k=6+Math.floor(rnd()*14);
      for(let j=0;j<k;j++){
        const li=viol[Math.floor(rnd()*viol.length)];
        const L2=P.lines[li];
        const id=L2.idx[Math.floor(rnd()*L2.idx.length)];
        if(lock[id])continue;
        const rr=P.ro[id],cc=P.co[id];
        const oR=cache[rr].cost,oC=cache[cc].cost;
        g[id]=3-g[id];
        total+=refresh(rr)+refresh(cc)-oR-oC;
      }
      if(total<bestTot){bestTot=total;bestG=g.slice();}
      if(!total)return{g,tot:0};
    }
  }
  return{g:bestG,tot:bestTot};
}
function search(g,P,st,cap,nd){
  if(++nd.n>cap)return null;
  const unk=nU(g);
  if(unk<st.bU){st.bU=unk;st.best=g.slice();}
  if(!unk)return vfy(g,P);
  for(;;){
    const lines=rLines(g,P);
    if(!lines.length)return vfy(g,P);
    let inf=false;
    const tight=[],seen=new Set();
    for(const[u,li]of lines){
      if(u>4)break;
      for(const id of P.lines[li].idx)if(!g[id]&&!seen.has(id)){seen.add(id);tight.push(id);}
      if(tight.length>=12)break;
    }
    for(const id of tight){
      const{f,e}=probe(g,P,id);
      if(f.st==1)return vfy(f.g,P);
      if(e.st==1)return vfy(e.g,P);
      if(f.st==3||e.st==3)return null;
      if(f.st==0&&e.st==0)return null;
      if(f.st==0||e.st==0){g.set(f.st==0?e.g:f.g);inf=true;break;}
    }
    if(inf){
      if(!nU(g))return g.slice();
      continue;
    }
    let bLi=-1,bTot=Infinity;
    for(const[,li]of lines.slice(0,6)){
      const t=marg(g,P.lines[li],st.tmp,st.sc);
      if(!t)return null;
      if(t<bTot){bTot=t;bLi=li;}
      if(wk>WM)return null;
    }
    const L=P.lines[bLi];
    marg(g,L,st.tmp,st.sc);
    if(bTot<=24){
      const scored=pls(g,L,24).map(pl=>{
        let sc=0,sig=0;
        for(const[id,v]of pl){
          if(!g[id]){const bp=st.bl?st.bl[id]:st.tmp[id];sc+=v==1?bp:1-bp;}
          sig=(sig*31+v+1)>>>0;
        }
        return{pl,sc,key:hk(st,sig)};
      });
      scored.sort((a,b)=>b.sc-a.sc||a.key-b.key);
      for(const{pl}of scored){
        const t=g.slice(),q=[];
        for(const[id,v]of pl)if(!t[id]){t[id]=v;q.push(P.ro[id],P.co[id]);}
        const tr=[],dt=new Set();
        const r=prop(t,P,q,tr,dt);
        if(r==0)continue;
        if(r<0)return null;
        if(!nU(t))return vfy(t,P);
        const sv=search(t,P,st,cap,nd);
        if(sv)return sv;
        if(wk>WM||nd.n>cap)return null;
      }
      return null;
    }
    const cand=[];
    for(const id of L.idx){
      if(g[id])continue;
      const bp=st.bl?st.bl[id]:st.tmp[id];
      cand.push({id,sk:Math.abs(bp-0.5)+Math.abs(st.tmp[id]-0.5),key:hk(st,id)});
    }
    cand.sort((a,b)=>b.sk-a.sk||a.key-b.key);
    let br=null;
    for(const{id}of cand.slice(0,6)){
      const{f,e}=probe(g,P,id);
      if(f.st==1)return vfy(f.g,P);
      if(e.st==1)return vfy(e.g,P);
      if(f.st==3||e.st==3)return null;
      if(f.st==0&&e.st==0)return null;
      if(f.st==0||e.st==0){g.set(f.st==0?e.g:f.g);inf=true;break;}
      const score=Math.min(f.gn,e.gn)*4096+f.gn+e.gn,key=hk(st,id);
      if(!br||score>br.score||(score==br.score&&key<br.key))br={id,score,key,f,e};
    }
    if(inf){
      if(!nU(g))return g.slice();
      continue;
    }
    if(!br)return null;
    const bv=st.bl?st.bl[br.id]:0.5;
    const order=Math.abs(bv-0.5)>0.25?(bv>=0.5?[br.f,br.e]:[br.e,br.f]):(br.f.gn>=br.e.gn?[br.f,br.e]:[br.e,br.f]);
    for(const side of order){
      const sv=search(side.g,P,st,cap,nd);
      if(sv)return sv;
      if(wk>WM||nd.n>cap)return null;
    }
    return null;
  }
}
function finish(g,P,st,guide,cap,nd){
  if(++nd.n>cap)return null;
  const unk=nU(g);
  if(unk<st.bU){st.bU=unk;st.best=g.slice();}
  if(!unk)return vfy(g,P);
  for(;;){
    const lines=rLines(g,P);
    if(!lines.length)return vfy(g,P);
    const seen=new Set(),probeSet=[];
    for(const[u,li]of lines){
      if(u>5)break;
      for(const id of P.lines[li].idx)if(!g[id]&&!seen.has(id)){seen.add(id);probeSet.push(id);}
      if(probeSet.length>=12)break;
    }
    if(!probeSet.length){
      const L=P.lines[lines[0][1]];
      for(const id of L.idx)if(!g[id])probeSet.push(id);
      probeSet.length=Math.min(probeSet.length,12);
    }
    let br=null,inf=false;
    for(const id of probeSet){
      const{f,e}=probe(g,P,id,12000);
      if(f.st==1)return vfy(f.g,P);
      if(e.st==1)return vfy(e.g,P);
      if(f.st==3||e.st==3)return null;
      if(f.st==0&&e.st==0)return null;
      if(f.st==0||e.st==0){g.set(f.st==0?e.g:f.g);inf=true;break;}
      const score=Math.min(f.gn,e.gn)*4096+f.gn+e.gn,key=hk(st,id);
      if(!br||score>br.score||(score==br.score&&key<br.key))br={id,score,key,f,e};
    }
    if(inf){
      const u2=nU(g);
      if(u2<st.bU){st.bU=u2;st.best=g.slice();}
      if(!u2)return g.slice();
      continue;
    }
    if(!br)return null;
    const gv=guide?guide[br.id]:0;
    let order=gv==1?[br.f,br.e]:gv==2?[br.e,br.f]:(br.f.gn>=br.e.gn?[br.f,br.e]:[br.e,br.f]);
    if(st.flip)order=[order[1],order[0]];
    for(const side of order){
      const sv=finish(side.g,P,st,guide,cap,nd);
      if(sv)return sv;
      if(wk>WM||nd.n>cap)return null;
    }
    return null;
  }
}
function propF(g,P,q){
  const inQ=new Uint8Array(P.lines.length),ch=[];
  for(const li of q)inQ[li]=1;
  while(q.length){
    if(wk>WM)return{r:-1,fail:-1};
    const li=q.pop();
    inQ[li]=0;ch.length=0;
    if(!ls(g,P.lines[li],ch))return{r:0,fail:li};
    for(const id of ch){
      const r=P.ro[id],c=P.co[id];
      if(!inQ[r]){inQ[r]=1;q.push(r);}
      if(!inQ[c]){inQ[c]=1;q.push(c);}
    }
  }
  return{r:1,fail:-1};
}
function unfixViolated(full,P,st){
  const g=full.slice();
  for(let li=0;li<P.lines.length;li++)
    if(lineCosts(full,P.lines[li],st.sc,st.c1,st.c0)>0)for(const id of P.lines[li].idx)g[id]=0;
  const res=propF(g,P,P.al.slice());
  return res.r==1?g:null;
}
function decimate(g,P,st,par,lim){
  for(let i=0;i<g.length;i++){st.mr[i]=0.5+(rnd()-0.5)*par[0];st.mc[i]=0.5+(rnd()-0.5)*par[0];}
  const stack=[],tabu=new Map();
  const bias=par[5]?new Float64Array(g.length):null;
  let bt=0;
  const noteDeep=()=>{
    const u=nU(g);
    if(u<st.dU){st.dU=u;st.deep=g.slice();}
  };
  noteDeep();
  while(wk<lim){
    if(!bp(g,P,st,par[4],par[3],bias))return null;
    if(bias)for(let id=0;id<g.length;id++)if(!g[id])bias[id]=Math.max(-0.4,Math.min(0.4,bias[id]+0.05*(blf(st,id)-0.5)));
    const cand=[];
    for(let id=0;id<g.length;id++){
      if(g[id])continue;
      let p=blf(st,id);
      if(tabu.has(id))p=tabu.get(id)==1?0.001:0.999;
      cand.push([id,p,Math.abs(p-0.5)]);
    }
    if(!cand.length)return g.slice();
    cand.sort((x,y)=>y[2]-x[2]||x[0]-y[0]);
    let batch=cand.filter(c=>c[1]>par[1]||c[1]<1-par[1]).slice(0,par[2]);
    if(!batch.length)batch=cand.slice(0,1);
    stack.push({g:g.slice(),batch,mr:st.mr.slice(),mc:st.mc.slice()});
    const q=[];
    for(const[id,p]of batch){g[id]=p>=0.5?1:2;q.push(P.ro[id],P.co[id]);}
    st.tr.length=0;st.dt.clear();
    const r=prop(g,P,q,st.tr,st.dt);
    if(r<0)return null;
    if(r==1){
      if(!nU(g))return g.slice();
      noteDeep();
      continue;
    }
    let rec=false;
    while(stack.length&&bt<800){
      bt++;
      const e=stack.pop();
      g.set(e.g);st.mr.set(e.mr);st.mc.set(e.mc);
      let worst=e.batch[0];
      for(const c of e.batch)if(c[2]<worst[2])worst=c;
      const ap=worst[1]>=0.5?1:2;
      tabu.set(worst[0],ap);
      g[worst[0]]=3-ap;
      st.tr.length=0;st.dt.clear();
      const r2=prop(g,P,[P.ro[worst[0]],P.co[worst[0]]],st.tr,st.dt);
      if(r2==1){rec=true;noteDeep();break;}
      if(r2<0)return null;
    }
    if(!rec)return null;
  }
  return null;
}
function solve(P,prev){
  const g=new Int8Array(P.w*P.h);
  const st={
    tr:[],dt:new Set(P.al),
    mr:new Float64Array(g.length),mc:new Float64Array(g.length),
    tmp:new Float64Array(g.length),
    wi:new Float64Array(71),out:new Float64Array(71),
    sc:{fw:new Float64Array(71*P.ms),bw:new Float64Array(71*P.ms),cf:new Int32Array(71*P.ms),cb:new Int32Array(71*P.ms)},
    c1:new Int32Array(71),c0:new Int32Array(71),
    deep:null,dU:1e9,best:null,bU:1e9,bl:null,rs:0,
  };
  if(prop(g,P,P.al.slice(),st.tr,st.dt)==0)return g;
  st.deep=g.slice();
  st.dU=nU(g);
  if(!st.dU)return g;
  const lock=new Uint8Array(g.length);
  for(let i=0;i<g.length;i++)if(g[i])lock[i]=1;
  let bestPartial=g.slice(),bestScore=st.dU;
  const notePartial=pg=>{
    const u=nU(pg);
    if(u<bestScore){bestScore=u;bestPartial=pg.slice();}
  };
  let bestFull=null,bestFullTot=Infinity;
  const tryRepair=(from,lim)=>{
    const full=complete(from,P,st);
    const r=repair(full,P,st,lim,lock);
    if(r.tot==0){
      const v=vfy(r.g,P);
      if(v)return v;
    }
    if(r.tot<bestFullTot){bestFullTot=r.tot;bestFull=r.g;}
    return null;
  };
  if(prev){
    const r=tryRepair(prev,Math.floor(wk+(WM-wk)*0.3));
    if(r)return r;
    if(wk>=WM)return bestFull||bestPartial;
    if(curPass==2&&bestFull){
      const sv=WM;
      WM=Math.min(sv,Math.floor(wk+(WM-wk)*0.85));
      for(let rr=0;rr<8;rr++){
        st.rs=rr;
        const nd={n:0};
        st.flip=rr%2==1;
        const svd=finish(g.slice(),P,st,bestFull,300*(3**rr),nd);
        if(svd)return svd;
        if(wk>WM)break;
      }
      WM=sv;
      if(st.best)notePartial(st.best);
      if(wk<WM){
        const r2=tryRepair(bestFull,Math.floor(wk+(WM-wk)*0.5));
        if(r2)return r2;
      }
      if(bestFull&&wk<WM){
        const ug=unfixViolated(bestFull,P,st)||g;
        const sv2=WM;
        for(let rr=0;rr<8;rr++){
          st.rs=rr;
          const nd={n:0};
          st.flip=rr%2==1;
          const svd=finish(ug.slice(),P,st,bestFull,300*(3**rr),nd);
          if(svd)return svd;
          if(wk>WM)break;
        }
        WM=sv2;
      }
      return bestFull||bestPartial;
    }
  }
  const params=prev?[
    [0.1,0.99,12,0.4,3,1],[0.3,0.985,6,0.3,4,1],[0.05,0.995,20,0.5,3,1],[0.5,0.98,4,0.25,4,1],
    [0.02,0.99,30,0.5,2],[0.15,0.995,10,0.3,3],[0.3,0.98,5,0.7,2],[0.5,0.999,3,0.2,4],
    [0.25,0.99,12,0.45,3,1],[0.6,0.995,4,0.3,5,1],[0.08,0.98,25,0.55,2,1],[0.35,0.999,7,0.25,6,1],
  ]:[
    [0.02,0.99,30,0.5,2],[0.15,0.995,10,0.3,3],[0.3,0.98,5,0.7,2],
    [0.5,0.999,3,0.2,4],[0.1,0.97,15,0.5,3],[0.8,0.99,8,0.4,4],
    [0.05,0.995,20,0.6,2],[0.4,0.985,6,0.35,3],
    [0.25,0.99,12,0.45,3],[0.6,0.995,4,0.3,5],[0.08,0.98,25,0.55,2],[0.35,0.999,7,0.25,6],
  ];
  const pA=Math.floor(wk+(WM-wk)*(prev?0.4:0.55));
  for(const par of params){
    if(wk>pA)break;
    const lim=Math.min(pA,wk+Math.floor((pA-wk)*0.35)+100000);
    const res=decimate(g.slice(),P,st,par,lim);
    if(res)return res;
    if(st.deep)notePartial(st.deep);
  }
  st.best=st.deep.slice();st.bU=st.dU;
  const runSearch=(start,until)=>{
    const sv=WM;
    WM=Math.min(sv,until);
    for(let r=0;r<12;r++){
      st.rs=r;
      const nd={n:0},cap=60*(4**r);
      for(let i=0;i<start.length;i++){st.mr[i]=0.5+(rnd()-0.5)*0.02;st.mc[i]=0.5+(rnd()-0.5)*0.02;}
      st.bl=bp(start,P,st,25,0.5)?new Float64Array(start.length):null;
      if(st.bl)for(let i=0;i<start.length;i++)st.bl[i]=start[i]?start[i]==1?1:0:blf(st,i);
      const svd=search(start.slice(),P,st,cap,nd);
      if(svd)return svd;
      if(wk>WM)break;
    }
    WM=sv;
    if(st.best)notePartial(st.best);
    return null;
  };
  const runFinish=(start,guide,until)=>{
    const sv=WM;
    WM=Math.min(sv,until);
    for(let rr=0;rr<8;rr++){
      st.rs=rr;
      const nd={n:0};
      st.flip=rr%2==1;
      const svd=finish(start.slice(),P,st,guide,300*(3**rr),nd);
      if(svd)return svd;
      if(wk>WM)break;
    }
    WM=sv;
    if(st.best)notePartial(st.best);
    return null;
  };
  let svd=null;
  if(!prev){
    if(st.dU<nU(g))svd=runSearch(st.deep,Math.floor(wk+(WM-wk)*0.6));
    if(svd)return svd;
    if(wk<WM)svd=runSearch(g,WM);
    if(svd)return svd;
    return bestPartial;
  }
  if(bestFull&&wk<WM){
    svd=runFinish(g,bestFull,Math.floor(wk+(WM-wk)*0.8));
    if(svd)return svd;
  }
  if(wk<WM){
    const r=tryRepair(bestFull||bestPartial,Math.floor(wk+(WM-wk)*0.5));
    if(r)return r;
  }
  if(bestFull&&wk<WM){
    const ug=unfixViolated(bestFull,P,st)||g;
    svd=runFinish(ug,bestFull,WM);
    if(svd)return svd;
  }
  if(wk<WM&&st.dU<nU(g))svd=runSearch(st.deep,WM);
  if(svd)return svd;
  return bestFull||bestPartial;
}
function setup(text){
  const L=text.split('\n');
  const[w,h]=L[0].split(' ').map(Number);
  const clue=l=>l.trim()=='0'?[]:l.trim().split(' ').map(Number);
  const lines=[],ro=new Int32Array(w*h),co=new Int32Array(w*h),rp=new Int32Array(w*h),cp=new Int32Array(w*h);
  let seed=w*1000003+h*101,ms=1;
  for(let r=0;r<h;r++){
    const idx=[],cl=clue(L[1+r]);
    for(let c=0;c<w;c++){idx.push(r*w+c);ro[r*w+c]=r;rp[r*w+c]=c;}
    for(const v of cl)seed=(seed*31+v)&0x7fffffff;
    const m=masks(cl);ms=Math.max(ms,m.S);
    lines.push({idx,...m});
  }
  for(let c=0;c<w;c++){
    const idx=[],cl=clue(L[1+h+c]);
    for(let r=0;r<h;r++){idx.push(r*w+c);co[r*w+c]=h+c;cp[r*w+c]=r;}
    for(const v of cl)seed=(seed*31+v)&0x7fffffff;
    const m=masks(cl);ms=Math.max(ms,m.S);
    lines.push({idx,...m});
  }
  return{w,h,lines,ro,co,rp,cp,seed,ms,al:lines.map((_,i)=>i)};
}
const TOT=1300000000;
let curPass=0;
const ids=D(I).sort();
const puzzles=ids.map(id=>({id,P:setup(R(J(I,id,'puzzle.txt'),'utf8'))}));
puzzles.sort((a,b)=>a.P.w*a.P.h-b.P.w*b.P.h||(a.id<b.id?-1:1));
const answers=new Map(),solvedSet=new Set(),bestScoreOf=new Map();
function scoreOf(g,P){
  const st={sc:{cf:new Int32Array(71*P.ms),cb:new Int32Array(71*P.ms)},c1:new Int32Array(71),c0:new Int32Array(71)};
  return gridCost(g,P,st)*10000+nU(g);
}
function runPass(list,cap,pi){
  curPass=pi;
  const wt=p=>p.P.w*p.P.h;
  let rest=list.reduce((a,p)=>a+wt(p),0);
  for(const{id,P}of list){
    const wgt=wt({P});
    WM=Math.min(cap,wk+Math.floor((cap-wk)*wgt/rest)+50000);
    rest-=wgt;
    rs=((P.seed||1)+pi*104729)&0x7fffffff;
    const prev=answers.get(id)||null;
    const out=solve(P,prev);
    WM=TOT;
    const sc=scoreOf(out,P);
    if(!answers.has(id)||sc<(bestScoreOf.get(id)??Infinity)){
      answers.set(id,out);
      bestScoreOf.set(id,sc);
    }
    const kept=answers.get(id);
    if(!nU(kept)&&vfy(kept,P))solvedSet.add(id);
  }
}
runPass(puzzles,700000000,0);
for(let pass=1;pass<4;pass++){
  const un=puzzles.filter(p=>!solvedSet.has(p.id));
  if(!un.length||wk>=TOT)break;
  runPass(un,TOT,pass);
}
for(const{id,P}of puzzles){
  const out=answers.get(id);
  M(J(O,id),{recursive:true});
  let s='';
  for(let r=0;r<P.h;r++){
    for(let c=0;c<P.w;c++)s+=out[r*P.w+c]==1?'#':'.';
    s+='\n';
  }
  W(J(O,id,'solution.txt'),s);
}
