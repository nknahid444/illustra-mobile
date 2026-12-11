/* ==== core.js ==== */
'use strict';
/* ===== Illustra core: state, math, geometry, rendering ===== */
const $=id=>document.getElementById(id);
const svg=$('cv'),world=$('world'),shapesG=$('shapes'),over=$('over'),gdefs=$('gdefs');
const clone=o=>JSON.parse(JSON.stringify(o));
const esc=t=>String(t).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const num=v=>Math.round(v*100)/100;
const num4=v=>Math.round(v*10000)/10000;

let doc={w:1080,h:1080,ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:true,shapes:[],next:1,gnext:1};
let assets={},assetN=1,fonts={};const urlCache={};
let selIds=[],tool='select',multi=false,snapOn=false,propsOpen=true,nodeSel=null,abSel=false,ttIdx=null;
let view={x:0,y:0,z:1};
const cur={font:'sans-serif',tsize:80,fill:'#6c5ce7',fill2:'#00cec9',grad:false,fillOn:true,stroke:'#1e1e2e',sw:4,sides:6,bsize:24,esize:30,rows:4,cols:4};
const opt={penBoth:true,lock:true,toAB:true,tmode:'bw',ignBg:true,thr:128,levels:3,k:4,simp:1.2,smooth:0.6,speckle:12,detail:600,delImg:true,
  bgTol:40,bgFeather:1,bgAll:false,bgKey:null,bgPick:false,rotBy:15,sbMode:'merge'};
let hist=[],hi=-1;
let pen=null,action=null,pinch=null,sb=null,curBox=null,crop=null,guides=[];
const ptrs=new Map();

/* ---------- matrices ---------- */
const I=[1,0,0,1,0,0];
const mul=(A,B)=>[A[0]*B[0]+A[2]*B[1],A[1]*B[0]+A[3]*B[1],A[0]*B[2]+A[2]*B[3],A[1]*B[2]+A[3]*B[3],A[0]*B[4]+A[2]*B[5]+A[4],A[1]*B[4]+A[3]*B[5]+A[5]];
const Tr=(x,y)=>[1,0,0,1,x,y];
const scaleAbout=(ox,oy,sx,sy)=>[sx,0,0,sy,ox-sx*ox,oy-sy*oy];
const rotAbout=(deg,cx,cy)=>{const r=deg*Math.PI/180,c=Math.cos(r),s=Math.sin(r);return [c,s,-s,c,cx-c*cx+s*cy,cy-s*cx-c*cy];};
const xfPt=(M,x,y)=>[M[0]*x+M[2]*y+M[4],M[1]*x+M[3]*y+M[5]];
function xfNodes(nodes,M){nodes.forEach(n=>{[n.x,n.y]=xfPt(M,n.x,n.y);[n.ix,n.iy]=xfPt(M,n.ix,n.iy);[n.ox,n.oy]=xfPt(M,n.ox,n.oy);});}

/* ---------- assets (images) ---------- */
function addAsset(dataUrl){const id='a'+(assetN++);assets[id]=dataUrl;return id;}
function assetURL(id){
  if(urlCache[id])return urlCache[id];
  const d=assets[id];if(!d)return '';
  try{
    const m=/^data:([^;,]+);base64,(.*)$/.exec(d);
    const bin=atob(m[2]),u=new Uint8Array(bin.length);
    for(let i=0;i<bin.length;i++)u[i]=bin.charCodeAt(i);
    urlCache[id]=URL.createObjectURL(new Blob([u],{type:m[1]}));
  }catch(e){urlCache[id]=d;}
  return urlCache[id];
}

/* ---------- selection helpers ---------- */
const byId=id=>doc.shapes.find(s=>s.id===id)||null;
const getSels=()=>selIds.map(byId).filter(Boolean);
const getSel=()=>{const a=getSels();return a.length===1?a[0]:null;};
function expandGroup(id){
  const s=byId(id);if(!s||!s.gid)return [id];
  return doc.shapes.filter(x=>x.gid===s.gid&&x.vis).map(x=>x.id);
}
function setSel(ids){
  selIds=ids.slice();nodeSel=null;ttIdx=null;if(ids.length)abSel=false;
  render();renderProps();updateBars();
}
function toast(msg,ms){
  const t=$('toast');t.textContent=msg;t.style.display='block';
  clearTimeout(toast.t);toast.t=setTimeout(()=>{t.style.display='none';},ms||2200);
}

/* ---------- view ---------- */
const rectOf=()=>svg.getBoundingClientRect();
function toWorld(e){const r=rectOf();return{x:(e.clientX-r.left-view.x)/view.z,y:(e.clientY-r.top-view.y)/view.z};}
function applyView(){world.setAttribute('transform',`translate(${view.x} ${view.y}) scale(${view.z})`);renderOverlay();}
let autoFit=true;
function fitView(){
  const r=rectOf();autoFit=true;
  view.z=Math.max(.02,Math.min((r.width-24)/doc.w,(r.height-24)/doc.h));
  view.x=(r.width-doc.w*view.z)/2-doc.ax*view.z;
  view.y=(r.height-doc.h*view.z)/2-doc.ay*view.z;
  applyView();
}
const snap=v=>snapOn?Math.round(v/10)*10:v;

/* ---------- geometry helpers ---------- */
const mkNode=(x,y)=>({x,y,ix:x,iy:y,ox:x,oy:y,smooth:false});
function polyPts(cx,cy,r,ang,n,star){
  const pts=[];const m=star?n*2:n;
  for(let i=0;i<m;i++){
    const rr=star&&i%2?r*.45:r;const a=ang+i*Math.PI*2/m;
    pts.push([num(cx+rr*Math.cos(a)),num(cy+rr*Math.sin(a))]);
  }
  return pts;
}
function subD(n,closed){
  if(!n.length)return '';
  const seg=(a,b)=>` C${num(a.ox)} ${num(a.oy)} ${num(b.ix)} ${num(b.iy)} ${num(b.x)} ${num(b.y)}`;
  let d=`M${num(n[0].x)} ${num(n[0].y)}`;
  for(let i=1;i<n.length;i++)d+=seg(n[i-1],n[i]);
  if(closed&&n.length>1)d+=seg(n[n.length-1],n[0])+'Z';
  return d;
}
const pathD=s=>subD(s.nodes,s.closed)+(s.more||[]).map(m=>' '+subD(m.nodes,m.closed)).join('');
const subsD=subs=>subs.map(m=>subD(m.nodes,m.closed)).join(' ');

/* ---------- shape model ---------- */
function base(type,extra){
  const id=doc.next++;
  return Object.assign({id,type,name:type[0].toUpperCase()+type.slice(1)+' '+id,fill:cur.fill,fill2:cur.fill2,grad:cur.grad,fillOn:cur.fillOn,stroke:cur.stroke,sw:cur.sw,op:1,vis:true,lock:false},extra);
}
function mapGeom(s,M){
  const a=M[0],d=M[3],e=M[4],f=M[5];const X=v=>a*v+e,Y=v=>d*v+f;
  switch(s.type){
    case 'rect':case 'image':{const x1=X(s.x),x2=X(s.x+s.w),y1=Y(s.y),y2=Y(s.y+s.h);s.x=Math.min(x1,x2);s.y=Math.min(y1,y2);s.w=Math.abs(x2-x1);s.h=Math.abs(y2-y1);break;}
    case 'ellipse':s.cx=X(s.cx);s.cy=Y(s.cy);s.rx=Math.abs(s.rx*a);s.ry=Math.abs(s.ry*d);break;
    case 'text':s.x=X(s.x);s.y=Y(s.y);s.size=Math.max(4,s.size*Math.abs(d));break;
  }
}
function xformS(s,M){
  const isT=M[0]===1&&M[1]===0&&M[2]===0&&M[3]===1;
  const axis=M[1]===0&&M[2]===0&&M[0]>0&&M[3]>0;
  switch(s.type){
    case 'line':[s.x1,s.y1]=xfPt(M,s.x1,s.y1);[s.x2,s.y2]=xfPt(M,s.x2,s.y2);break;
    case 'poly':s.pts=s.pts.map(p=>xfPt(M,p[0],p[1]));break;
    case 'path':xfNodes(s.nodes,M);(s.more||[]).forEach(m=>xfNodes(m.nodes,M));break;
    case 'sym':s.m=mul(M,s.m||I);break;
    default:
      if(!s.m&&(isT||axis))mapGeom(s,M);else s.m=mul(M,s.m||I);
  }
  if(s.cr)s.cr=s.cr.map(p=>xfPt(M,p[0],p[1]));
  if(s.cp){xfNodes(s.cp.nodes,M);(s.cp.more||[]).forEach(m=>xfNodes(m.nodes,M));}
  if(s.er){
    const k=Math.sqrt(Math.abs(M[0]*M[3]-M[1]*M[2]));
    s.er.forEach(e=>{e.pts=e.pts.map(p=>xfPt(M,p[0],p[1]));e.w*=k;});
  }
}
const moveS=(s,dx,dy)=>xformS(s,Tr(dx,dy));
function toPath(s){
  if(s.type==='path'||s.type==='text'||s.type==='image'||s.type==='sym')return;
  let nodes=[],closed=true;const nd=(x,y,ix,iy,ox,oy)=>({x,y,ix,iy,ox,oy,smooth:false});
  if(s.type==='rect'){
    const {x,y,w,h}=s;const r=Math.min(s.r||0,w/2,h/2);
    if(r>0){
      const k=.5523*r;
      nodes=[nd(x+r,y,x+r-k,y,x+r,y),nd(x+w-r,y,x+w-r,y,x+w-r+k,y),nd(x+w,y+r,x+w,y+r-k,x+w,y+r),nd(x+w,y+h-r,x+w,y+h-r,x+w,y+h-r+k),
             nd(x+w-r,y+h,x+w-r+k,y+h,x+w-r,y+h),nd(x+r,y+h,x+r,y+h,x+r-k,y+h),nd(x,y+h-r,x,y+h-r+k,x,y+h-r),nd(x,y+r,x,y+r,x,y+r-k)];
    }else nodes=[mkNode(x,y),mkNode(x+w,y),mkNode(x+w,y+h),mkNode(x,y+h)];
    delete s.x;delete s.y;delete s.w;delete s.h;delete s.r;
  }else if(s.type==='poly'){nodes=s.pts.map(p=>mkNode(p[0],p[1]));delete s.pts;delete s.star;}
  else if(s.type==='line'){nodes=[mkNode(s.x1,s.y1),mkNode(s.x2,s.y2)];closed=false;delete s.x1;delete s.y1;delete s.x2;delete s.y2;}
  else if(s.type==='ellipse'){
    const k=.5523,{cx,cy,rx,ry}=s;
    nodes=[nd(cx,cy-ry,cx-k*rx,cy-ry,cx+k*rx,cy-ry),nd(cx+rx,cy,cx+rx,cy-k*ry,cx+rx,cy+k*ry),
           nd(cx,cy+ry,cx+k*rx,cy+ry,cx-k*rx,cy+ry),nd(cx-rx,cy,cx-rx,cy+k*ry,cx-rx,cy-k*ry)];
    nodes.forEach(n=>n.smooth=true);
    delete s.cx;delete s.cy;delete s.rx;delete s.ry;
  }
  if(s.m){xfNodes(nodes,s.m);delete s.m;}
  s.type='path';s.nodes=nodes;s.closed=closed;
}

/* ---------- rendering ---------- */
const fillOf=s=>(!s.fillOn||s.type==='line')?'none':(s.grad?`url(#g${s.id})`:(s.pat&&s.pat.t&&s.type!=='image'?`url(#p${s.id})`:s.fill));
const GENERIC=['sans-serif','serif','monospace','cursive','fantasy'];
const ffam=f=>GENERIC.includes(f)?f:`'${String(f).replace(/['"<>&]/g,'')}',sans-serif`;
let hintT=null;
function showHint(t){const h=$('hint');h.textContent=t;h.style.display='block';clearTimeout(hintT);hintT=setTimeout(()=>{h.style.display='none';},3500);}
let _tm=null;
function textW(s){ // width of the widest line, used so alignment happens INSIDE the text block (the block's left edge stays at s.x)
  try{
    if(!_tm){const sv=document.createElementNS('http://www.w3.org/2000/svg','svg');sv.setAttribute('style','position:absolute;left:-9999px;top:0;width:10px;height:10px;visibility:hidden');
      _tm=document.createElementNS('http://www.w3.org/2000/svg','text');sv.appendChild(_tm);document.body.appendChild(sv);}
    _tm.setAttribute('font-size',num(s.size));_tm.setAttribute('font-family',ffam(s.font));
    _tm.setAttribute('letter-spacing',s.ls?num(s.ls):0);_tm.setAttribute('font-weight',s.fw||'normal');_tm.setAttribute('font-style',s.fi?'italic':'normal');
    let W=0;String(s.text).split('\n').forEach(l=>{_tm.textContent=l||' ';W=Math.max(W,_tm.getComputedTextLength());});return W;
  }catch(e){return 0;}
}
function textEl(s,a){
  if(s.tp){const P=byId(s.tp);if(P&&P.nodes)return `<text font-size="${num(s.size)}" font-family="${esc(ffam(s.font))}"${(s.ls?` letter-spacing="${num(s.ls)}"`:'')+(s.fw&&s.fw!=='normal'?` font-weight="${s.fw}"`:'')+(s.fi?' font-style="italic"':'')} ${a}><textPath href="#tp${s.id}" startOffset="${num(s.tpo||0)}%">${esc(String(s.text).replace(/\n/g,' '))}</textPath></text>`;}
  const lines=String(s.text).split('\n'),lh=s.size*(s.lh||1.2);let idx=0,out='';
  const ex=(s.ls?` letter-spacing="${num(s.ls)}"`:'')+(s.ta&&s.ta!=='start'?` text-anchor="${s.ta}"`:'')+(s.fw&&s.fw!=='normal'?` font-weight="${s.fw}"`:'')+(s.fi?' font-style="italic"':'')+((s.ul||s.st)?` text-decoration="${[s.ul&&'underline',s.st&&'line-through'].filter(Boolean).join(' ')}"`:'')+(s.sc?' font-variant="small-caps"':'');
  const ax=s.ta==='middle'?textW(s)/2:s.ta==='end'?textW(s):0;
  lines.forEach((ln,i)=>{
    let inner=esc(ln);
    if(s.cs&&Object.keys(s.cs).some(k=>+k>=idx&&+k<idx+ln.length))inner=charSpans(s,ln,idx);
    out+=`<text x="${num(s.x+ax+(i===0?(s.ind||0):0))}" y="${num(s.y+i*lh-(s.bs||0))}" font-size="${num(s.size)}" font-family="${esc(ffam(s.font))}"${ex} ${a}>${inner}</text>`;
    idx+=ln.length+1;
  });
  return out;
}
function charSpans(s,ln,idx){
  let px=0,py=0,out='';
  for(let j=0;j<ln.length;j++){
    const c=s.cs[idx+j]||{};const dx=c.dx||0,dy=c.dy||0;
    const ch=ln[j]===' '?' ':esc(ln[j]);
    out+=`<tspan dx="${num(dx-px)}" dy="${num(dy-py)}"${c.rot?` rotate="${num(c.rot)}"`:''}${c.sc&&c.sc!==1?` font-size="${num(s.size*c.sc)}"`:''}>${ch}</tspan>`;
    px=dx;py=dy;
  }
  return out;
}
function geom(s,a,ex){
  switch(s.type){
    case 'rect':return `<rect x="${num(s.x)}" y="${num(s.y)}" width="${num(s.w)}" height="${num(s.h)}" rx="${num(Math.min(s.r||0,s.w/2,s.h/2))}" ${a}/>`;
    case 'ellipse':return `<ellipse cx="${num(s.cx)}" cy="${num(s.cy)}" rx="${num(s.rx)}" ry="${num(s.ry)}" ${a}/>`;
    case 'line':return `<line x1="${num(s.x1)}" y1="${num(s.y1)}" x2="${num(s.x2)}" y2="${num(s.y2)}" ${a}/>`;
    case 'poly':return `<polygon points="${s.pts.map(p=>p.join(',')).join(' ')}" ${a}/>`;
    case 'path':return `<path d="${pathD(s)}"${s.more&&s.more.length?' fill-rule="evenodd"':''} ${a}/>`;
    case 'text':return textEl(s,a);
    case 'sym':return symContent(s);
    case 'image':return `<image href="${ex?(assets[s.aid]||''):assetURL(s.aid)}" x="${num(s.x)}" y="${num(s.y)}" width="${num(s.w)}" height="${num(s.h)}" preserveAspectRatio="none"${s.op<1?` opacity="${s.op}"`:''}/>`;
  }
  return '';
}
function renderShape(s,ex){
  const sw=Math.max(s.sw,1),cap=s.dash==='dot'?'round':(s.cap||'round');
  const da=s.dash==='dash'?` stroke-dasharray="${num(sw*3)} ${num(sw*2)}"`:s.dash==='dot'?` stroke-dasharray="0.01 ${num(sw*2)}"`:'';
  const a=`fill="${fillOf(s)}" stroke="${s.sw>0?s.stroke:'none'}" stroke-width="${s.sw}" stroke-linejoin="${s.join||'round'}" stroke-linecap="${cap}"${da}`+(s.op<1?` opacity="${s.op}"`:'');
  let inner=geom(s,a,ex);
  if(s.m)inner=`<g transform="matrix(${s.m.map(num4).join(' ')})">${inner}</g>`;
  if(s.cp)inner=`<g clip-path="url(#k${s.id})">${inner}</g>`;
  const fx=(s.shOn||s.bl>0)?` filter="url(#f${s.id})"`:'';
  const bm=s.bm&&s.bm!=='normal'?`mix-blend-mode:${s.bm}`:'';
  const mk=(s.er&&s.er.length?` mask="url(#m${s.id})"`:'')+(s.cr&&!(crop&&crop.id===s.id)?` clip-path="url(#c${s.id})"`:'')+fx;
  if(ex)return (mk||bm)?`<g${mk}${bm?` style="${bm}"`:''}>${inner}</g>`:inner;
  let hit='';
  if(s.type!=='text'&&s.type!=='image'&&s.type!=='sym'&&(!s.fillOn||s.type==='line')){
    hit=geom(s,`fill="none" stroke="transparent" stroke-width="${Math.max(s.sw,26/view.z)}"`);
    if(s.m)hit=`<g transform="matrix(${s.m.map(num4).join(' ')})">${hit}</g>`;
  }
  const st=[s.lock?'pointer-events:none':'',bm].filter(Boolean).join(';');
  return `<g id="s${s.id}" data-id="${s.id}"${mk}${st?` style="${st}"`:''}>${inner}${hit}</g>`;
}
const isShown=s=>s.vis&&!(sb&&sb.ids.has(s.id));
function gradDefs(list){
  return (list||doc.shapes.filter(s=>s.vis)).filter(s=>s.grad&&s.fillOn&&s.type!=='line'&&s.type!=='image').map(s=>{
    const g=s.gs;
    if(!g)return `<linearGradient id="g${s.id}" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="${s.fill}"/><stop offset="1" stop-color="${s.fill2}"/></linearGradient>`;
    const st=g.stops.slice().sort((p,q)=>p.o-q.o).map(t=>`<stop offset="${num(t.o)}" stop-color="${t.c}"${t.a!=null&&t.a<1?` stop-opacity="${num(t.a)}"`:''}/>`).join('');
    if(g.t==='radial')return `<radialGradient id="g${s.id}" cx=".5" cy=".5" r=".5">${st}</radialGradient>`;
    const r=(g.a||0)*Math.PI/180,dx=Math.cos(r)/2,dy=Math.sin(r)/2;
    return `<linearGradient id="g${s.id}" x1="${num(.5-dx)}" y1="${num(.5-dy)}" x2="${num(.5+dx)}" y2="${num(.5+dy)}">${st}</linearGradient>`;
  }).join('');
}
function patDefs(list){
  return (list||doc.shapes.filter(s=>s.vis)).filter(s=>s.pat&&s.pat.t&&s.fillOn&&!s.grad&&s.type!=='image'&&s.type!=='line').map(s=>{
    const P=s.pat,z=Math.max(4,P.sz||20),c=P.c||'#ffffff',h=z/2;let g='';
    if(P.t==='stripes')g=`<rect width="${num(h)}" height="${num(z)}" fill="${c}"/>`;
    else if(P.t==='dots')g=`<circle cx="${num(h)}" cy="${num(h)}" r="${num(z/4)}" fill="${c}"/>`;
    else if(P.t==='grid')g=`<rect width="${num(z*.12)}" height="${num(z)}" fill="${c}"/><rect width="${num(z)}" height="${num(z*.12)}" fill="${c}"/>`;
    else if(P.t==='checker')g=`<rect width="${num(h)}" height="${num(h)}" fill="${c}"/><rect x="${num(h)}" y="${num(h)}" width="${num(h)}" height="${num(h)}" fill="${c}"/>`;
    return `<pattern id="p${s.id}" patternUnits="userSpaceOnUse" width="${num(z)}" height="${num(z)}" patternTransform="rotate(${num(P.a||0)})"><rect width="${num(z)}" height="${num(z)}" fill="${s.fill}"/>${g}</pattern>`;
  }).join('');
}
function clipDefs(list){
  return (list||doc.shapes.filter(s=>s.vis)).filter(s=>s.cp).map(s=>`<clipPath id="k${s.id}"><path d="${pathD(s.cp)}"${s.cp.more&&s.cp.more.length?' clip-rule="evenodd"':''}/></clipPath>`).join('');
}
function tpDefs(list){
  return (list||doc.shapes.filter(s=>s.vis)).filter(s=>s.type==='text'&&s.tp).map(s=>{const P=byId(s.tp);return P&&P.nodes?`<path id="tp${s.id}" d="${pathD(P)}"/>`:'';}).join('');
}
const symShapes=list=>{const seen=new Set(),out=[];list.forEach(s=>{if(s.type==='sym'&&!seen.has(s.sid)){seen.add(s.sid);const d=doc.syms&&doc.syms[s.sid];if(d)out.push(...d.shapes);}});return out;};
function symContent(s){const d=doc.syms&&doc.syms[s.sid];return d?d.shapes.filter(x=>x.vis!==false).map(x=>renderShape(x,true)).join(''):'';}
function allDefs(list){const l=list.concat(symShapes(list));return gradDefs(l)+maskDefs(l)+cropDefs(l)+fxDefs(l)+patDefs(l)+clipDefs(l)+tpDefs(l);}
function fxDefs(list){
  return (list||doc.shapes.filter(s=>s.vis)).filter(s=>s.shOn||s.bl>0).map(s=>{
    let f='',src='SourceGraphic';
    if(s.bl>0){f+=`<feGaussianBlur in="SourceGraphic" stdDeviation="${num(s.bl)}" result="b"/>`;src='b';}
    if(s.shOn)f+=`<feDropShadow in="${src}" dx="${num(s.shx??8)}" dy="${num(s.shy??8)}" stdDeviation="${num((s.shb??12)/2)}" flood-color="${s.shc||'#000000'}" flood-opacity="${s.sho??.5}"/>`;
    return `<filter id="f${s.id}" x="-100%" y="-100%" width="300%" height="300%" color-interpolation-filters="sRGB">${f}</filter>`;
  }).join('');
}
function maskDefs(list){
  return (list||doc.shapes.filter(s=>s.vis)).filter(s=>s.er&&s.er.length).map(s=>
   `<mask id="m${s.id}" maskUnits="userSpaceOnUse" x="-50000" y="-50000" width="100000" height="100000"><rect x="-50000" y="-50000" width="100000" height="100000" fill="#fff"/>${
    s.er.map(e=>{const pts=e.pts.length===1?[e.pts[0],[e.pts[0][0]+.01,e.pts[0][1]]]:e.pts;
      return `<polyline points="${pts.map(p=>num(p[0])+','+num(p[1])).join(' ')}" fill="none" stroke="#000" stroke-width="${num(e.w)}" stroke-linecap="round" stroke-linejoin="round"/>`;}).join('')}</mask>`).join('');
}
function cropDefs(list,ex){
  return (list||doc.shapes.filter(s=>s.vis)).filter(s=>s.cr).map(s=>`<clipPath id="c${s.id}"><polygon points="${s.cr.map(p=>num(p[0])+','+num(p[1])).join(' ')}"/></clipPath>`).join('');
}
function cropOverlay(){
  if(!crop)return '';
  const z=view.z,r=crop.r;
  let h=`<path d="M-50000 -50000H50000V50000H-50000Z M${r.x} ${r.y}h${r.w}v${r.h}h${-r.w}Z" fill="#000" fill-opacity=".45" fill-rule="evenodd" pointer-events="none"/>`;
  h+=`<rect data-c="mv" x="${r.x}" y="${r.y}" width="${r.w}" height="${r.h}" fill="transparent" stroke="#f1c40f" stroke-width="${2/z}" stroke-dasharray="${6/z} ${4/z}"/>`;
  HANDLES.forEach(([k,fx,fy])=>{h+=`<circle data-c="${k}" cx="${r.x+r.w*fx}" cy="${r.y+r.h*fy}" r="${11/z}" fill="#f1c40f" stroke="#222" stroke-width="${2/z}"/>`;});
  return h;
}
function render(){
  const board=$('board'),sh=$('shadow'),gr=$('gridr');
  [board,gr].forEach(r=>{r.setAttribute('x',doc.ax);r.setAttribute('y',doc.ay);r.setAttribute('width',doc.w);r.setAttribute('height',doc.h);});
  sh.setAttribute('x',doc.ax+6);sh.setAttribute('y',doc.ay+6);sh.setAttribute('width',doc.w);sh.setAttribute('height',doc.h);
  board.setAttribute('fill',doc.bgOn?doc.bg:'#ffffff');
  board.setAttribute('fill-opacity',doc.bgOn?1:0);
  board.style.pointerEvents='none';
  const cr=$('abclipr');cr.setAttribute('x',doc.ax);cr.setAttribute('y',doc.ay);cr.setAttribute('width',doc.w);cr.setAttribute('height',doc.h);
  gr.style.display=snapOn?'':'none';
  const list=doc.shapes.filter(isShown);
  const dd=allDefs(list);if(dd!==window.__lastDefs){gdefs.innerHTML=dd;window.__lastDefs=dd;}
  if(window.__patchShapes)window.__patchShapes(list);else shapesG.innerHTML=list.map(s=>renderShape(s)).join('');
  renderOverlay();
}
function fullRender(){render();renderProps();renderTools();updateBars();if(typeof layersOpen!=='undefined'&&layersOpen)renderLayers();}

/* ---------- bounding boxes ---------- */
function bboxOf(s){
  const el=$('s'+s.id);if(!el)return null;
  try{
    const b=el.getBBox();if(!isFinite(b.x)||!isFinite(b.width))return null;
    let r={x:b.x,y:b.y,w:b.width,h:b.height};
    const lim=[];
    if(s.cp){const q=s.cp.nodes.concat(...(s.cp.more||[]).map(m=>m.nodes));if(q.length)lim.push([Math.min(...q.map(n=>n.x)),Math.min(...q.map(n=>n.y)),Math.max(...q.map(n=>n.x)),Math.max(...q.map(n=>n.y))]);}
    if(s.cr&&!(crop&&crop.id===s.id))lim.push([Math.min(...s.cr.map(p=>p[0])),Math.min(...s.cr.map(p=>p[1])),Math.max(...s.cr.map(p=>p[0])),Math.max(...s.cr.map(p=>p[1]))]);
    lim.forEach(L=>{const x1=Math.max(r.x,L[0]),y1=Math.max(r.y,L[1]),x2=Math.min(r.x+r.w,L[2]),y2=Math.min(r.y+r.h,L[3]);if(x2>x1&&y2>y1)r={x:x1,y:y1,w:x2-x1,h:y2-y1};});
    return r;
  }catch(e){return null;}
}
function unionBox(list){
  let U=null;
  list.forEach(s=>{const b=bboxOf(s);if(!b)return;
    if(!U)U={...b};else{const x2=Math.max(U.x+U.w,b.x+b.w),y2=Math.max(U.y+U.h,b.y+b.h);U.x=Math.min(U.x,b.x);U.y=Math.min(U.y,b.y);U.w=x2-U.x;U.h=y2-U.y;}});
  return U;
}

/* ---------- overlay ---------- */
const HANDLES=[['nw',0,0],['n',.5,0],['ne',1,0],['e',1,.5],['se',1,1],['s',.5,1],['sw',0,1],['w',0,.5]];
const ANCHOR_TOOLS=['node','addanchor','delanchor','convert'];
const NOBOX_TOOLS=['lasso','wand','eyedrop','zoom','scissors','hand','pen','brush','pencil','blob','touch','builder','node','addanchor','delanchor','convert'];
const HANDLE_TOOLS=['select','marquee'];
function penOverlay(){
  const z=view.z;let h='';const n=pen.nodes;
  if(!n.length)return h;
  h+=`<path d="${subD(n,!!pen.closed)}" fill="${pen.closed?'#7c6cff':'none'}" fill-opacity=".18" stroke="#7c6cff" stroke-width="${2/z}"/>`;
  const l=n[pen.sel!=null&&n[pen.sel]?pen.sel:n.length-1];
  [[l.ix,l.iy],[l.ox,l.oy]].forEach(p=>{if(Math.abs(p[0]-l.x)+Math.abs(p[1]-l.y)>.5)h+=`<line x1="${l.x}" y1="${l.y}" x2="${p[0]}" y2="${p[1]}" stroke="#7c6cff" stroke-width="${1.5/z}"/><circle cx="${p[0]}" cy="${p[1]}" r="${7/z}" fill="#fff" stroke="#7c6cff" stroke-width="${1.5/z}"/>`;});
  if(l.vp)for(const k in l.vp){const q=l.vp[k];h+=`<line x1="${l.x}" y1="${l.y}" x2="${q[0]}" y2="${q[1]}" stroke="#7c6cff" stroke-width="${1.5/z}"/><circle cx="${q[0]}" cy="${q[1]}" r="${7/z}" fill="#fff" stroke="#7c6cff" stroke-width="${1.5/z}"/>`;}
  n.forEach((p,i)=>{h+=`<circle cx="${p.x}" cy="${p.y}" r="${5.5/z}" fill="${i===0?'#2ecc71':(i===n.length-1&&!pen.closed?'#7c6cff':'#fff')}" stroke="#7c6cff" stroke-width="${1.5/z}"/>`;});
  return h;
}
function nodeOverlay(s){
  const z=view.z;let h=`<path d="${pathD(s)}" fill="none" stroke="#7c6cff" stroke-width="${1.5/z}" pointer-events="none"/>`;
  s.nodes.forEach((p,i)=>{
    [['i',p.ix,p.iy],['o',p.ox,p.oy]].forEach(q=>{
      if(Math.abs(q[1]-p.x)+Math.abs(q[2]-p.y)>.5)h+=`<line x1="${p.x}" y1="${p.y}" x2="${q[1]}" y2="${q[2]}" stroke="#7c6cff" stroke-width="${1.2/z}" pointer-events="none"/><circle data-n="${i}" data-k="${q[0]}" cx="${q[1]}" cy="${q[2]}" r="${9/z}" fill="#fff" stroke="#7c6cff" stroke-width="${1.5/z}"/>`;
    });
  });
  s.nodes.forEach((p,i)=>{h+=`<circle data-n="${i}" data-k="a" cx="${p.x}" cy="${p.y}" r="${8/z}" fill="${i===nodeSel?'#7c6cff':'#fff'}" stroke="#7c6cff" stroke-width="${1.5/z}"/>`;});
  return h;
}
function boxOverlay(sels,handles){
  const z=view.z;let h='';
  const U=unionBox(sels);if(!U)return h;
  curBox=U;
  h+=`<rect x="${U.x}" y="${U.y}" width="${U.w}" height="${U.h}" fill="none" stroke="#7c6cff" stroke-width="${1.5/z}" stroke-dasharray="${5/z} ${4/z}" pointer-events="none"/>`;
  if(handles){
    const m=Math.min(U.w,U.h)*z,k=Math.max(.35,Math.min(1,m/50)),small=m<40;
    const rr=10*k/z,ro=11*k/z,off=34*k/z;
    h+=`<line x1="${U.x+U.w/2}" y1="${U.y}" x2="${U.x+U.w/2}" y2="${U.y-off+ro}" stroke="#7c6cff" stroke-width="${1.5/z}" pointer-events="none"/>`;
    h+=`<circle data-h="rot" cx="${U.x+U.w/2}" cy="${U.y-off}" r="${ro}" fill="#7c6cff" stroke="#fff" stroke-width="${2*k/z}"/>`;
    HANDLES.forEach(([k2,fx,fy])=>{if(small&&fx!==0&&fx!==1)return;if(small&&fy!==0&&fy!==1)return;h+=`<circle data-h="${k2}" cx="${U.x+U.w*fx}" cy="${U.y+U.h*fy}" r="${rr}" fill="#fff" fill-opacity=".85" stroke="#7c6cff" stroke-width="${2*k/z}"/>`;});
  }
  return h;
}
function abOverlay(){
  const z=view.z,{ax,ay,w,h}=doc;
  let s=`<rect x="${ax}" y="${ay}" width="${w}" height="${h}" fill="none" stroke="#f1c40f" stroke-width="${2/z}" stroke-dasharray="${6/z} ${4/z}" pointer-events="none"/>`;
  HANDLES.forEach(([k,fx,fy])=>{s+=`<circle data-ab="${k}" cx="${ax+w*fx}" cy="${ay+h*fy}" r="${11/z}" fill="#f1c40f" stroke="#222" stroke-width="${2/z}"/>`;});
  return s;
}
function ttOverlay(s){
  const z=view.z;let h='';
  ttChars(s).forEach(c=>{h+=`<rect x="${c.x}" y="${c.y}" width="${c.w}" height="${c.h}" fill="${c.idx===ttIdx?'#7c6cff55':'none'}" stroke="#7c6cff" stroke-opacity="${c.idx===ttIdx?1:.5}" stroke-width="${(c.idx===ttIdx?2:1)/z}" pointer-events="none"/>`;});
  return h;
}
function sbOverlay(){
  const z=view.z;let h='';
  sb.faces.forEach((f,i)=>{
    const t=sb.touched.has(i);
    h+=`<path d="${subsD(f.subs)}" fill="${f.fill}" fill-rule="evenodd" stroke="${t?(sb.mode==='erase'?'#e74c3c':'#7c6cff'):'#ffffff'}" stroke-width="${(t?3:1)/z}" opacity="${t?.55:1}" pointer-events="none"/>`;
  });
  return h;
}
function renderOverlay(){
  const z=view.z;let h='';
  const sels=getSels().filter(isShown);
  if(sb)h+=sbOverlay();
  else if(tool==='crop')h+=cropOverlay();
  else if(pen)h+=penOverlay();
  else if(ANCHOR_TOOLS.includes(tool)){const s=getSel();if(s&&s.type==='path')h+=nodeOverlay(s);}
  else if(tool==='touch'){const s=getSel();if(s&&s.type==='text')h+=ttOverlay(s);}
  else if(sels.length&&!NOBOX_TOOLS.includes(tool))h+=boxOverlay(sels,HANDLE_TOOLS.includes(tool));
  if(action&&action.type==='lasso'){h+=`<polygon points="${action.pts.map(p=>p[0]+','+p[1]).join(' ')}" fill="#7c6cff22" stroke="#7c6cff" stroke-width="${1.5/z}" stroke-dasharray="${6/z} ${4/z}"/>`;}
  if(action&&action.type==='marquee'){const m=action.rect;h+=`<rect x="${m.x}" y="${m.y}" width="${m.w}" height="${m.h}" fill="#7c6cff22" stroke="#7c6cff" stroke-width="${1.5/z}" stroke-dasharray="${5/z} ${4/z}" pointer-events="none"/>`;}
  if(action&&action.type==='brush'){
    const a=action,pts=a.pts.map(p=>p[0]+','+p[1]).join(' ');
    const w=a.kind==='eraser'?cur.esize:a.kind==='pencil'?cur.sw:cur.bsize;
    const col=a.kind==='eraser'?'#e74c3c':a.kind==='pencil'?cur.stroke:(a.kind==='blob'?cur.fill:cur.stroke);
    h+=`<polyline points="${a.pts.length===1?pts+' '+pts:pts}" fill="none" stroke="${col}" stroke-opacity="${a.kind==='eraser'?.45:.9}" stroke-width="${w}" stroke-linecap="round" stroke-linejoin="round" pointer-events="none"/>`;
  }
  guides.forEach(g=>{h+=g.x!=null?`<line x1="${g.x}" y1="${doc.ay-40}" x2="${g.x}" y2="${doc.ay+doc.h+40}" stroke="#ff2d95" stroke-width="${1.2/z}" pointer-events="none"/>`:`<line x1="${doc.ax-40}" y1="${g.y}" x2="${doc.ax+doc.w+40}" y2="${g.y}" stroke="#ff2d95" stroke-width="${1.2/z}" pointer-events="none"/>`;});
  over.innerHTML=h;
}

/* ---------- history ---------- */
const snapshot=()=>JSON.stringify({doc,sel:selIds});
function loadSnap(t){const o=JSON.parse(t);doc=o.doc;selIds=(o.sel||[]).filter(id=>byId(id));}
function persist(){try{localStorage.setItem('illustra-doc2',JSON.stringify({doc,assets,assetN,fonts}));}catch(e){}}
function commit(){
  hist=hist.slice(0,hi+1);hist.push(snapshot());if(hist.length>80)hist.shift();hi=hist.length-1;
  persist();updateHeader();
}
function undo(){if(pen){penUndo();return;}if(sb){cancelBuilder();return;}if(hi>0){hi--;loadSnap(hist[hi]);fullRender();updateHeader();persist();}}
function redo(){if(hi<hist.length-1){hi++;loadSnap(hist[hi]);fullRender();updateHeader();persist();}}

;
/* ==== ui.js ==== */
'use strict';
/* ===== Illustra UI: toolbars, panels, layers, export ===== */
const TOOLINFO={
 select:['Select','আকার ধরে টানুন/সরান • উপরের বিন্দু দিয়ে রোটেট • খালি জায়গায় টেনে প্যান • দুই আঙুলে জুম'],
 marquee:['Marquee','টেনে বক্স করে একাধিক shape সিলেক্ট করুন'],
 node:['Direct','অ্যাঙ্কর ও হ্যান্ডেল টেনে কার্ভ বদলান'],
 pen:['Pen','ট্যাপ = কোণা • টেনে ধরুন = কার্ভ • লাইনের উপর টেনে = কার্ভ বাঁকান • প্রথম পয়েন্টে ট্যাপ = বন্ধ'],
 addanchor:['Add Anchor','পাথ বা তার লাইনে ট্যাপ করে নতুন অ্যাঙ্কর যোগ করুন'],
 delanchor:['Del Anchor','অ্যাঙ্কর স্কোয়ারে ট্যাপ করে মুছুন'],
 convert:['Convert','অ্যাঙ্কর ট্যাপ করে কার্ভ ↔ কোণা বদলান'],
 rect:['Rect','টেনে আয়তক্ষেত্র আঁকুন (ট্যাপ = ডিফল্ট সাইজ)'],
 ellipse:['Ellipse','টেনে বৃত্ত/ডিম্বাকৃতি আঁকুন'],
 poly:['Polygon','কেন্দ্র থেকে টেনে পলিগন আঁকুন'],
 star:['Star','কেন্দ্র থেকে টেনে স্টার আঁকুন'],
 line:['Line','টেনে লাইন আঁকুন'],
 grid:['Grid','টেনে আয়তাকার গ্রিড আঁকুন (সারি/কলাম নিচে)'],
 text:['Text','ট্যাপ করে লিখুন; আগের টেক্সটে ট্যাপ করলে এডিট'],
 touch:['Touch Type','টেক্সট সিলেক্ট করে একেকটা অক্ষর ট্যাপ করুন, টেনে সরান; নিচে ঘোরান/ছোট-বড় করুন'],
 brush:['Brush','আঁকুন — স্টাইলাস চাপ বা গতি অনুযায়ী মোটা-সরু রেখা'],
 pencil:['Pencil','আঁকুন — মসৃণ এডিটযোগ্য পাথ'],
 blob:['Blob','আঁকুন — ভরাট আকৃতি তৈরি হয়, একই রঙের blob গুলো মিশে যায়'],
 eraser:['Eraser','আগে shape সিলেক্ট করুন, তারপর ঘষুন — শুধু সিলেক্ট করা shape-এর অংশ মুছবে'],
 crop:['Crop','সিলেক্ট করা shape-এর হলুদ বক্স টেনে সাইজ ঠিক করুন, তারপর ✓ Crop চাপুন'],
 rotate:['Rotate','সিলেক্ট করে টেনে ঘোরান'],
 position:['Position','X/Y/W/H, রোটেট, ফ্লিপ, অ্যালাইন ও ডিস্ট্রিবিউট'],
 pathfinder:['Pathfinder','২+ shape সিলেক্ট করে অপারেশন চাপুন'],
 builder:['Shape Builder','২+ shape সিলেক্ট থাকলে — অংশগুলোর উপর টেনে মার্জ করুন'],
 import:['Open','ছবি, SVG বা Illustra প্রজেক্ট খুলুন'],
 trace:['Trace','ছবি সিলেক্ট করে ভেক্টরে রূপান্তর করুন'],
 bgremove:['BG Remove','ছবির ব্যাকগ্রাউন্ড মুছুন'],
};
const ICONS={
 select:'<path d="M5 3l14 8-6 2-2 6z"/>',
 marquee:'<rect x="4" y="4" width="16" height="16" stroke-dasharray="3 3"/>',
 node:'<path d="M5 3l12 7-5 2-2 5z" fill="currentColor" fill-opacity=".2"/><rect x="15" y="15" width="6" height="6"/>',
 pen:'<path d="M12 19l7-7 3 3-7 7zM18 13L16.5 5.5 2 2l3.5 14.5L13 18zM2 2l7.6 7.6"/><circle cx="11" cy="11" r="1.5"/>',
 addanchor:'<path d="M3 17c4-12 8-12 12 0"/><rect x="9" y="6" width="5" height="5"/><path d="M19 15v6M16 18h6"/>',
 delanchor:'<path d="M3 17c4-12 8-12 12 0"/><rect x="9" y="6" width="5" height="5"/><path d="M16 18h6"/>',
 convert:'<path d="M4 19L12 5l8 14"/><path d="M9 14h6"/>',
 rect:'<rect x="4" y="5" width="16" height="14" rx="1"/>',
 ellipse:'<ellipse cx="12" cy="12" rx="9" ry="7"/>',
 poly:'<path d="M12 3l8 6-3 10H7L4 9z"/>',
 star:'<path d="M12 3l2.7 5.6 6.1.9-4.4 4.3 1 6.1L12 17l-5.4 2.9 1-6.1L3.2 9.5l6.1-.9z"/>',
 line:'<path d="M5 19L19 5"/>',
 grid:'<path d="M4 4h16v16H4zM4 12h16M12 4v16"/>',
 text:'<path d="M5 6V4h14v2M12 4v16M9 20h6"/>',
 touch:'<path d="M5 6V4h12v2M11 4v12M8 16h6"/><path d="M17 14l4 4M21 14v4h-4"/>',
 brush:'<path d="M4 20c3 0 4-2 4-4l9-9 3 3-9 9c-2 0-4 1-7 1z"/>',
 pencil:'<path d="M4 20l1-5L16 4l4 4L9 19z"/>',
 blob:'<path d="M7 14c-3-2-2-7 2-7 2-3 7-2 8 1 4 0 4 6 1 8-3 3-8 3-11-2z" fill="currentColor" fill-opacity=".25"/>',
 eraser:'<path d="M8 20h11M5 15l9-9 5 5-7 7H8z"/>',
 rotate:'<path d="M20 12a8 8 0 11-3-6.2M20 4v5h-5"/>',
 position:'<path d="M12 3v18M3 12h18M12 3l-2 2M12 3l2 2M12 21l-2-2M12 21l2-2M3 12l2-2M3 12l2 2M21 12l-2-2M21 12l-2 2"/>',
 pathfinder:'<rect x="3" y="3" width="12" height="12"/><rect x="9" y="9" width="12" height="12"/>',
 builder:'<circle cx="9" cy="12" r="6"/><circle cx="15" cy="12" r="6"/>',
 import:'<path d="M12 3v12M7 10l5 5 5-5M4 20h16"/>',
 trace:'<path d="M4 20l4-12 4 6 3-4 5 10z"/>',
 crop:'<path d="M6 2v14a2 2 0 002 2h14M2 6h14a2 2 0 012 2v14"/>',
 bgremove:'<circle cx="12" cy="8" r="3"/><path d="M5 20a7 7 0 0114 0M3 3l18 18"/>',
};
const GROUPS=[
 ['sel','Select',['select','marquee','node']],
 ['pen','Pen',['pen','addanchor','delanchor','convert']],
 ['shape','Shapes',['rect','ellipse','poly','star','line','grid']],
 ['type','Type',['text','touch']],
 ['brush','Brush',['brush','pencil','blob','eraser']],
 ['xform','Transform',['rotate','position','crop']],
 ['path','Pathfinder',['pathfinder','builder']],
 ['files','Open',['import','trace','bgremove']]
];
const groupCur={sel:'select',pen:'pen',shape:'rect',type:'text',brush:'brush',xform:'rotate',path:'pathfinder',files:'import'};
let flyoutFor=null,layersOpen=false;

function renderTools(){
  const nav=$('tools'),sl=nav.scrollLeft;
  nav.innerHTML=GROUPS.map(([id,,list])=>{
    const t=groupCur[id],active=list.includes(tool);
    return `<button class="tb${active?' on':''}${list.length>1?' grp':''}" data-g="${id}"><svg viewBox="0 0 24 24">${ICONS[t]}</svg>${TOOLINFO[t][0]}</button>`;
  }).join('');
  nav.scrollLeft=sl;
}
function closeFlyout(){flyoutFor=null;$('flyout').classList.remove('show');}
function openFlyout(gid,btn){
  const g=GROUPS.find(x=>x[0]===gid);flyoutFor=gid;
  const f=$('flyout');
  f.innerHTML=g[2].map(t=>`<button class="tb${tool===t?' on':''}" data-t="${t}"><svg viewBox="0 0 24 24">${ICONS[t]}</svg>${TOOLINFO[t][0]}</button>`).join('');
  f.classList.add('show');
  const r=btn.getBoundingClientRect(),nr=$('tools').getBoundingClientRect(),fw=f.offsetWidth;
  f.style.left=Math.max(6,Math.min(r.left,window.innerWidth-fw-6))+'px';
  f.style.bottom=(window.innerHeight-nr.top+6)+'px';
}
$('tools').addEventListener('click',e=>{
  const b=e.target.closest('[data-g]');if(!b)return;
  const g=GROUPS.find(x=>x[0]===b.dataset.g);
  const active=g[2].includes(tool);
  if(g[2].length===1){closeFlyout();setTool(g[2][0]);return;}
  if(flyoutFor===g[0]){closeFlyout();return;}
  if(!active)setTool(groupCur[g[0]]);
  openFlyout(g[0],$('tools').querySelector(`[data-g="${g[0]}"]`));
});
$('flyout').addEventListener('click',e=>{const b=e.target.closest('[data-t]');if(b){setTool(b.dataset.t);}});

function setTool(t){
  if(pen&&t!=='pen')finishPen();
  if(sb&&t!=='builder')cancelBuilder();
  closeFlyout();
  if(t!=='crop')crop=null;
  tool=t;nodeSel=null;ttIdx=null;opt.bgPick=false;if(t!=='select')abSel=false;
  GROUPS.forEach(g=>{if(g[2].includes(t))groupCur[g[0]]=t;});
  if(ANCHOR_TOOLS.includes(t)){
    const s=getSels()[0];
    if(s){selIds=[s.id];toPath(s);}
  }
  if(t==='crop')startCrop();
  renderTools();render();renderProps();updateBars();
  showHint(TOOLINFO[t][1]);
  if(t==='builder')startBuilder();
}
function updateHeader(){
  $('b-undo').disabled=hi<=0;$('b-redo').disabled=hi>=hist.length-1;
  $('b-snap').classList.toggle('on',snapOn);
  const lk=$('b-lock');lk.textContent=doc.abLock?'🔒':'🔓';lk.classList.toggle('on',!doc.abLock);
}
function updateBars(){
  $('penbar').classList.toggle('show',!!pen);
  $('pen-mode').textContent=opt.penBoth?'নতুন: Smooth':'নতুন: In only';
  {const sn=pen&&pen.nodes[pen.sel!=null?pen.sel:pen.nodes.length-1];$('pen-corner').textContent=sn&&!sn.smooth?'◯ Smooth':'◇ Corner';$('pen-corner').disabled=!sn;}
  $('pen-close').disabled=!pen||pen.nodes.length<3;
  $('pen-close').textContent=pen&&pen.closed?'◌ খুলুন (Open)':'◯ Close shape';
  $('pen-done').textContent='✓ Shape তৈরি করুন';
  const s=getSel();
  $('nodebar').classList.toggle('show',!pen&&ANCHOR_TOOLS.includes(tool)&&!!s&&s.type==='path');$('n-smooth').disabled=$('n-sharp').disabled=$('n-del').disabled=nodeSel===null;
  $('selbar').classList.toggle('show',!pen&&!sb&&(tool==='select'||tool==='marquee'));
  $('sb-multi').textContent=(multi?'☑':'☐')+' Multi';$('sb-multi').classList.toggle('on',multi);
  $('sbbar').classList.toggle('show',!!sb);
  $('cropbar').classList.toggle('show',tool==='crop'&&!!crop);
  if(sb){$('sbd-merge').classList.toggle('on',opt.sbMode==='merge');$('sbd-erase').classList.toggle('on',opt.sbMode==='erase');}
  updateHeader();
}

/* ---------- header / bars buttons ---------- */
$('b-undo').onclick=undo;$('b-redo').onclick=redo;
$('b-snap').onclick=()=>{snapOn=!snapOn;render();updateHeader();};
$('b-lock').onclick=()=>{doc.abLock=!doc.abLock;commit();render();updateHeader();if(doc.abLock){if(layersOpen)renderLayers();toast('আর্টবোর্ড সাইজ লক করা হলো');}else{layersOpen=true;renderLayers();modal.classList.add('show');toast('আনলক — W/H দিয়ে আর্টবোর্ডের সাইজ দিন',2800);}};
$('pen-done').onclick=()=>finishPen();
function startCrop(){
  const s=getSel();
  if(!s){crop=null;toast('আগে একটি shape সিলেক্ট করুন',2200);return;}
  let r;
  if(s.cr){const xs=s.cr.map(p=>p[0]),ys=s.cr.map(p=>p[1]);r={x:Math.min(...xs),y:Math.min(...ys),w:Math.max(...xs)-Math.min(...xs),h:Math.max(...ys)-Math.min(...ys)};}
  else{const b=bboxOf(s);r={x:b.x,y:b.y,w:b.w,h:b.h};}
  crop={id:s.id,r};
}
$('crop-apply').onclick=()=>{
  if(!crop)return;const s=byId(crop.id),r=crop.r;if(!s)return;
  s.cr=[[r.x,r.y],[r.x+r.w,r.y],[r.x+r.w,r.y+r.h],[r.x,r.y+r.h]];
  crop=null;commit();setTool('select');toast('Crop হয়েছে',1500);
};
$('crop-reset').onclick=()=>{
  if(!crop)return;const s=byId(crop.id);if(!s)return;
  delete s.cr;commit();startCrop();render();renderOverlay();updateBars();toast('Crop সরানো হয়েছে',1500);
};
$('crop-cancel').onclick=()=>{crop=null;setTool('select');};
$('pen-undo').onclick=()=>penUndo();
$('pen-mode').onclick=()=>{opt.penBoth=!opt.penBoth;updateBars();toast(opt.penBoth?'Smooth: টানলে দুই দিকে সমান হ্যান্ডেল (Illustrator-এর মতো মসৃণ কার্ভ)':'In only: টানলে শুধু এই পয়েন্টে আসা লাইনটি বাঁকবে',2800);};
$('pen-corner').onclick=()=>{
  if(!pen||!pen.nodes.length)return;
  const i=pen.sel!=null&&pen.nodes[pen.sel]?pen.sel:pen.nodes.length-1,nd=pen.nodes[i];
  if(nd.smooth){nd.smooth=false;toast('কর্নার: এখন দুই হ্যান্ডেল আলাদা টানা যাবে',1800);}
  else{
    nd.smooth=true;
    if(Math.abs(nd.ox-nd.x)+Math.abs(nd.oy-nd.y)>.5){nd.ix=nd.x*2-nd.ox;nd.iy=nd.y*2-nd.oy;}
    else if(Math.abs(nd.ix-nd.x)+Math.abs(nd.iy-nd.y)>.5){nd.ox=nd.x*2-nd.ix;nd.oy=nd.y*2-nd.iy;}
    toast('স্মুথ: দুই হ্যান্ডেল এক লাইনে',1800);
  }
  renderOverlay();updateBars();
};
$('pen-close').onclick=()=>{if(pen&&pen.nodes.length>=3){pen.closed=!pen.closed;updateBars();renderOverlay();}};
$('pen-cancel').onclick=()=>cancelPen();
$('n-del').onclick=()=>{const s=getSel();if(s&&nodeSel!==null)deleteNode(s,nodeSel);};
$('n-sharp').onclick=()=>{const s=getSel();if(s&&nodeSel!==null){sharpNode(s,nodeSel);commit();render();}};
$('n-smooth').onclick=()=>{const s=getSel();if(s&&nodeSel!==null){smoothNode(s,nodeSel);commit();render();}};
$('sb-multi').onclick=()=>{multi=!multi;updateBars();};
$('sb-all').onclick=()=>setSel(doc.shapes.filter(s=>s.vis&&!s.lock).map(s=>s.id));
$('sb-group').onclick=groupSel;
$('sb-ungroup').onclick=ungroupSel;
$('sbd-merge').onclick=()=>{opt.sbMode='merge';updateBars();};
$('sbd-erase').onclick=()=>{opt.sbMode='erase';updateBars();};
$('sbd-apply').onclick=()=>applyBuilder();
$('sbd-cancel').onclick=()=>cancelBuilder();

/* ---------- selection operations ---------- */
function groupSel(){
  const sels=getSels();if(sels.length<2){toast('গ্রুপ করতে ২+ shape সিলেক্ট করুন');return;}
  const gid=doc.gnext++,set=new Set(sels),ordered=doc.shapes.filter(s=>set.has(s)),top=ordered[ordered.length-1];
  ordered.forEach(s=>s.gid=gid);
  const out=[];doc.shapes.forEach(s=>{if(!set.has(s))out.push(s);else if(s===top)out.push(...ordered);});
  doc.shapes=out;commit();fullRender();
}
function ungroupSel(){
  const sels=getSels();if(!sels.some(s=>s.gid)){toast('কোনো গ্রুপ সিলেক্ট নেই');return;}
  sels.forEach(s=>{delete s.gid;});commit();fullRender();
}
function arrange(a){
  const sels=getSels();if(!sels.length)return;
  const set=new Set(sels),L=doc.shapes;
  if(a==='front'){doc.shapes=L.filter(s=>!set.has(s)).concat(L.filter(s=>set.has(s)));}
  else if(a==='back'){doc.shapes=L.filter(s=>set.has(s)).concat(L.filter(s=>!set.has(s)));}
  else if(a==='fwd'){for(let i=L.length-2;i>=0;i--)if(set.has(L[i])&&!set.has(L[i+1])){const t=L[i];L[i]=L[i+1];L[i+1]=t;}}
  else if(a==='bwd'){for(let i=1;i<L.length;i++)if(set.has(L[i])&&!set.has(L[i-1])){const t=L[i];L[i]=L[i-1];L[i-1]=t;}}
  commit();fullRender();
}
function dupSel(){
  const sels=getSels();if(!sels.length)return;
  const set=new Set(sels),ordered=doc.shapes.filter(s=>set.has(s)),gm=new Map(),news=[];
  ordered.forEach(s=>{
    const c=clone(s);c.id=doc.next++;c.name=s.name+' copy';moveS(c,20,20);
    if(s.gid){if(!gm.has(s.gid))gm.set(s.gid,doc.gnext++);c.gid=gm.get(s.gid);}
    news.push(c);
  });
  const last=doc.shapes.indexOf(ordered[ordered.length-1]);
  doc.shapes.splice(last+1,0,...news);
  selIds=news.map(s=>s.id);commit();fullRender();
}
function delSel(){
  const set=new Set(selIds);doc.shapes=doc.shapes.filter(s=>!set.has(s.id));selIds=[];commit();fullRender();
}
function posApply(k,val){
  const sels=getSels(),U=unionBox(sels);if(!U||!isFinite(val))return;
  let X=U.x-doc.ax,Y=U.y-doc.ay,W=U.w,H=U.h;
  if(k==='x')X=val;else if(k==='y')Y=val;
  else if(k==='w'){if(val<=0)return;const r=W?val/W:1;W=val;if(opt.lock)H*=r;}
  else if(k==='h'){if(val<=0)return;const r=H?val/H:1;H=val;if(opt.lock)W*=r;}
  const sx=U.w>1e-6?W/U.w:1,sy=U.h>1e-6?H/U.h:1;
  const M=mul(Tr(X+doc.ax-U.x,Y+doc.ay-U.y),scaleAbout(U.x,U.y,sx,sy));
  sels.forEach(s=>xformS(s,M));render();commit();renderProps();
}
function rotSel(deg){
  const sels=getSels(),U=unionBox(sels);if(!U)return;
  const M=rotAbout(deg,U.x+U.w/2,U.y+U.h/2);
  sels.forEach(s=>xformS(s,M));render();commit();renderProps();
}
function flipSel(h){
  const sels=getSels(),U=unionBox(sels);if(!U)return;
  const M=h?scaleAbout(U.x+U.w/2,0,-1,1):scaleAbout(0,U.y+U.h/2,1,-1);
  sels.forEach(s=>xformS(s,M));render();commit();renderProps();
}
function alignSel(kind){
  const sels=getSels();if(!sels.length){toast('আগে shape সিলেক্ট করুন');return;}
  const ref=(opt.toAB||sels.length===1)?{x:doc.ax,y:doc.ay,w:doc.w,h:doc.h}:unionBox(sels);
  sels.forEach(s=>{
    const b=bboxOf(s);if(!b)return;let dx=0,dy=0;
    switch(kind){
      case 'l':dx=ref.x-b.x;break;case 'ch':dx=ref.x+ref.w/2-(b.x+b.w/2);break;case 'r':dx=ref.x+ref.w-(b.x+b.w);break;
      case 't':dy=ref.y-b.y;break;case 'cv':dy=ref.y+ref.h/2-(b.y+b.h/2);break;case 'b':dy=ref.y+ref.h-(b.y+b.h);break;
    }
    moveS(s,dx,dy);
  });
  render();commit();renderProps();
}
function distribute(horiz){
  const sels=getSels();if(sels.length<3){toast('ডিস্ট্রিবিউটে ৩+ shape লাগে');return;}
  const items=sels.map(s=>({s,b:bboxOf(s)})).filter(i=>i.b);
  items.sort((a,b)=>horiz?a.b.x-b.b.x:a.b.y-b.b.y);
  const first=items[0].b,last=items[items.length-1].b;
  const span=horiz?(last.x+last.w-first.x):(last.y+last.h-first.y);
  const sum=items.reduce((t,i)=>t+(horiz?i.b.w:i.b.h),0);
  const gap=(span-sum)/(items.length-1);
  let pos=horiz?first.x:first.y;
  items.forEach(i=>{
    const target=pos,curp=horiz?i.b.x:i.b.y;
    moveS(i.s,horiz?target-curp:0,horiz?0:target-curp);
    pos+=(horiz?i.b.w:i.b.h)+gap;
  });
  render();commit();renderProps();
}

/* ---------- properties panel ---------- */
const rng=(label,k,min,max,step,val,fmt)=>`<div class="row"><label>${label}</label><input type="range" data-k="${k}" min="${min}" max="${max}" step="${step}" value="${val}"><span class="v">${fmt?fmt(val):val}</span></div>`;
const col=(label,k,val)=>`<div class="row"><label>${label}</label><input type="color" data-k="${k}" value="${val}"><input type="text" class="hex" data-hex="${k}" value="${val}" maxlength="7" autocomplete="off" spellcheck="false"><button class="mini ed" data-ed="${k}" title="Eyedropper" style="margin-left:4px">💧</button></div>`;
const chk=(label,k,val)=>`<div class="row"><input type="checkbox" data-k="${k}" ${val?'checked':''}><label>${label}</label></div>`;
const orng=(label,k,min,max,step)=>`<div class="row"><label>${label}</label><input type="range" data-o="${k}" min="${min}" max="${max}" step="${step}" value="${opt[k]}"><span class="v">${opt[k]}</span></div>`;
const ochk=(label,k)=>`<div class="row"><input type="checkbox" data-o="${k}" ${opt[k]?'checked':''}><label>${label}</label></div>`;
const btn=(a,label,cls)=>`<button class="btn sm${cls?' '+cls:''}" data-a="${a}">${label}</button>`;
const ALI={
 'al-l':'<path d="M4 4v16M9 12h11M9 12l4-4M9 12l4 4"/>',
 'al-ch':'<path d="M12 4v16M3 12h6M9 12L6 9M9 12l-3 3M21 12h-6M15 12l3-3M15 12l3 3"/>',
 'al-r':'<path d="M20 4v16M15 12H4M15 12l-4-4M15 12l-4 4"/>',
 'al-t':'<path d="M4 4h16M12 9v11M12 9l-4 4M12 9l4 4"/>',
 'al-cv':'<path d="M4 12h16M12 3v6M12 9L9 6M12 9l3-3M12 21v-6M12 15l-3 3M12 15l3 3"/>',
 'al-b':'<path d="M4 20h16M12 15V4M12 15l-4-4M12 15l4-4"/>'};
const alignGrid=()=>`<div class="alg full">${Object.keys(ALI).map(k=>`<button class="alb" data-a="${k}" aria-label="${k}"><svg data-a="${k}" viewBox="0 0 24 24" width="26" height="26" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" style="pointer-events:none">${ALI[k]}</svg></button>`).join('')}</div>`;
const alignBox=()=>`<div class="full alx"><button class="btn alt" data-a="al-panel">⫴ Align / Distribute</button></div>`;
const fontRow=(val)=>`<div class="row full"><label>Font</label><button class="btn fpick" data-a="fontpick" style="flex:1;text-align:left;font-family:'${esc(val)}',sans-serif">${esc(val)} ▾</button></div>`;
const SELPANEL_OFF=['brush','pencil','blob','eraser'];

function bodyStyle(){
  const sels=getSels(),s=sels[0]||null,defOnly=SELPANEL_OFF.includes(tool);
  const o=(!defOnly&&s)?s:cur;let h='';
  if(tool==='brush')return col('Color','stroke',cur.stroke)+rng('Size','bsize',2,160,1,cur.bsize);
  if(tool==='pencil')return col('Color','stroke',cur.stroke)+rng('Width','sw',1,60,1,cur.sw);
  if(tool==='blob')return col('Color','fill',cur.fill)+rng('Size','bsize',2,160,1,cur.bsize);
  if(tool==='eraser')return rng('Size','esize',2,240,1,cur.esize)+`<div class="muted full">শুধু সিলেক্ট করা shape-এর অংশ মুছবে। আগে Select টুলে shape সিলেক্ট করুন।</div>`;
  const onlyImg=sels.length&&sels.every(x=>x.type==='image'||x.type==='sym');
  const isLine=sels.length&&sels.every(x=>x.type==='line');
  const onlyText=sels.length&&sels.every(x=>x.type==='text');
  const hasShape=!sels.length||sels.some(x=>!['image','sym','text'].includes(x.type));
  if(!onlyImg){
    if(!isLine)h+=`<div class="row"><input type="checkbox" data-k="fillOn" ${o.fillOn?'checked':''}><label>Fill</label></div>`+col('','fill',o.fill)
      +`<div class="row"><input type="checkbox" data-k="grad" ${o.grad?'checked':''}><label>Gradient</label><button class="mini gpop" data-gpop="1" title="Gradient editor" style="margin-left:auto">◧ ✎</button></div>`+(o.grad&&s&&!defOnly?'':col('','fill2',o.fill2))
      +(o.grad&&s&&!defOnly?gradEditor(s):'')
      +(!o.grad&&s&&!defOnly&&!onlyText?patternUI(s):'')
      +swatchUI();
    h+=col('Stroke','stroke',o.stroke)+rng('Width','sw',0,60,1,o.sw);
  }
  if(s){
    h+=rng('Opacity','op',0,1,0.01,s.op,v=>Math.round(v*100));
    {const rs=sels.filter(x=>x.type==='rect');
      if(rs.length){const mx=Math.max(1,Math.floor(Math.min(...rs.map(x=>Math.min(x.w,x.h)))/2));h+=rng('Corners','r',0,mx,1,Math.min(rs[0].r||0,mx));}}
    if(sels.length===1&&s.type==='text')h+=`<div class="row full"><textarea id="p-text" data-k="text" rows="2">${esc(s.text)}</textarea></div>`
      +rng('Size','size',8,400,1,Math.round(s.size))
      +fontRow(s.font)+typoUI(s);
  }
  if(tool==='text'&&!(sels.length===1&&s.type==='text'))h+=fontRow(cur.font);
  if(tool==='poly'||tool==='star')h+=`<div class="full">${rng(tool==='star'?'Points':'Sides','sides',3,16,1,cur.sides)}</div>`;
  if(tool==='grid')h+=rng('Rows','rows',1,20,1,cur.rows)+rng('Cols','cols',1,20,1,cur.cols);
  if(s&&!defOnly)h+=strokeFx(s,onlyImg);
  if(sels.length){
    h+=`<div class="acts full">${btn('dup','Duplicate')}${btn('front','⤒ Front')}${btn('back','⤓ Back')}
      ${sels.length>1?btn('group','Group')+btn('clip','✂ Clip mask'):''}${sels.some(x=>x.cp)?btn('unclip','Release mask'):''}${hasShape?btn('outline','Outline stroke'):''}${proBtns(sels)}${sels.some(x=>x.gid)?btn('ungroup','Ungroup'):''}</div>
    <div class="mvb full"><div class="mvt">Move by : <b id="mv-v">${opt.moveBy||1}</b> px</div>
      <div class="mvr">${btn('mv-','−')}<input type="range" id="mv-r" min="1" max="100" step="1" value="${opt.moveBy||1}">${btn('mv+','+')}</div>
      <div class="mvr mva">${btn('mv-l','◀')}${btn('mv-r2','▶')}${btn('mv-u','▲')}${btn('mv-d','▼')}</div></div>`+alignBox();
  }
  return h;
}
function bodyPosition(){
  const sels=getSels(),U=unionBox(sels);
  if(!U)return `<div class="muted full">আগে এক বা একাধিক shape সিলেক্ট করুন (Multi দিয়ে একাধিক)।</div>`;
  const nf=(l,k,v)=>`<div class="num"><label>${l}</label><input type="number" step="any" data-pos="${k}" value="${num(v)}"></div>`;
  return nf('X','x',U.x-doc.ax)+nf('Y','y',U.y-doc.ay)+nf('W','w',U.w)+nf('H','h',U.h)
   +ochk('W/H অনুপাত ঠিক রাখুন','lock')
   +`<div class="sec">Rotate / Flip</div>
    <div class="row full"><label>Angle</label><input type="number" data-o="rotBy" value="${opt.rotBy}" style="max-width:80px"> ${btn('rot-ccw','⟲')} ${btn('rot-cw','⟳')} ${btn('rot-90','90°')} ${btn('flip-h','Flip ↔')} ${btn('flip-v','Flip ↕')}</div>
    <div class="sec">Align</div>
    <div class="acts full"><button class="btn pri" data-a="al-panel">⫴ Align / Distribute প্যানেল</button></div>`;
}
function bodyPathfinder(){
  const n=getSels().length;
  return `<div class="muted full">${n} টি shape সিলেক্ট (Multi/Marquee দিয়ে একাধিক নিন)। এগুলো পাথে রূপান্তরিত হয়; টেক্সট/ছবি বাদ যায়।</div>
   <div class="acts full">${btn('pf-unite','Union')}${btn('pf-minus','Minus Front')}${btn('pf-intersect','Intersect')}${btn('pf-exclude','Exclude')}${btn('pf-divide','Divide')}</div>
   <div class="acts full">${btn('group','Group')}${btn('ungroup','Ungroup')}</div>`;
}
function bodyImport(){
  return `<div class="full"><label class="btn pri filebtn" style="width:100%;justify-content:center;height:52px">📂 Open — ছবি / SVG / PSD / প্রজেক্ট<input type="file" accept="*/*" multiple data-file="open"></label></div>
   <div class="muted full">একটাই বাটন: ছবি (JPG, PNG, WebP), SVG অথবা .illustra প্রজেক্ট ফাইল বাছুন। ছবি/SVG আর্টবোর্ডে বসে, প্রজেক্ট ফাইল পুরো কাজ খুলে দেয়। (Gallery, Files বা Google Drive থেকেও বাছা যায়।)</div>`;
}
function bodyTrace(){
  const s=getSel();
  if(!s||s.type!=='image')return `<div class="muted full">আগে একটি ছবি সিলেক্ট করুন (Import → Photo)।</div>`;
  const mode=`<div class="row full"><label>Mode</label><select data-o="tmode"><option value="bw" ${opt.tmode==='bw'?'selected':''}>Black &amp; White</option><option value="gray" ${opt.tmode==='gray'?'selected':''}>Grayscale levels</option><option value="color" ${opt.tmode==='color'?'selected':''}>Color</option></select></div>`;
  return mode+(opt.tmode==='bw'?orng('Threshold','thr',10,245,1):opt.tmode==='gray'?orng('Levels','levels',2,6,1):orng('Colors','k',2,8,1))
   +orng('Detail','detail',150,800,10)+orng('Simplify','simp',0.3,4,0.1)+orng('Smooth','smooth',0,1,0.05)+orng('Speckle','speckle',0,200,1)
   +(opt.tmode==='color'?ochk('সাদা ব্যাকগ্রাউন্ড বাদ দিন','ignBg'):'')+ochk('ট্রেসের পর ছবি মুছুন','delImg')+`<div class="acts full">${btn('trace-go','Trace করুন','pri')}</div>`;
}
function bodyBg(){
  const s=getSel();
  if(!s||s.type!=='image')return `<div class="muted full">আগে একটি ছবি সিলেক্ট করুন।</div>`;
  const key=opt.bgKey?`rgb(${opt.bgKey.join(',')})`:'transparent';
  return `<div class="muted full">রঙ-ভিত্তিক রিমুভ: ছবির কিনারা থেকে ব্যাকগ্রাউন্ডের রঙের মতো অংশ মুছে ফেলে (AI নয়)। সাদা/সাধারণ ব্যাকগ্রাউন্ডে ভালো কাজ করে।</div>
   <div class="row"><span class="keyswatch" style="background:${key}"></span><label>${opt.bgKey?'বাছাই করা রঙ':'Auto (কিনারা)'}</label></div>
   <div class="acts">${btn('bg-pick',opt.bgPick?'ছবিতে ট্যাপ করুন…':'🎯 রঙ বাছুন',opt.bgPick?'on':'')}${btn('bg-auto','Auto')}</div>`
   +orng('Tolerance','bgTol',1,150,1)+orng('Feather','bgFeather',0,8,1)+ochk('ভেতরেও একই রঙ মুছুন','bgAll')
   +`<div class="acts full">${btn('bg-go','Background সরান','pri')}</div>`;
}
function bodyTouch(){
  const s=getSel();
  if(!s||s.type!=='text')return `<div class="muted full">আগে একটি টেক্সট সিলেক্ট করুন (Select টুলে ট্যাপ করুন)।</div>`;
  if(s.m)return `<div class="muted full">রোটেট করা টেক্সটে Touch Type চলে না। আগে Position → Angle দিয়ে সোজা করুন।</div>`;
  if(ttIdx===null)return `<div class="muted full">একটি অক্ষর ট্যাপ করুন, তারপর টেনে সরান বা নিচের স্লাইডার ব্যবহার করুন।</div>${btn('tt-resetall','সব রিসেট')}`;
  const c=(s.cs&&s.cs[ttIdx])||{};
  const tr=(label,k,min,max,step,val)=>`<div class="row"><label>${label}</label><input type="range" data-tt="${k}" min="${min}" max="${max}" step="${step}" value="${val}"><span class="v">${num(val)}</span></div>`;
  return tr('Rotate','rot',-180,180,1,c.rot||0)+tr('Scale','sc',0.2,4,0.05,c.sc||1)+tr('Shift X','dx',-300,300,1,c.dx||0)+tr('Baseline','dy',-300,300,1,c.dy||0)
   +`<div class="acts full">${btn('tt-reset','এই অক্ষর রিসেট')}${btn('tt-resetall','সব রিসেট')}</div>`;
}
function renderProps(){
  const el=$('props');
  if(tool==='builder'){el.innerHTML='';el.style.display='none';return;}
  el.style.display='';
  const sels=getSels();
  const PANEL=Object.assign({},typeof PANEL5!=='undefined'?PANEL5:{},{position:bodyPosition,pathfinder:bodyPathfinder,import:bodyImport,trace:bodyTrace,bgremove:bodyBg,touch:bodyTouch});
  let title,body;
  if(PANEL[tool]){title=TOOLINFO[tool][0];body=PANEL[tool]();}
  else{
    title=SELPANEL_OFF.includes(tool)?TOOLINFO[tool][0]+' options':sels.length>1?`${sels.length} shapes`:sels.length?sels[0].name:(tool==='select'||tool==='marquee'||tool==='rotate'?'Defaults (নতুন shape)':'Defaults');
    body=bodyStyle();
  }
  el.innerHTML=`<div class="ph"><span>${esc(title)}</span><button class="mini" id="p-toggle">${propsOpen?'▾':'▴'}</button></div>`+(propsOpen?`<div class="pb">${body}</div>`:'');
}
const STYLE_KEYS=['fill','fill2','grad','fillOn','stroke','sw','op','dash','cap','join','bl','bm','shOn','shc','shx','shy','shb','sho'];
const TEXT_KEYS=['ls','lh','ta','fw','fi','tpo','ul','st','sc','bs','ind'];
const FX_KEYS=['op','bl','bm','shOn','shc','shx','shy','shb','sho'];
function setProp(k,v){
  const sels=getSels();
  if(TEXT_KEYS.includes(k)){sels.forEach(s=>{if(s.type==='text')s[k]=v;});return;}
  if(STYLE_KEYS.includes(k)){
    sels.forEach(s=>{if((s.type==='image'||s.type==='sym')&&!FX_KEYS.includes(k))return;s[k]=v;if(k==='fillOn'&&s.type==='line')s.fillOn=false;});
  }else if(k==='font')sels.forEach(s=>{if(s.type==='text')s.font=v;});
  else if(k==='r')sels.forEach(s=>{if(s.type==='rect')s.r=Math.max(0,Math.min(+v||0,s.w/2,s.h/2));});
  else if(sels.length===1&&['text','size'].includes(k))sels[0][k]=v;
  if(k in cur)cur[k]=v;
}
const normHex=v=>{v=String(v).trim().replace(/^#?/,'#');if(/^#[0-9a-f]{3}$/i.test(v))v='#'+v[1]+v[1]+v[2]+v[2]+v[3]+v[3];return /^#[0-9a-f]{6}$/i.test(v)?v.toLowerCase():null;};
const P=$('props');
P.addEventListener('input',e=>{
  const t=e.target;
  if(t.dataset.gs){gsInput(t);return;}
  if(t.dataset.pat){patInput(t);return;}
  if(t.dataset.k){
    if(t.type==='checkbox')return;
    let v=t.value;
    if(t.type==='range'){v=parseFloat(v);const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=t.dataset.k==='op'?Math.round(v*100):v;}
    if(t.type==='color'){const hx=t.parentNode.querySelector('.hex');if(hx)hx.value=v;}
    setProp(t.dataset.k,v);render();
  }else if(t.dataset.o){
    if(t.type==='checkbox')return;
    let v=t.type==='range'||t.type==='number'?parseFloat(t.value):t.value;
    if(t.type==='number'&&!isFinite(v))return;
    opt[t.dataset.o]=v;const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=v;
  }else if(t.dataset.tt){
    const s=getSel();if(!s||ttIdx===null)return;
    s.cs=s.cs||{};const c=s.cs[ttIdx]=s.cs[ttIdx]||{};
    c[t.dataset.tt]=parseFloat(t.value);
    const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=num(parseFloat(t.value));
    render();
  }
});
P.addEventListener('change',e=>{
  const t=e.target;
  if(t.dataset.gs){commit();if(t.tagName==='SELECT')renderProps();return;}
  if(t.dataset.pat){commit();if(t.tagName==='SELECT')renderProps();return;}
  if(t.dataset.file){const fl=[...t.files],kind=t.dataset.file;t.value='';if(kind==='font'){const ok=fl.filter(f=>/\.(ttf|otf|woff2?)$/i.test(f.name||''));if(!ok.length){toast('শুধু .ttf / .otf ফাইল বাছুন',3000);return;}if(ok.length<fl.length)toast((fl.length-ok.length)+'টি ফাইল বাদ (ফন্ট নয়)',2500);(async()=>{for(const f of ok)await addFontFile(f);if(ok.length>1)toast(ok.length+'টি ফন্ট যোগ হয়েছে',2500);})();return;}
    if(kind==='open'){
      const pj=fl.find(f=>/\.(illustra|json)$/i.test(f.name||''));
      if(pj){openProject(pj);fl.filter(f=>f!==pj).forEach(f=>importFile(f,'photo'));return;}
    }
    fl.forEach(f=>importFile(f,'photo'));return;}
  if(t.dataset.hex){
    const v=normHex(t.value),k=t.dataset.hex;
    if(!v){toast('সঠিক হেক্স কোড দিন (যেমন #FF5733)');t.value=(getSel()||cur)[k];return;}
    t.value=v;const c=t.parentNode.querySelector('input[type=color]');if(c)c.value=v;
    setProp(k,v);if(getSels().length)commit();render();return;
  }
  if(t.dataset.k){
    if(t.type==='checkbox')setProp(t.dataset.k,t.checked);
    if(getSels().length)commit();
    render();
    if(t.type==='checkbox'||t.dataset.k==='sides')renderProps();
    return;
  }
  if(t.dataset.o){
    if(t.type==='checkbox')opt[t.dataset.o]=t.checked;
    else if(t.tagName==='SELECT'){opt[t.dataset.o]=t.value;renderProps();}
    return;
  }
  if(t.dataset.tt){commit();return;}
  if(t.dataset.pos){posApply(t.dataset.pos,parseFloat(t.value));}
});
P.addEventListener('click',e=>{
  if(e.target.id==='p-toggle'){propsOpen=!propsOpen;renderProps();return;}
  const a=e.target.dataset.a;if(!a)return;
  if(proAction(a,e.target))return;
  switch(a){
    case 'mv-':case 'mv+':{opt.moveBy=Math.max(1,Math.min(100,(opt.moveBy||1)+(a==='mv+'?1:-1)));const r=$('mv-r'),v=$('mv-v');if(r)r.value=opt.moveBy;if(v)v.textContent=opt.moveBy;break;}
    case 'mv-l':case 'mv-r2':case 'mv-u':case 'mv-d':{
      const st=opt.moveBy||1,dx=a==='mv-l'?-st:a==='mv-r2'?st:0,dy=a==='mv-u'?-st:a==='mv-d'?st:0;
      const sels=getSels().filter(x=>!x.lock);if(!sels.length){toast('লক করা — সরানো যাবে না',1400);break;}
      sels.forEach(x=>xformS(x,[1,0,0,1,dx,dy]));render();commit();break;}
    case 'altog':opt.alOpen=!opt.alOpen;renderProps();break;
    case 'dup':dupSel();break;case 'del':delSel();break;
    case 'front':case 'back':case 'fwd':case 'bwd':arrange(a);break;
    case 'group':groupSel();break;case 'ungroup':ungroupSel();break;
    case 'rot-cw':rotSel(opt.rotBy);break;case 'rot-ccw':rotSel(-opt.rotBy);break;case 'rot-90':rotSel(90);break;
    case 'flip-h':flipSel(true);break;case 'flip-v':flipSel(false);break;
    case 'al-l':alignSel('l');break;case 'al-ch':alignSel('ch');break;case 'al-r':alignSel('r');break;
    case 'al-t':alignSel('t');break;case 'al-cv':alignSel('cv');break;case 'al-b':alignSel('b');break;
    case 'ds-h':distribute(true);break;case 'ds-v':distribute(false);break;
    case 'pf-unite':case 'pf-minus':case 'pf-intersect':case 'pf-exclude':case 'pf-divide':pathfinder(a.slice(3));break;
    case 'imp-photo':pickFile('image/*','photo');break;case 'imp-svg':pickFile('.svg,image/svg+xml','svg');break;
    case 'imp-txt':pickFile('.txt,text/plain','txt');break;case 'imp-any':pickFile('image/*,.svg,.txt,text/plain','any');break;
    case 'imp-addtext':addTextFromBox();break;
    case 'trace-go':traceSelected();break;
    case 'bg-go':removeBgSelected();break;
    case 'bg-pick':opt.bgPick=!opt.bgPick;renderProps();if(opt.bgPick)toast('ছবির ব্যাকগ্রাউন্ডে ট্যাপ করুন');break;
    case 'bg-auto':opt.bgKey=null;opt.bgPick=false;renderProps();break;
    case 'gs-add':case 'gs-del':case 'gs-rev':gsAction(a,e.target);break;
    case 'tt-reset':{const s=getSel();if(s&&s.cs&&ttIdx!==null){delete s.cs[ttIdx];commit();render();renderProps();}break;}
    case 'tt-resetall':{const s=getSel();if(s){delete s.cs;commit();render();renderProps();}break;}
  }
});

/* ---------- layers / artboard sheet ---------- */
const modal=$('modal'),sheet=$('sheet');
function closeModal(){modal.classList.remove('show');layersOpen=false;}
modal.addEventListener('click',e=>{if(e.target===modal)closeModal();});
let renId=null;
function renderLayers(){
  const L=doc.shapes.slice().reverse();
  const sizes=[['1080 × 1080 (Square)',1080,1080],['1080 × 1920 (Story)',1080,1920],['1920 × 1080 (Wide)',1920,1080],['794 × 1123 (A4)',794,1123]];
  const dis=doc.abLock?'disabled':'';
  const known=sizes.some(z=>z[1]===doc.w&&z[2]===doc.h);
  sheet.innerHTML=`<h3>Layers &amp; Artboard <button class="mini" id="m-close">✕</button></h3>
  ${pagesUI()}
  <div class="row" style="margin-bottom:8px"><button class="btn ${doc.abLock?'':'on'}" id="m-lock">${doc.abLock?'🔒 লক করা — আনলক করুন':'🔓 আনলক — লক করুন'}</button></div>
  ${sizeUI()}
  <div class="row" style="margin-bottom:10px"><input type="checkbox" id="m-bgon" ${doc.bgOn?'checked':''}><label>Background</label><input type="color" id="m-bg" value="${doc.bg}"><input type="text" class="hex" id="m-bghex" value="${doc.bg}" maxlength="7"></div>
  ${symUI()}
  ${L.length?layerRows(L):'<p class="muted">কোনো লেয়ার নেই। নিচের টুল দিয়ে আঁকা শুরু করুন।</p>'}`;
}
sheet.addEventListener('click',e=>{
  const t=e.target;
  if(t.id==='m-close'){closeModal();return;}
  if(t.id==='m-lock'){doc.abLock=!doc.abLock;if(doc.abLock)abSel=false;commit();render();renderLayers();updateHeader();return;}
  if(t.id==='x-copy'){
    const ta=$('x-svg');ta.select();let ok=false;
    try{ok=navigator.clipboard&&navigator.clipboard.writeText(ta.value);}catch(_){}
    try{if(!ok)document.execCommand('copy');}catch(_){}
    t.textContent='Copied ✓';return;
  }
  const row=t.closest('.layer');if(!row)return;
  const s=byId(+row.dataset.id);if(!s)return;
  const a=t.dataset.a;
  if(a==='vis'){s.vis=!s.vis;if(!s.vis)selIds=selIds.filter(i=>i!==s.id);commit();}
  else if(a==='lock'){s.lock=!s.lock;commit();}
  else if(a==='del'){doc.shapes=doc.shapes.filter(x=>x.id!==s.id);selIds=selIds.filter(i=>i!==s.id);commit();}
  else if(a==='ren'){renId=renId===s.id?null:s.id;renderLayers();setTimeout(()=>{const i=sheet.querySelector('.rn');if(i){i.focus();i.select();}},30);return;}
  else if(a==='pick'){if(s.vis)selIds=(tool==='node'?[s.id]:expandGroup(s.id));}
  fullRender();
});
sheet.addEventListener('change',e=>{
  const t=e.target;
  if(t.classList&&t.classList.contains('rn')){const row=t.closest('.layer'),s=row&&byId(+row.dataset.id);if(s){s.name=(t.value.trim()||s.name).slice(0,40);renId=null;commit();renderLayers();}return;}
  if(t.id==='m-size'){const [w,h]=t.value.split('x').map(Number);doc.w=w;doc.h=h;commit();render();fitView();renderLayers();}
  if(t.id==='m-w'||t.id==='m-h'){const v=Math.max(50,Math.min(8000,parseFloat(t.value)||doc.w));if(t.id==='m-w')doc.w=v;else doc.h=v;commit();render();fitView();renderLayers();}
  if(t.id==='m-bgon'){doc.bgOn=t.checked;commit();render();}
  if(t.id==='m-bg'){doc.bg=t.value;$('m-bghex').value=t.value;commit();render();}
  if(t.id==='m-bghex'){const v=normHex(t.value);if(v){doc.bg=v;commit();render();renderLayers();}else toast('সঠিক হেক্স কোড দিন');}
});
sheet.addEventListener('input',e=>{if(e.target.id==='m-bg'){doc.bg=e.target.value;$('m-bghex').value=e.target.value;render();}});
$('b-layers').onclick=()=>{if(pen)finishPen();layersOpen=true;renderLayers();modal.classList.add('show');};

/* ---------- export ---------- */
function buildSVG(o={}){
  const list=doc.shapes.filter(s=>s.vis);
  const d=allDefs(list);
  const used=new Set(list.filter(s=>s.type==='text').map(s=>s.font));
  const fcss=(doc.fonts||[]).filter(f=>used.has(f.name)&&assets[f.aid]).map(f=>window.fontFaceCSS?window.fontFaceCSS(f):`@font-face{font-family:"${f.name}";src:url(${assets[f.aid]})}`).join('');
  const bgc=(doc.bgOn&&!o.transparent)?doc.bg:(o.solid?'#ffffff':null);
  return `<svg xmlns="http://www.w3.org/2000/svg" width="${doc.w}" height="${doc.h}" viewBox="${doc.ax} ${doc.ay} ${doc.w} ${doc.h}">\n`+
    (d||fcss?`<defs>${fcss?`<style>${fcss}</style>`:''}${d}</defs>\n`:'')+
    (bgc?`<rect x="${doc.ax}" y="${doc.ay}" width="${doc.w}" height="${doc.h}" fill="${bgc}"/>\n`:'')+
    list.map(s=>renderShape(s,true)).join('\n')+'\n</svg>';
}
$('b-export').onclick=()=>{
  if(pen)finishPen();
  layersOpen=false;
  const code=buildSVG();
  sheet.innerHTML=`<h3>Export <button class="mini" id="m-close">✕</button></h3>
    <div class="prev" id="x-prev"><span class="muted">PNG তৈরি হচ্ছে…</span></div>
    <p class="muted">উপরের ছবিতে লম্বা চাপ দিয়ে PNG সেভ করুন। নিচের SVG কোড কপি করে <b>.svg</b> ফাইল হিসেবে সেভ করতে পারবেন।</p>
    <textarea class="code" id="x-svg" readonly></textarea>
    <div class="acts" style="margin-top:8px"><button class="btn pri" id="x-copy">Copy SVG</button></div>`;
  $('x-svg').value=code;
  modal.classList.add('show');
  const img=new Image();
  const url=URL.createObjectURL(new Blob([code],{type:'image/svg+xml'}));
  img.onload=()=>{
    try{
      const sc=Math.min(1,2000/Math.max(doc.w,doc.h));
      const c=document.createElement('canvas');c.width=Math.round(doc.w*sc);c.height=Math.round(doc.h*sc);
      c.getContext('2d').drawImage(img,0,0,c.width,c.height);
      const out=new Image();out.src=c.toDataURL('image/png');
      const pv=$('x-prev');if(pv){pv.innerHTML='';pv.appendChild(out);}
    }catch(err){const pv=$('x-prev');if(pv)pv.innerHTML='<span class="muted">PNG প্রিভিউ সম্ভব হয়নি, SVG কোড ব্যবহার করুন।</span>';}
    URL.revokeObjectURL(url);
  };
  img.onerror=()=>{const pv=$('x-prev');if(pv)pv.innerHTML='<span class="muted">প্রিভিউ লোড হয়নি।</span>';};
  img.src=url;
};

/* ---------- keyboard (desktop) ---------- */
document.addEventListener('keydown',e=>{
  const tg=e.target;if(tg&&(tg.tagName==='INPUT'||tg.tagName==='TEXTAREA'||tg.tagName==='SELECT'))return;
  const mod=e.ctrlKey||e.metaKey;
  if(mod&&e.key.toLowerCase()==='z'){e.preventDefault();e.shiftKey?redo():undo();}
  else if(mod&&e.key.toLowerCase()==='y'){e.preventDefault();redo();}
  else if(mod&&e.key.toLowerCase()==='g'){e.preventDefault();e.shiftKey?ungroupSel():groupSel();}
  else if(mod&&e.key.toLowerCase()==='d'){e.preventDefault();dupSel();}
  else if((e.key==='Delete'||e.key==='Backspace')&&selIds.length)delSel();
  else if(e.key==='Enter'&&pen)finishPen();
  else if(e.key==='Escape'){if(pen)cancelPen();else if(sb)cancelBuilder();else setSel([]);}
});
window.addEventListener('resize',()=>{renderOverlay();});

document.addEventListener('input',e=>{if(e.target&&e.target.id==='mv-r'){opt.moveBy=+e.target.value;const v=$('mv-v');if(v)v.textContent=opt.moveBy;}});

;
/* ==== tools.js ==== */
'use strict';
/* ===== Illustra tools: pointer handling and drawing tools ===== */

/* ---------- small geometry utils ---------- */
function segDist(p,a,b){
  const dx=b[0]-a[0],dy=b[1]-a[1],l2=dx*dx+dy*dy;
  if(!l2)return Math.hypot(p[0]-a[0],p[1]-a[1]);
  let t=((p[0]-a[0])*dx+(p[1]-a[1])*dy)/l2;t=Math.max(0,Math.min(1,t));
  return Math.hypot(p[0]-(a[0]+t*dx),p[1]-(a[1]+t*dy));
}
function dpIdx(pts,tol,lo,hi){
  lo=lo||0;hi=hi===undefined?pts.length-1:hi;
  const keep=new Set([lo,hi]),st=[[lo,hi]];
  while(st.length){
    const [a,b]=st.pop();let md=0,mi=-1;
    for(let i=a+1;i<b;i++){const d=segDist(pts[i],pts[a],pts[b]);if(d>md){md=d;mi=i;}}
    if(md>tol&&mi>=0){keep.add(mi);st.push([a,mi],[mi,b]);}
  }
  return [...keep].sort((a,b)=>a-b);
}
function smoothNodes(pts,closed,k,cornerDeg){
  const n=pts.length;
  return pts.map((p,i)=>{
    const pr=pts[i-1]||(closed?pts[n-1]:p),nx=pts[i+1]||(closed?pts[0]:p);
    let hx=(nx[0]-pr[0])*k,hy=(nx[1]-pr[1])*k;
    if(cornerDeg!=null&&pr!==p&&nx!==p){
      const a1=Math.atan2(p[1]-pr[1],p[0]-pr[0]),a2=Math.atan2(nx[1]-p[1],nx[0]-p[0]);
      let d=Math.abs(a2-a1);if(d>Math.PI)d=2*Math.PI-d;
      if(d*180/Math.PI>cornerDeg){hx=0;hy=0;}
    }
    const nd=mkNode(p[0],p[1]);nd.ix=p[0]-hx;nd.iy=p[1]-hy;nd.ox=p[0]+hx;nd.oy=p[1]+hy;nd.smooth=!(hx===0&&hy===0);
    return nd;
  });
}
function outlinePoly(pts,rad){
  const n=pts.length,STEPS=7;
  if(n===1){const o=[];for(let j=0;j<12;j++){const a=j*Math.PI/6;o.push([pts[0][0]+rad[0]*Math.cos(a),pts[0][1]+rad[0]*Math.sin(a)]);}return o;}
  const L=[],R=[],nn=[];let lt=[1,0];
  for(let i=0;i<n;i++){
    const a=pts[Math.max(i-1,0)],b=pts[Math.min(i+1,n-1)];
    let tx=b[0]-a[0],ty=b[1]-a[1];const l=Math.hypot(tx,ty);
    if(l<1e-9){tx=lt[0];ty=lt[1];}else{tx/=l;ty/=l;lt=[tx,ty];}
    const nx=-ty,ny=tx;nn.push([nx,ny,tx,ty]);
    L.push([pts[i][0]+nx*rad[i],pts[i][1]+ny*rad[i]]);
    R.push([pts[i][0]-nx*rad[i],pts[i][1]-ny*rad[i]]);
  }
  const out=[...L];
  let c=pts[n-1],r=rad[n-1],t0=Math.atan2(nn[n-1][1],nn[n-1][0]);
  for(let j=1;j<STEPS;j++){const a=t0-j*Math.PI/STEPS;out.push([c[0]+r*Math.cos(a),c[1]+r*Math.sin(a)]);}
  for(let i=n-1;i>=0;i--)out.push(R[i]);
  c=pts[0];r=rad[0];t0=Math.atan2(nn[0][1],nn[0][0])+Math.PI;
  for(let j=1;j<STEPS;j++){const a=t0-j*Math.PI/STEPS;out.push([c[0]+r*Math.cos(a),c[1]+r*Math.sin(a)]);}
  return out;
}


/* ---------- segment bend + smooth-handle helpers ---------- */
function alignOpp(n,side){ // keep the opposite handle collinear (own length kept)
  const c=side==='o'?['o','i']:['i','o'];
  const vx=n[c[0]+'x']-n.x,vy=n[c[0]+'y']-n.y,L=Math.hypot(vx,vy);
  const ox=n[c[1]+'x']-n.x,oy=n[c[1]+'y']-n.y,OL=Math.hypot(ox,oy);
  if(L<.01||OL<.5)return;
  n[c[1]+'x']=n.x-vx/L*OL;n[c[1]+'y']=n.y-vy/L*OL;
}
function bzp(P,t){const u=1-t;return{x:u*u*u*P[0][0]+3*u*u*t*P[1][0]+3*u*t*t*P[2][0]+t*t*t*P[3][0],y:u*u*u*P[0][1]+3*u*u*t*P[1][1]+3*u*t*t*P[2][1]+t*t*t*P[3][1]};}
function segHit(nodes,closed,p,R){
  const n=nodes.length;let best=null;
  const cnt=closed?n:n-1;
  for(let i=0;i<cnt;i++){
    const a=nodes[i],b=nodes[(i+1)%n],P=[[a.x,a.y],[a.ox,a.oy],[b.ix,b.iy],[b.x,b.y]];
    for(let k=0;k<=30;k++){const t=k/30,q=bzp(P,t),d=Math.hypot(q.x-p.x,q.y-p.y);
      if(d<R&&(!best||d<best.d))best={i,j:(i+1)%n,t,d};}
  }
  return best;
}
function bendNodes(orig,h,dx,dy){
  const nodes=clone(orig),a=nodes[h.i],b=nodes[h.j],t=Math.min(.92,Math.max(.08,h.t));
  const b1=3*(1-t)*(1-t)*t,b2=3*(1-t)*t*t,k=1/((1-t)*b1+t*b2),w1=k*(1-t),w2=k*t;
  a.ox+=dx*w1;a.oy+=dy*w1;b.ix+=dx*w2;b.iy+=dy*w2;
  return nodes;
}

/* ---------- pen ---------- */
function penDown(p){
  const q={x:snap(p.x),y:snap(p.y)};
  if(!pen)pen={nodes:[],drag:false};
  const n=pen.nodes;
  const R=14/view.z;
  if(n.length){
    const si=pen.sel!=null&&n[pen.sel]?pen.sel:n.length-1,sn=n[si];
    if(sn.vp)for(const k in sn.vp){
      if(Math.hypot(p.x-sn.vp[k][0],p.y-sn.vp[k][1])<R){action={type:'penedit',i:si,k,orig:clone(n),sx:p.x,sy:p.y,moved:false};return;}
    }
    for(const k of ['i','o']){
      const hx=sn[k+'x'],hy=sn[k+'y'];
      if(Math.abs(hx-sn.x)+Math.abs(hy-sn.y)>.5&&Math.hypot(p.x-hx,p.y-hy)<R){
        action={type:'penedit',i:si,k,orig:clone(n),sx:p.x,sy:p.y,moved:false};return;
      }
    }
    if(n.length>=3&&!pen.closed&&Math.hypot(p.x-n[0].x,p.y-n[0].y)<R){action={type:'penclose',orig:clone(n),sx:p.x,sy:p.y,moved:false};return;}
    let bi=-1;
    {const near=[];n.forEach((nn,i)=>{const d=Math.hypot(p.x-nn.x,p.y-nn.y);if(d<R)near.push([d,i]);});
     near.sort((x,y)=>x[0]-y[0]);
     if(near.length){bi=near[0][1];
       const k=near.findIndex(x=>x[1]===pen.sel);
       if(near.length>1&&k>=0)bi=near[(k+1)%near.length][1]; // overlapping anchors: tap again to pick the next one
     }}
    if(bi>=0){const was=pen.sel===bi;pen.sel=bi;action={type:'penedit',i:bi,k:'a',orig:clone(n),sx:p.x,sy:p.y,moved:false,was};renderOverlay();return;}
  }
  if(n.length>=2){
    const h=segHit(n,!!pen.closed,p,10/view.z);
    if(h){action={type:'bend',target:'pen',hit:h,orig:clone(n),sx:p.x,sy:p.y,q,moved:false};return;}
  }
  penPlace(q);
}
function penPlace(q){
  const n=pen.nodes;pen.closed=false;
  {const pv=n[n.length-1];
   if(pv&&!opt.penBoth){const li=Math.hypot(pv.ix-pv.x,pv.iy-pv.y),lo=Math.hypot(pv.ox-pv.x,pv.oy-pv.y);
     if(li>.5&&lo<.5){pv.ox=pv.x-(pv.ix-pv.x);pv.oy=pv.y-(pv.iy-pv.y);pv.smooth=true;}}}
  const nd=mkNode(q.x,q.y);nd.smooth=true;n.push(nd);pen.sel=n.length-1;
  pen.drag=true;action={type:'pen'};
  updateBars();renderOverlay();
}
function penMove(p){
  if(!pen||!pen.drag)return;
  const nd=pen.nodes[pen.nodes.length-1];
  const dx=p.x-nd.x,dy=p.y-nd.y;
  if(Math.hypot(dx,dy)*view.z<2)return;
  const first=pen.nodes.length===1;
  if(opt.penBoth){nd.ox=nd.x+dx;nd.oy=nd.y+dy;nd.ix=nd.x-dx;nd.iy=nd.y-dy;nd.smooth=true;}
  else if(first){nd.ox=nd.x+dx;nd.oy=nd.y+dy;nd.ix=nd.x;nd.iy=nd.y;nd.smooth=false;}
  else{nd.ix=nd.x-dx;nd.iy=nd.y-dy;nd.ox=nd.x;nd.oy=nd.y;nd.smooth=false;}
  if(!penMove.raf)penMove.raf=requestAnimationFrame(()=>{penMove.raf=0;if(pen)renderOverlay();});
}
function penUndo(){
  if(!pen||!pen.nodes.length){cancelPen();return;}
  pen.nodes.pop();pen.drag=false;action=null;
  const last=pen.nodes[pen.nodes.length-1];
  if(!last)pen=null;else pen.sel=pen.nodes.length-1;
  render();updateBars();
}
function joinNodes(nodes){ // make the two handles of every joint meet on one straight line (small kinks only; real corners stay)
  nodes.forEach(nd=>{
    const li=Math.hypot(nd.ix-nd.x,nd.iy-nd.y),lo=Math.hypot(nd.ox-nd.x,nd.oy-nd.y);
    if(li<.5||lo<.5)return;
    const ui=[(nd.x-nd.ix)/li,(nd.y-nd.iy)/li],uo=[(nd.ox-nd.x)/lo,(nd.oy-nd.y)/lo];
    if(ui[0]*uo[0]+ui[1]*uo[1]<Math.cos(50*Math.PI/180))return;
    let dx=ui[0]+uo[0],dy=ui[1]+uo[1];const l=Math.hypot(dx,dy)||1;dx/=l;dy/=l;
    nd.ox=nd.x+dx*lo;nd.oy=nd.y+dy*lo;nd.ix=nd.x-dx*li;nd.iy=nd.y-dy*li;nd.smooth=true;
  });
}
function finishPen(closed){
  if(!pen)return;
  if(closed===undefined)closed=!!pen.closed;
  if(closed&&pen.nodes.length<3)closed=false;
  const n=pen.nodes;pen=null;n.forEach(nd=>{delete nd.vp;});joinNodes(n);
  if(n.length>=2){
    const s=base('path',{nodes:n,closed:!!closed});
    s.fillOn=closed?cur.fillOn:false;
    doc.shapes.push(s);selIds=[s.id];
    tool='select';commit();
  }
  renderTools();render();renderProps();updateBars();
}
function cancelPen(){pen=null;action=null;render();updateBars();}

/* ---------- anchor editing ---------- */
function sharpNode(s,i){const n=s.nodes[i];n.ix=n.ox=n.x;n.iy=n.oy=n.y;n.smooth=false;}
function smoothNode(s,i){
  const N=s.nodes,n=N[i];
  const pr=N[i-1]||(s.closed?N[N.length-1]:n),nx=N[i+1]||(s.closed?N[0]:n);
  const dx=(nx.x-pr.x)/6,dy=(nx.y-pr.y)/6;
  n.ix=n.x-dx;n.iy=n.y-dy;n.ox=n.x+dx;n.oy=n.y+dy;n.smooth=true;
}
function toggleNode(s,i){
  const n=s.nodes[i];nodeSel=i;
  if(n.ix!==n.x||n.iy!==n.y||n.ox!==n.x||n.oy!==n.y)sharpNode(s,i);else smoothNode(s,i);
  commit();render();updateBars();
}
function deleteNode(s,i){
  if(s.nodes.length<=2){toast('কমপক্ষে ২টি অ্যাঙ্কর থাকতে হবে');return;}
  s.nodes.splice(i,1);nodeSel=null;commit();render();updateBars();
}
const lerp=(a,b,t)=>[a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t];
function bez(P0,P1,P2,P3,t){
  const u=1-t;
  return [u*u*u*P0[0]+3*u*u*t*P1[0]+3*u*t*t*P2[0]+t*t*t*P3[0],u*u*u*P0[1]+3*u*u*t*P1[1]+3*u*t*t*P2[1]+t*t*t*P3[1]];
}
function nearestOnPath(s,p){
  const N=s.nodes,cnt=s.closed?N.length:N.length-1;let best=null;
  for(let i=0;i<cnt;i++){
    const a=N[i],b=N[(i+1)%N.length];
    const P0=[a.x,a.y],P1=[a.ox,a.oy],P2=[b.ix,b.iy],P3=[b.x,b.y];
    let bt=0,bd=1e18;
    for(let k=0;k<=40;k++){const t=k/40,q=bez(P0,P1,P2,P3,t),d=Math.hypot(q[0]-p.x,q[1]-p.y);if(d<bd){bd=d;bt=t;}}
    for(let k=-10;k<=10;k++){const t=Math.max(0,Math.min(1,bt+k/400)),q=bez(P0,P1,P2,P3,t),d=Math.hypot(q[0]-p.x,q[1]-p.y);if(d<bd){bd=d;bt=t;}}
    if(!best||bd<best.d)best={d:bd,seg:i,t:bt};
  }
  return best;
}
function addAnchorAt(s,p){
  const b=nearestOnPath(s,p);
  if(!b||b.d*view.z>30){toast('পাথের লাইনের কাছে ট্যাপ করুন');return;}
  const N=s.nodes,a=N[b.seg],c=N[(b.seg+1)%N.length],t=b.t;
  const P0=[a.x,a.y],P1=[a.ox,a.oy],P2=[c.ix,c.iy],P3=[c.x,c.y];
  const P01=lerp(P0,P1,t),P12=lerp(P1,P2,t),P23=lerp(P2,P3,t),P012=lerp(P01,P12,t),P123=lerp(P12,P23,t),P=lerp(P012,P123,t);
  a.ox=P01[0];a.oy=P01[1];c.ix=P23[0];c.iy=P23[1];
  const nn={x:P[0],y:P[1],ix:P012[0],iy:P012[1],ox:P123[0],oy:P123[1],smooth:true};
  N.splice(b.seg+1,0,nn);
  nodeSel=b.seg+1;commit();render();updateBars();
}

/* ---------- drawing shapes ---------- */
function buildGrid(s,a,q){
  const x0=Math.min(a.x,q.x),y0=Math.min(a.y,q.y),w=Math.abs(q.x-a.x),h=Math.abs(q.y-a.y),subs=[];
  for(let i=0;i<=cur.cols;i++){const x=x0+w*i/cur.cols;subs.push({nodes:[mkNode(x,y0),mkNode(x,y0+h)],closed:false});}
  for(let j=0;j<=cur.rows;j++){const y=y0+h*j/cur.rows;subs.push({nodes:[mkNode(x0,y),mkNode(x0+w,y)],closed:false});}
  s.nodes=subs[0].nodes;s.closed=false;s.more=subs.slice(1);
}
function buildSpiral(s,a,q){
  const R=Math.max(2,Math.hypot(q.x-a.x,q.y-a.y)),ang=Math.atan2(q.y-a.y,q.x-a.x),turns=3,N=turns*16,pts=[];
  for(let i=0;i<=N;i++){const th=ang+i/N*turns*2*Math.PI,r=R*i/N;pts.push([a.x+r*Math.cos(th),a.y+r*Math.sin(th)]);}
  s.nodes=smoothNodes(pts,false,1/6);s.closed=false;s.more=[];
}
function updateDraw(a,q){
  const s=action.shape;
  switch(s.type){
    case 'rect':s.x=Math.min(a.x,q.x);s.y=Math.min(a.y,q.y);s.w=Math.abs(q.x-a.x);s.h=Math.abs(q.y-a.y);break;
    case 'ellipse':s.cx=(a.x+q.x)/2;s.cy=(a.y+q.y)/2;s.rx=Math.abs(q.x-a.x)/2;s.ry=Math.abs(q.y-a.y)/2;break;
    case 'line':s.x1=a.x;s.y1=a.y;s.x2=q.x;s.y2=q.y;break;
    case 'poly':{const r=Math.hypot(q.x-a.x,q.y-a.y),ang=Math.atan2(q.y-a.y,q.x-a.x);s.pts=polyPts(a.x,a.y,r,ang,cur.sides,s.star);break;}
    case 'path':if(s._sp)buildSpiral(s,a,q);else buildGrid(s,a,q);break;
  }
}
function startDraw(p){
  const a={x:snap(p.x),y:snap(p.y)};let s;
  if(tool==='rect'||tool==='rrect')s=base('rect',{x:a.x,y:a.y,w:0,h:0,r:tool==='rrect'?40:0});
  else if(tool==='spiral'){s=base('path',{nodes:[mkNode(a.x,a.y)],closed:false,more:[]});s.fillOn=false;s.sw=Math.max(cur.sw,2);s._sp=1;s.name='Spiral '+s.id;}
  else if(tool==='ellipse')s=base('ellipse',{cx:a.x,cy:a.y,rx:0,ry:0});
  else if(tool==='line'){s=base('line',{x1:a.x,y1:a.y,x2:a.x,y2:a.y});s.sw=Math.max(cur.sw,1);}
  else if(tool==='grid'){s=base('path',{nodes:[mkNode(a.x,a.y)],closed:false,more:[]});s.name='Grid '+s.id;s.fillOn=false;s.sw=Math.max(cur.sw,1);}
  else s=base('poly',{pts:polyPts(a.x,a.y,1,0,3,false),star:tool==='star'});
  doc.shapes.push(s);
  action={type:'draw',shape:s,start:a,moved:false,sx:p.x,sy:p.y};
  render();
}
function endDraw(p){
  const s=action.shape,a=action.start;
  if(!action.moved){
    if(s.type==='rect'||s.type==='ellipse')updateDraw({x:p.x-100,y:p.y-100},{x:p.x+100,y:p.y+100});
    else if(s.type==='line')updateDraw({x:p.x-100,y:p.y},{x:p.x+100,y:p.y});
    else if(s.type==='path'&&s._sp)updateDraw(a,{x:a.x+120,y:a.y});
    else if(s.type==='path')updateDraw({x:p.x-150,y:p.y-150},{x:p.x+150,y:p.y+150});
    else updateDraw(a,{x:a.x,y:a.y-100});
  }
  delete s._sp;selIds=[s.id];tool='select';action=null;commit();
  renderTools();render();renderProps();updateBars();
}

/* ---------- brush / pencil / blob / eraser ---------- */
const pressureOf=e=>(e.pointerType==='pen'&&e.pressure>0)?e.pressure:null;
function startBrush(e,p){
  action={type:'brush',kind:tool,pts:[[p.x,p.y]],pr:[pressureOf(e)]};
  renderOverlay();
}
function brushMove(e,p){
  const a=action,last=a.pts[a.pts.length-1];
  if(Math.hypot(p.x-last[0],p.y-last[1])*view.z<2.5)return;
  a.pts.push([p.x,p.y]);a.pr.push(pressureOf(e));renderOverlay();
}
function finishBrush(a){
  const pts=a.pts;
  if(a.kind==='eraser'){applyEraser(pts);return;}
  const tol=(a.kind==='pencil'?2:0.9)/view.z;
  const idx=dpIdx(pts,tol);
  const sp=idx.map(i=>pts[i]),spr=idx.map(i=>a.pr[i]);
  let s;
  if(a.kind==='pencil'){
    if(sp.length<2){render();return;}
    s=base('path',{nodes:smoothNodes(sp,false,1/6),closed:false});
    s.fillOn=false;s.stroke=cur.stroke;s.sw=Math.max(cur.sw,1);s.name='Pencil '+s.id;
  }else{
    const r0=cur.bsize/2,n=sp.length,cum=[0];
    for(let i=1;i<n;i++)cum.push(cum[i-1]+Math.hypot(sp[i][0]-sp[i-1][0],sp[i][1]-sp[i-1][1]));
    const total=cum[n-1]||0;
    const rad=sp.map((_,i)=>{
      let f=spr[i]!=null?Math.max(.15,spr[i]*1.3):1;
      if(a.kind==='brush'){const tp=Math.min(1,.3+cum[i]/(r0*3+1e-6),.3+(total-cum[i])/(r0*3+1e-6));f*=tp;}
      return Math.max(.5,r0*f);
    });
    const poly=outlinePoly(sp,rad);
    s=base('path',{nodes:smoothNodes(poly,true,1/6),closed:true});
    s.fillOn=true;s.sw=0;
    if(a.kind==='blob'){s.fill=cur.fill;s.blob=true;s.name='Blob '+s.id;}
    else{s.fill=cur.stroke;s.name='Brush '+s.id;}
    s.grad=false;
  }
  doc.shapes.push(s);selIds=[s.id];
  if(s.blob&&typeof mergeBlob==='function'){render();renderProps();mergeBlob(s).then(()=>{commit();render();renderProps();});return;}
  commit();render();renderProps();
}
function applyEraser(pts){
  const w=cur.esize,tol=1/view.z;
  const idx=dpIdx(pts,tol),sp=idx.map(i=>[num(pts[i][0]),num(pts[i][1])]);
  let x1=1e18,y1=1e18,x2=-1e18,y2=-1e18;
  sp.forEach(p=>{x1=Math.min(x1,p[0]);y1=Math.min(y1,p[1]);x2=Math.max(x2,p[0]);y2=Math.max(y2,p[1]);});
  x1-=w/2;y1-=w/2;x2+=w/2;y2+=w/2;
  const targets=getSels().filter(s=>s.vis&&!s.lock);
  if(!targets.length){toast('আগে যে shape মুছবেন সেটি সিলেক্ট করুন',2400);render();return;}
  let n=0;
  targets.forEach(s=>{
    const b=bboxOf(s);if(!b)return;
    if(b.x>x2||b.x+b.w<x1||b.y>y2||b.y+b.h<y1)return;
    (s.er=s.er||[]).push({w,pts:sp.map(p=>p.slice())});n++;
  });
  if(n){commit();}else toast('ঘষার জায়গায় সিলেক্ট করা shape নেই');
  render();
}

/* ---------- touch type ---------- */
function ttChars(s){
  const g=$('s'+s.id);if(!g||s.m)return [];
  const els=g.querySelectorAll('text'),lines=String(s.text).split('\n');
  let idx=0;const out=[];
  lines.forEach((ln,i)=>{
    const el=els[i];
    if(el)for(let j=0;j<ln.length;j++){try{const r=el.getExtentOfChar(j);out.push({idx:idx+j,x:r.x,y:r.y,w:r.width,h:r.height});}catch(e){}}
    idx+=ln.length+1;
  });
  return out;
}

/* ---------- pointer plumbing ---------- */
const DRAW_TOOLS=['rect','rrect','ellipse','poly','star','line','grid','spiral'];
const NEWT={}; // extra tools (pro5.js)
const BRUSH_TOOLS=['brush','pencil','blob','eraser'];
function restoreOrigs(origs){origs.forEach(o=>{const i=doc.shapes.findIndex(s=>s.id===o.id);if(i>=0)doc.shapes[i]=clone(o);});}
function cancelAction(){
  if(!action)return;
  const a=action;
  if(a.cr)a.cr(a);
  if(a.type==='draw')doc.shapes=doc.shapes.filter(s=>s!==a.shape);
  else if(a.origs)restoreOrigs(a.origs);
  else if(a.type==='node'&&a.orig)restoreOrigs([a.orig]);
  else if(a.type==='abmove'||a.type==='abresize'){doc.ax=a.orig.ax;doc.ay=a.orig.ay;doc.w=a.orig.w;doc.h=a.orig.h;}
  else if((a.type==='penedit'||a.type==='penclose')&&pen)pen.nodes=clone(a.orig);
  else if(a.type==='crop'&&crop)crop.r=a.r0;
  else if(a.type==='bend'){if(a.target==='pen'&&pen)pen.nodes=clone(a.orig);else{const i=doc.shapes.findIndex(s=>s.id===a.id);if(i>=0)doc.shapes[i]=clone(a.orig);}}
  else if(a.type==='pen'&&pen){if(pen.drag){pen.nodes.pop();if(!pen.nodes.length)pen=null;updateBars();}if(pen)pen.drag=false;}
  action=null;render();
}
svg.addEventListener('pointerdown',e=>{
  e.preventDefault();
  try{svg.setPointerCapture(e.pointerId);}catch(_){}
  ptrs.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(ptrs.size>=2){
    cancelAction();
    const v=[...ptrs.values()],r=rectOf();
    const d=Math.hypot(v[0].x-v[1].x,v[0].y-v[1].y),mx=(v[0].x+v[1].x)/2,my=(v[0].y+v[1].y)/2;
    pinch={d0:d,v0:{...view},wx:(mx-r.left-view.x)/view.z,wy:(my-r.top-view.y)/view.z};
    return;
  }
  onDown(e);
});
function panStart(e){action=null;}
function onDown(e){
  closeFlyout();
  const p=toWorld(e),t=e.target,ds=t.dataset||{};
  if(sb){sbDown(p);return;}
  if(tool==='bgremove'&&opt.bgPick){bgPickAt(t,p);return;}
  if(tool==='hand'){panStart(e);return;}
  if(NEWT[tool]){NEWT[tool](e,p,t,ds);return;}
  if(tool==='pen'){penDown(p);return;}
  if(DRAW_TOOLS.includes(tool)){startDraw(p);return;}
  if(BRUSH_TOOLS.includes(tool)){startBrush(e,p);return;}
  if(tool==='text'){textDown(p,t);return;}
  if(tool==='touch'){touchDown(e,p,t);return;}
  if(tool==='rotate'){rotDown(e,p,t);return;}
  if(tool==='builder'){panStart(e);return;}
  if(tool==='crop'){cropDown(e,p,t,ds);return;}
  if(ANCHOR_TOOLS.includes(tool)){anchorDown(e,p,t,ds);return;}
  selectDown(e,p,t,ds);
}
function cropDown(e,p,t,ds){
  if(ds.c&&crop){action={type:'crop',k:ds.c,r0:{...crop.r},sx:p.x,sy:p.y};return;}
  const g=t.closest&&t.closest('[data-id]');
  if(g){const id=+g.dataset.id;if(!crop||crop.id!==id){selIds=expandGroup(id).slice(0,1);startCrop();render();renderProps();updateBars();}}
}
function smartPrep(a){
  const sels=getSels(),ids=new Set(sels.map(s=>s.id));
  a.box0=unionBox(sels);
  const xs=[doc.ax,doc.ax+doc.w/2,doc.ax+doc.w],ys=[doc.ay,doc.ay+doc.h/2,doc.ay+doc.h];
  doc.shapes.forEach(s=>{if(ids.has(s.id)||!s.vis)return;const b=bboxOf(s);if(!b)return;xs.push(b.x,b.x+b.w/2,b.x+b.w);ys.push(b.y,b.y+b.h/2,b.y+b.h);});
  a.cx=xs;a.cy=ys;
}
function smartSnap(a,dx,dy){
  guides=[];const B=a.box0;if(!B||!a.cx)return [dx,dy];
  const T=6/view.z;let bx=null,by=null;
  [B.x+dx,B.x+B.w/2+dx,B.x+B.w+dx].forEach(m=>a.cx.forEach(c=>{const d=c-m;if(Math.abs(d)<T&&(!bx||Math.abs(d)<Math.abs(bx.d)))bx={d,c};}));
  [B.y+dy,B.y+B.h/2+dy,B.y+B.h+dy].forEach(m=>a.cy.forEach(c=>{const d=c-m;if(Math.abs(d)<T&&(!by||Math.abs(d)<Math.abs(by.d)))by={d,c};}));
  if(bx){dx+=bx.d;guides.push({x:bx.c});}
  if(by){dy+=by.d;guides.push({y:by.c});}
  return [dx,dy];
}
function selectDown(e,p,t,ds){
  const sels=getSels();
  if(ds.h&&sels.length&&curBox){
    const U={...curBox};
    if(ds.h==='rot'){const c={x:U.x+U.w/2,y:U.y+U.h/2};action={type:'rotate',origs:sels.map(clone),c,a0:Math.atan2(p.y-c.y,p.x-c.x),moved:false};return;}
    const hd=HANDLES.find(h=>h[0]===ds.h);
    action={type:'resize',origs:sels.map(clone),box:U,fx:hd[1],fy:hd[2],moved:false};return;
  }
  const g=t.closest&&t.closest('[data-id]');
  if(g){
    const id=+g.dataset.id;
    if(multi){
      const ids=expandGroup(id),has=selIds.includes(id);
      setSel(has?selIds.filter(i=>!ids.includes(i)):[...new Set([...selIds,...ids])]);return;
    }
    if(!selIds.includes(id)||(selIds.length===1&&expandGroup(id).length>1))setSel(expandGroup(id));
    action={type:'move',origs:getSels().map(clone),sx:p.x,sy:p.y,moved:false};smartPrep(action);return;
  }
  if(sels.length&&curBox&&!multi&&tool!=='marquee'){ // সিলেক্ট করা বক্সের ভেতরে ধরে টানলেও মুভ হবে
    const m=10/view.z;
    if(p.x>=curBox.x-m&&p.x<=curBox.x+curBox.w+m&&p.y>=curBox.y-m&&p.y<=curBox.y+curBox.h+m){
      action={type:'move',origs:sels.map(clone),sx:p.x,sy:p.y,moved:false};smartPrep(action);return;
    }
  }
  if(tool==='marquee'||multi){
    action={type:'marquee',sx:p.x,sy:p.y,rect:{x:p.x,y:p.y,w:0,h:0},add:multi,base:selIds.slice(),moved:false};return;
  }
  if(selIds.length||abSel){abSel=false;setSel([]);}
  panStart(e);
}
function rotDown(e,p,t){
  const g=t.closest&&t.closest('[data-id]');
  if(g&&!selIds.includes(+g.dataset.id)){setSel(expandGroup(+g.dataset.id));return;}
  const sels=getSels();
  if(!sels.length){panStart(e);return;}
  const U=unionBox(sels);if(!U){panStart(e);return;}
  const c={x:U.x+U.w/2,y:U.y+U.h/2};
  action={type:'rotate',origs:sels.map(clone),c,a0:Math.atan2(p.y-c.y,p.x-c.x),moved:false};
}
function anchorDown(e,p,t,ds){
  const s=getSel();
  if(ds.k&&s&&s.type==='path'){
    const n=+ds.n;
    if(tool==='delanchor'){deleteNode(s,n);return;}
    if(tool==='convert'){toggleNode(s,n);return;}
    nodeSel=n;action={type:'node',n,k:ds.k,orig:clone(s),sx:p.x,sy:p.y,moved:false};renderOverlay();updateBars();return;
  }
  if(tool==='node'&&s&&s.type==='path'&&s.nodes&&s.nodes.length>=2){
    const h=segHit(s.nodes,s.closed,p,12/view.z);
    if(h){action={type:'bend',target:'shape',id:s.id,hit:h,orig:clone(s),sx:p.x,sy:p.y,moved:false};return;}
  }
  const g=t.closest&&t.closest('[data-id]');
  if(g){
    const id=+g.dataset.id,sh=byId(id);
    if(!(selIds.length===1&&selIds[0]===id)){selIds=[id];nodeSel=null;toPath(sh);render();renderProps();updateBars();}
    const s2=getSel();
    if(tool==='addanchor'&&s2&&s2.type==='path')addAnchorAt(s2,p);
    return;
  }
  nodeSel=null;updateBars();panStart(e);
}
function textDown(p,t){
  const g=t.closest&&t.closest('[data-id]');
  if(g){const sh=byId(+g.dataset.id);if(sh&&sh.type==='text'){setSel([sh.id]);setTimeout(()=>{const i=$('p-text');if(i){i.focus();i.select();}},50);return;}}
  const s=base('text',{x:snap(p.x),y:snap(p.y),text:'Text',size:cur.tsize||80,font:cur.font});
  s.sw=0;s.fillOn=true;s.grad=cur.grad;
  doc.shapes.push(s);selIds=[s.id];tool='select';commit();
  renderTools();render();renderProps();updateBars();
  setTimeout(()=>{const i=$('p-text');if(i){i.focus();i.select();}},50);
}
function touchDown(e,p,t){
  const s=getSel();
  if(s&&s.type==='text'&&!s.m){
    const hit=ttChars(s).find(c=>p.x>=c.x-2&&p.x<=c.x+c.w+2&&p.y>=c.y&&p.y<=c.y+c.h);
    if(hit){
      ttIdx=hit.idx;s.cs=s.cs||{};
      action={type:'tt',id:s.id,idx:ttIdx,orig:s.cs[ttIdx]?{...s.cs[ttIdx]}:{},sx:p.x,sy:p.y,moved:false};
      renderOverlay();renderProps();return;
    }
  }
  const g=t.closest&&t.closest('[data-id]');
  if(g){const sh=byId(+g.dataset.id);if(sh&&sh.type==='text'){setSel([sh.id]);return;}}
  panStart(e);
}

svg.addEventListener('pointermove',e=>{
  if(!ptrs.has(e.pointerId))return;
  ptrs.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(pinch&&ptrs.size>=2){
    const v=[...ptrs.values()],r=rectOf();
    const d=Math.hypot(v[0].x-v[1].x,v[0].y-v[1].y),mx=(v[0].x+v[1].x)/2,my=(v[0].y+v[1].y)/2;
    const z=Math.max(.05,Math.min(20,pinch.v0.z*d/pinch.d0));
    autoFit=false;view.z=z;view.x=mx-r.left-pinch.wx*z;view.y=my-r.top-pinch.wy*z;
    applyView();return;
  }
  if(!action)return;
  onMove(e);
});
function onMove(e){
  const a=action,p=toWorld(e);
  if(a.cm){a.cm(a,p,e);return;}
  switch(a.type){
    case 'pan':view.x=a.v0.x+(e.clientX-a.sx);view.y=a.v0.y+(e.clientY-a.sy);applyView();break;
    case 'pen':penMove(p);break;
    case 'crop':{
      if(!crop)break;
      const dx=p.x-a.sx,dy=p.y-a.sy,k=a.k,r={...a.r0};
      if(k==='mv'){r.x+=dx;r.y+=dy;}
      else{
        if(k.includes('w')){r.x+=dx;r.w-=dx;}
        if(k.includes('e')){r.w+=dx;}
        if(k.includes('n')){r.y+=dy;r.h-=dy;}
        if(k==='s'||k==='sw'||k==='se'){r.h+=dy;}
        if(r.w<10){if(k.includes('w'))r.x=a.r0.x+a.r0.w-10;r.w=10;}
        if(r.h<10){if(k.includes('n'))r.y=a.r0.y+a.r0.h-10;r.h=10;}
      }
      crop.r=r;renderOverlay();break;
    }
    case 'bend':{
      const dx=p.x-a.sx,dy=p.y-a.sy;
      if(!a.moved&&Math.hypot(dx,dy)*view.z<5)break;
      a.moved=true;
      if(a.target==='pen'){if(!pen)break;pen.nodes=bendNodes(a.orig,a.hit,dx,dy);renderOverlay();}
      else{const i=doc.shapes.findIndex(s=>s.id===a.id);if(i<0)break;const s=clone(a.orig);s.nodes=bendNodes(a.orig.nodes,a.hit,dx,dy);doc.shapes[i]=s;render();}
      break;
    }
    case 'penclose':{
      if(!pen)break;
      const dx=p.x-a.sx,dy=p.y-a.sy;
      if(!a.moved&&Math.hypot(dx,dy)*view.z<14)break;
      a.moved=true;
      const nodes=clone(a.orig),n0=nodes[0];
      n0.ix=n0.x-dx;n0.iy=n0.y-dy;n0.smooth=false; // only the closing side curves; the start handle stays as it was
      pen.nodes=nodes;pen.closed=true;pen.sel=0;renderOverlay();break;
    }
    case 'penedit':{
      if(!pen)break;
      const dx=p.x-a.sx,dy=p.y-a.sy;
      if(!a.moved&&Math.hypot(dx,dy)*view.z<4)break;
      a.moved=true;
      const nodes=clone(a.orig),n=nodes[a.i],o=a.orig[a.i];
      if(a.k==='a'){n.x=o.x+dx;n.y=o.y+dy;n.ix=o.ix+dx;n.iy=o.iy+dy;n.ox=o.ox+dx;n.oy=o.oy+dy;
        if(o.vp){n.vp={};for(const s in o.vp)n.vp[s]=[o.vp[s][0]+dx,o.vp[s][1]+dy];}}
      else{const bx=o.vp&&o.vp[a.k]?o.vp[a.k][0]:o[a.k+'x'],by=o.vp&&o.vp[a.k]?o.vp[a.k][1]:o[a.k+'y'];
        n[a.k+'x']=bx+dx;n[a.k+'y']=by+dy;
        if(n.vp){delete n.vp[a.k];if(!Object.keys(n.vp).length)delete n.vp;}}
      pen.nodes=nodes;renderOverlay();break;
    }
    case 'brush':brushMove(e,p);break;
    case 'sb':sbMove(p);break;
    case 'draw':{
      if(!a.moved&&Math.hypot(p.x-a.sx,p.y-a.sy)*view.z<6)break;
      a.moved=true;updateDraw(a.start,{x:snap(p.x),y:snap(p.y)});render();break;
    }
    case 'move':{
      let dx=p.x-a.sx,dy=p.y-a.sy;
      if(!a.moved&&Math.hypot(dx,dy)*view.z<5)break;
      a.moved=true;dx=snap(dx);dy=snap(dy);
      if(!snapOn&&a.cx)[dx,dy]=smartSnap(a,dx,dy);
      a.origs.forEach(o=>{const i=doc.shapes.findIndex(s=>s.id===o.id);const s=clone(o);moveS(s,dx,dy);doc.shapes[i]=s;});
      render();break;
    }
    case 'resize':{
      const b=a.box,{fx,fy}=a;
      const ax=b.x+b.w*(1-fx),ay=b.y+b.h*(1-fy),hx=b.x+b.w*fx,hy=b.y+b.h*fy;
      let sx=1,sy=1;
      const corner=(fx===0||fx===1)&&(fy===0||fy===1);
      if(corner){
        const vx=hx-ax,vy=hy-ay,l2=vx*vx+vy*vy;if(l2<1e-6)break;
        sx=sy=((p.x-ax)*vx+(p.y-ay)*vy)/l2;
      }else if(fx===.5){sy=b.h>0?(p.y-ay)/(hy-ay):1;}
      else{sx=b.w>0?(p.x-ax)/(hx-ax):1;}
      if(Math.abs(sx)<.02||Math.abs(sy)<.02)break;
      a.moved=true;
      const M=scaleAbout(ax,ay,sx,sy);
      a.origs.forEach(o=>{const i=doc.shapes.findIndex(s=>s.id===o.id);const s=clone(o);xformS(s,M);doc.shapes[i]=s;});
      render();break;
    }
    case 'rotate':{
      let deg=(Math.atan2(p.y-a.c.y,p.x-a.c.x)-a.a0)*180/Math.PI;
      if(snapOn)deg=Math.round(deg/15)*15;
      if(Math.abs(deg)<.3&&!a.moved)break;
      a.moved=true;
      const M=rotAbout(deg,a.c.x,a.c.y);
      a.origs.forEach(o=>{const i=doc.shapes.findIndex(s=>s.id===o.id);const s=clone(o);xformS(s,M);doc.shapes[i]=s;});
      showHint('Rotate: '+Math.round(deg)+'°',1200);
      render();break;
    }
    case 'node':{
      let dx=p.x-a.sx,dy=p.y-a.sy;
      if(!a.moved&&Math.hypot(dx,dy)*view.z<4)break;
      a.moved=true;dx=snap(dx);dy=snap(dy);
      const i=doc.shapes.findIndex(s=>s.id===a.orig.id);
      const s=clone(a.orig),n=s.nodes[a.n],o=a.orig.nodes[a.n];
      if(a.k==='a'){n.x=o.x+dx;n.y=o.y+dy;n.ix=o.ix+dx;n.iy=o.iy+dy;n.ox=o.ox+dx;n.oy=o.oy+dy;}
      else if(a.k==='i'){n.ix=o.ix+dx;n.iy=o.iy+dy;}
      else{n.ox=o.ox+dx;n.oy=o.oy+dy;}
      doc.shapes[i]=s;render();break;
    }
    case 'abmove':{
      const dx=p.x-a.sx,dy=p.y-a.sy;a.moved=true;
      doc.ax=snap(a.orig.ax+dx);doc.ay=snap(a.orig.ay+dy);render();break;
    }
    case 'abresize':{
      const dx=p.x-a.sx,dy=p.y-a.sy,o=a.orig,hd=HANDLES.find(h=>h[0]===a.k);
      let x1=o.ax,y1=o.ay,x2=o.ax+o.w,y2=o.ay+o.h;
      if(hd[1]===0)x1+=dx;if(hd[1]===1)x2+=dx;if(hd[2]===0)y1+=dy;if(hd[2]===1)y2+=dy;
      x1=snap(x1);x2=snap(x2);y1=snap(y1);y2=snap(y2);
      if(x2-x1<50||y2-y1<50)break;
      a.moved=true;doc.ax=x1;doc.ay=y1;doc.w=x2-x1;doc.h=y2-y1;render();break;
    }
    case 'marquee':{
      a.moved=true;
      a.rect={x:Math.min(a.sx,p.x),y:Math.min(a.sy,p.y),w:Math.abs(p.x-a.sx),h:Math.abs(p.y-a.sy)};
      renderOverlay();break;
    }
    case 'tt':{
      const dx=p.x-a.sx,dy=p.y-a.sy;
      if(!a.moved&&Math.hypot(dx,dy)*view.z<4)break;
      a.moved=true;
      const s=byId(a.id);if(!s)break;
      s.cs[a.idx]={...a.orig,dx:(a.orig.dx||0)+dx,dy:(a.orig.dy||0)+dy};
      render();break;
    }
  }
}
function finishMarquee(a){
  if(!a.moved){if(!a.add)setSel([]);return;}
  const r=a.rect;let ids=[];
  doc.shapes.forEach(s=>{
    if(!s.vis||s.lock)return;
    const b=bboxOf(s);if(!b)return;
    if(b.x<=r.x+r.w&&b.x+b.w>=r.x&&b.y<=r.y+r.h&&b.y+b.h>=r.y)ids.push(...expandGroup(s.id));
  });
  if(a.add)ids=[...a.base,...ids];
  setSel([...new Set(ids)]);
}
function up(e){
  if(!ptrs.has(e.pointerId))return;
  ptrs.delete(e.pointerId);
  guides=[];
  if(pinch){if(ptrs.size<2){pinch=null;render();}return;}
  if(!action)return;
  const a=action;
  if(a.cu){action=null;a.cu(a,toWorld(e));return;}
  if(a.type==='draw'){endDraw(toWorld(e));return;}
  action=null;
  switch(a.type){
    case 'pan':render();break;
    case 'pen':if(pen)pen.drag=false;renderOverlay();break;
    case 'penclose':{
      if(pen){pen.closed=true;pen.sel=0;
        if(!a.moved&&pen.nodes.length>=3){
          const n0=pen.nodes[0],L=pen.nodes[pen.nodes.length-1];
          const li=Math.hypot(n0.ix-n0.x,n0.iy-n0.y);
          if(li>.5){n0.ix=n0.x;n0.iy=n0.y;n0.smooth=false;}
        }
        if(!a.moved)toast('শেপ বন্ধ — টেনে কার্ভ করুন বা "Shape তৈরি করুন" চাপুন',2600);}
      action=null;updateBars();renderOverlay();break;
    }
    case 'crop':action=null;renderOverlay();break;
    case 'bend':{
      if(a.target==='pen'){
        if(!a.moved&&pen){penPlace(a.q);pen.drag=false;action=null;}
        renderOverlay();updateBars();
      }else{if(a.moved)commit();render();updateBars();}
      break;
    }
    case 'penedit':{
      if(pen&&!a.moved&&a.k==='a'&&a.was){
        const nd=pen.nodes[a.i];
        if(nd){
          const li=Math.hypot(nd.ix-nd.x,nd.iy-nd.y),lo=Math.hypot(nd.ox-nd.x,nd.oy-nd.y);
          if(li>.5&&lo>.5){nd.ox=nd.x;nd.oy=nd.y;nd.smooth=false;toast('হ্যান্ডেল সরানো হলো (কর্নার পয়েন্ট)',1500);}
          else if(nd.vp){delete nd.vp;toast('হ্যান্ডেল লুকানো হলো',1500);}
          else{ // show draggable handles on the missing side(s) WITHOUT changing the curve
            const N=pen.nodes,cl=!!pen.closed,pr=N[a.i-1]||(cl?N[N.length-1]:null),nx=N[a.i+1]||(cl?N[0]:null);
            let ux,uy,len;
            if(lo>.5){ux=(nd.ox-nd.x)/lo;uy=(nd.oy-nd.y)/lo;len=lo;}
            else if(li>.5){ux=(nd.x-nd.ix)/li;uy=(nd.y-nd.iy)/li;len=li;}
            else if(pr&&nx){const dx=nx.x-pr.x,dy=nx.y-pr.y;const l=Math.hypot(dx,dy)||1;ux=dx/l;uy=dy/l;len=l/6;}
            if(ux!==undefined){nd.vp={};
              if(!(li>.5))nd.vp.i=[nd.x-ux*len,nd.y-uy*len];
              if(!(lo>.5))nd.vp.o=[nd.x+ux*len,nd.y+uy*len];
              toast('দুই পাশে হ্যান্ডেল খোলা হলো',1500);}
          }
        }
      }
      renderOverlay();updateBars();break;
    }
    case 'brush':finishBrush(a);break;
    case 'marquee':finishMarquee(a);break;
    case 'sb':sbUp();break;
    default:
      if(a.moved)commit();
      render();
      if(tool==='position'||tool==='touch')renderProps();
      updateBars();
  }
}
svg.addEventListener('pointerup',up);
svg.addEventListener('pointercancel',e=>{if(ptrs.has(e.pointerId)){cancelAction();ptrs.delete(e.pointerId);pinch=null;}});
let wheelT=null;
svg.addEventListener('wheel',e=>{
  e.preventDefault();
  const r=rectOf(),wx=(e.clientX-r.left-view.x)/view.z,wy=(e.clientY-r.top-view.y)/view.z;
  const z=Math.max(.05,Math.min(20,view.z*Math.exp(-e.deltaY*.0015)));
  autoFit=false;view.z=z;view.x=e.clientX-r.left-wx*z;view.y=e.clientY-r.top-wy*z;
  applyView();clearTimeout(wheelT);wheelT=setTimeout(render,150);
},{passive:false});

;
/* ==== pro.js ==== */
/* ===== Illustra pro features: gradient editor, stroke/effects UI, project save/open, export, fit ===== */

/* ---------- gradient editor ---------- */
function ensureGs(s){
  if(!s.gs)s.gs={t:'linear',a:45,stops:[{o:0,c:s.fill},{o:1,c:s.fill2}]};
  return s.gs;
}
function gradEditor(s){
  const g=ensureGs(s);
  const css=g.stops.slice().sort((a,b)=>a.o-b.o).map(t=>`${t.c} ${Math.round(t.o*100)}%`).join(',');
  return `<div class="full gs">
   <div class="row"><label>Type</label><select data-gs="t"><option value="linear" ${g.t==='linear'?'selected':''}>Linear</option><option value="radial" ${g.t==='radial'?'selected':''}>Radial</option></select>
   ${g.t==='linear'?`<label>Angle</label><input type="range" data-gs="a" min="0" max="360" value="${g.a}"><span class="v">${Math.round(g.a)}°</span>`:''}</div>
   <div class="gbar" id="gs-bar" style="background:linear-gradient(90deg,${css});margin:6px 0"></div>
   ${g.stops.map((t,i)=>`<div class="row" style="margin-bottom:4px"><input type="color" data-gs="c" data-i="${i}" value="${t.c}"><input type="range" data-gs="o" data-i="${i}" min="0" max="100" value="${Math.round(t.o*100)}"><span class="v">${Math.round(t.o*100)}%</span>${g.stops.length>2?`<button class="mini" data-a="gs-del" data-i="${i}">✕</button>`:''}</div>`).join('')}
   <div class="acts"><button class="btn sm" data-a="gs-add">＋ Stop</button><button class="btn sm" data-a="gs-rev">⇄ Reverse</button></div></div>`;
}
function gsTargets(){return getSels().filter(x=>x.type!=='image'&&x.type!=='line');}
function gsSync(src){
  gsTargets().forEach(x=>{if(x!==src){x.gs=clone(src.gs);x.grad=true;}});
  gsTargets().forEach(x=>{const st=x.gs.stops.slice().sort((a,b)=>a.o-b.o);x.fill=st[0].c;x.fill2=st[st.length-1].c;});
}
function gsInput(t){
  const s=getSel();if(!s)return;const g=ensureGs(s),k=t.dataset.gs,i=+t.dataset.i;
  if(k==='t')g.t=t.value;
  else if(k==='a'){g.a=parseFloat(t.value);const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=Math.round(g.a)+'°';}
  else if(k==='c')g.stops[i].c=t.value;
  else if(k==='o'){g.stops[i].o=parseFloat(t.value)/100;const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=t.value+'%';}
  gsSync(s);
  const bar=$('gs-bar');if(bar)bar.style.background='linear-gradient(90deg,'+g.stops.slice().sort((a,b)=>a.o-b.o).map(x=>x.c+' '+Math.round(x.o*100)+'%').join(',')+')';
  render();
}
function gsAction(a,el){
  const s=getSel();if(!s)return;const g=ensureGs(s);
  if(a==='gs-add'){
    const st=g.stops.slice().sort((p,q)=>p.o-q.o);let bi=0,bd=0;
    for(let i=0;i<st.length-1;i++){const d=st[i+1].o-st[i].o;if(d>bd){bd=d;bi=i;}}
    g.stops.push({o:(st[bi].o+st[bi+1].o)/2,c:st[bi].c});
  }else if(a==='gs-del'){if(g.stops.length>2)g.stops.splice(+el.dataset.i,1);}
  else if(a==='gs-rev'){g.stops.forEach(t=>t.o=1-t.o);}
  gsSync(s);commit();render();renderProps();
}

/* ---------- stroke style + effects ---------- */
function strokeFx(s,onlyImg){
  const sel=(k,lab,opts,val)=>`<div class="row"><label>${lab}</label><select data-k="${k}">${opts.map(([v,l])=>`<option value="${v}" ${val===v?'selected':''}>${l}</option>`).join('')}</select></div>`;
  let h='';
  const SL=getSels(),has=t=>SL.some(x=>t.includes(x.type)),onlyTxt=SL.length&&SL.every(x=>x.type==='text');
  if(!onlyImg&&!onlyTxt)h+=`<div class="sec">Stroke style</div>`
    +sel('dash','Dash',[['solid','Solid'],['dash','Dashed'],['dot','Dotted']],s.dash||'solid')
    +((has(['line','path'])||!SL.length)?sel('cap','Cap',[['round','Round'],['butt','Butt'],['square','Square']],s.cap||'round'):'')
    +((has(['rect','poly','path'])||!SL.length)?sel('join','Corner',[['round','Round'],['miter','Sharp'],['bevel','Bevel']],s.join||'round'):'');
  h+=`<div class="sec">Effects</div>`+rng('Blur','bl',0,60,1,s.bl||0)
    +`<div class="row"><input type="checkbox" data-k="shOn" ${s.shOn?'checked':''}><label>Shadow</label></div>`+col('','shc',s.shc||'#000000')
    +(s.shOn?rng('X','shx',-100,100,1,s.shx??8)+rng('Y','shy',-100,100,1,s.shy??8)+rng('Blur','shb',0,100,1,s.shb??12)+rng('Alpha','sho',0,1,.01,s.sho??.5,v=>Math.round(v*100)):'')
    +sel('bm','Blend',[['normal','Normal'],['multiply','Multiply'],['screen','Screen'],['overlay','Overlay'],['darken','Darken'],['lighten','Lighten'],['difference','Difference'],['color-dodge','Dodge'],['color-burn','Burn'],['soft-light','Soft light'],['hard-light','Hard light']],s.bm||'normal');
  return h;
}

/* ---------- downloads ---------- */
let rootDir=null;
async function saveFile(blob,name,kind){ // kind: 'pic' | 'proj' → separate folders (Illustra/Pictures, Illustra/Projects) where the browser allows it
  const sub=kind==='proj'?'Projects':'Pictures';
  if(window.showDirectoryPicker&&rootDir!==false){
    try{
      if(!rootDir)rootDir=await window.showDirectoryPicker({mode:'readwrite'});
      const d=await(await rootDir.getDirectoryHandle('Illustra',{create:true})).getDirectoryHandle(sub,{create:true});
      const fh=await d.getFileHandle(name,{create:true}),w=await fh.createWritable();await w.write(blob);await w.close();
      toast('সেভ হয়েছে: Illustra/'+sub+'/'+name,3200);return;
    }catch(e){rootDir=(e&&e.name==='AbortError')?false:null;}
  }
  downloadBlob(blob,'Illustra-'+sub+'_'+name);
}
function downloadBlob(blob,name){
  const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download=name;
  document.body.appendChild(a);a.click();
  setTimeout(()=>{URL.revokeObjectURL(a.href);a.remove();},4000);
}
const projName=()=>(doc.name||'illustra').replace(/[^\w\-\u0980-\u09FF ]/g,'').trim()||'illustra';

/* ---------- project save / open ---------- */
function fileSheet(){
  if(pen)finishPen();layersOpen=false;
  sheet.innerHTML=`<h3>Project <button class="mini" id="m-close">✕</button></h3>
   <div class="row" style="margin-bottom:10px"><label>Name</label><input type="text" id="f-name" value="${esc(doc.name||'')}" placeholder="Untitled" maxlength="40"></div>
   <div class="acts" style="margin-bottom:10px">
     <button class="btn pri" id="f-save">💾 Save (.illustra)</button>
     <label class="btn filebtn">📂 Open<input type="file" id="f-open" accept="*/*"></label>
     <button class="btn" id="f-new">＋ New</button>
   </div>
   <p class="muted">কাজ নিজে থেকেই এই ব্রাউজারে অটোসেভ হয়। ফোনে ফাইল হিসেবে রাখতে "Save" চাপুন। পরে "Open" দিয়ে ফেরত আনুন।</p>`;
  modal.classList.add('show');
}
function saveProject(){
  const data=JSON.stringify({app:'illustra',v:2,doc,assets,assetN});
  saveFile(new Blob([data],{type:'application/json'}),projName()+'.illustra','proj');
  toast('প্রজেক্ট সেভ হচ্ছে…',1800);
}
async function openProject(file){
  try{
    const o=JSON.parse(await file.text());
    if(!o||!o.doc||!Array.isArray(o.doc.shapes))throw 0;
    doc=Object.assign({w:1080,h:1080,ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:true,gnext:1,next:1,fonts:[]},o.doc);
    assets=o.assets||{};assetN=o.assetN||1;Object.keys(urlCache).forEach(k=>delete urlCache[k]);
    for(const f of (doc.fonts||[]))await registerFont(f.name,f.aid);
    doc.ax=0;doc.ay=0;selIds=[];hist=[];hi=-1;commit();closeModal();fitView();fullRender();
    toast('প্রজেক্ট খোলা হয়েছে',2000);
  }catch(e){toast('এটি Illustra প্রজেক্ট ফাইল নয়',3000);}
}
function newProject(){
  doc={w:1080,h:1080,ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:true,shapes:[],next:1,gnext:1,fonts:[]};
  assets={};assetN=1;Object.keys(urlCache).forEach(k=>delete urlCache[k]);selIds=[];hist=[];hi=-1;commit();closeModal();fitView();fullRender();
}
$('b-file').onclick=()=>exportSheet();
let newArmed=false;
sheet.addEventListener('click',e=>{
  const t=e.target;
  if(t.id==='f-save'){const n=$('f-name');if(n){doc.name=n.value.trim();commit();}saveProject();}
  else if(t.id==='f-new'){
    if(!newArmed){newArmed=true;t.textContent='⚠ নিশ্চিত? আবার চাপুন';t.classList.add('red');setTimeout(()=>{newArmed=false;if(t.isConnected){t.textContent='＋ New';t.classList.remove('red');}},3500);}
    else{newArmed=false;newProject();}
  }
});
sheet.addEventListener('change',e=>{
  const t=e.target;
  if(t.id==='f-open'&&t.files&&t.files[0]){const f=t.files[0];t.value='';openProject(f);}
  else if(t.id==='f-name'){doc.name=t.value.trim();commit();}
});

/* ---------- export ---------- */
const exo={fmt:'png',scale:1,transparent:false};
function exSize(){
  let sc=exo.scale;const mx=Math.max(doc.w,doc.h)*sc;if(mx>8000)sc=8000/Math.max(doc.w,doc.h);
  return {sc,w:Math.round(doc.w*sc),h:Math.round(doc.h*sc)};
}
function exportSheet(){
  if(pen)finishPen();layersOpen=false;
  const z=exSize();
  sheet.innerHTML=`<h3>Export <button class="mini" id="m-close">✕</button></h3>
   <div class="prev" id="x-prev"><span class="muted">প্রিভিউ তৈরি হচ্ছে…</span></div>
   <div class="xfm">${[['jpg','JPG'],['png','PNG'],['pdf','PDF'],['svg','SVG']].map(([v,l])=>`<button class="xf${exo.fmt===v?' on':''}" data-xf="${v}">${l}</button>`).join('')}</div>
   <div class="row" style="margin-bottom:8px" ${exo.fmt==='svg'?'hidden':''}><label>Scale</label><select id="x-scale">${[.5,1,2,3,4].map(v=>`<option value="${v}" ${exo.scale===v?'selected':''}>${v}×</option>`).join('')}</select><span class="muted" id="x-dim">${z.w} × ${z.h}px</span></div>
   <div class="row" style="margin-bottom:8px" ${(exo.fmt==='png'||exo.fmt==='svg')?'':'hidden'}><input type="checkbox" id="x-trans" ${exo.transparent?'checked':''}><label>Transparent background</label></div>
   <div class="row" style="margin-bottom:8px" ${(exo.fmt==='pdf'&&doc.pages&&doc.pages.length>1)?'':'hidden'}><input type="checkbox" id="x-all" ${exo.all?'checked':''}><label>সব পেজ (এক PDF-এ)</label></div>
   <div class="acts"><button class="btn" id="x-dl">⤓ Download file</button><button class="btn" id="x-copy">Copy SVG</button></div>
   <button class="btn pri xbig" id="x-photos">🖼 Save to photos</button>
   <button class="btn xbig" id="f-save">💾 Save as project</button>
   <div class="row" style="margin:8px 0"><label>Name</label><input type="text" id="f-name" value="${esc(doc.name||'')}" placeholder="Untitled" maxlength="40"></div>
   <textarea class="code" id="x-svg" readonly style="display:none"></textarea>
   <p class="muted" style="margin-top:8px">Save to photos: ফোনে শেয়ার মেনু খুলবে (Save image / Gallery)। না খুললে ফাইল ডাউনলোড হবে। PDF এখন ছবি-ভিত্তিক; vector লাগলে SVG নিন।</p>`;
  $('x-svg').value=buildSVG({transparent:exo.transparent});
  modal.classList.add('show');
  exPreview();
}
function svgToCanvas(sc,solid,transparent){
  return new Promise((res,rej)=>{
    const code=buildSVG({transparent,solid});
    const url=URL.createObjectURL(new Blob([code],{type:'image/svg+xml'}));
    const img=new Image();
    img.onload=()=>{
      try{const c=document.createElement('canvas');c.width=Math.max(1,Math.round(doc.w*sc));c.height=Math.max(1,Math.round(doc.h*sc));
        const x=c.getContext('2d');x.drawImage(img,0,0,c.width,c.height);URL.revokeObjectURL(url);res(c);}catch(err){URL.revokeObjectURL(url);rej(err);}
    };
    img.onerror=()=>{URL.revokeObjectURL(url);rej(new Error('render'));};
    img.src=url;
  });
}
async function exPreview(){
  try{
    const c=await svgToCanvas(Math.min(1,600/Math.max(doc.w,doc.h)),exo.fmt==='jpg'||exo.fmt==='pdf',exo.transparent&&exo.fmt==='png');
    const pv=$('x-prev');if(pv){pv.innerHTML='';const im=new Image();im.src=c.toDataURL('image/png');pv.appendChild(im);}
  }catch(e){const pv=$('x-prev');if(pv)pv.innerHTML='<span class="muted">প্রিভিউ সম্ভব হয়নি।</span>';}
}
function makePDF(jpg,wpx,hpx,W,H){return makePDFn([{jpg,wpx,hpx,W,H}]);}
function makePDFn(pgs){
  const enc=new TextEncoder(),parts=[],offs=[];let off=0;
  const push=b=>{const u=typeof b==='string'?enc.encode(b):b;parts.push(u);off+=u.length;};
  const obj=(n,body)=>{offs[n]=off;push(`${n} 0 obj\n${body}\nendobj\n`);};
  push('%PDF-1.4\n');
  obj(1,'<< /Type /Catalog /Pages 2 0 R >>');
  obj(2,`<< /Type /Pages /Kids [${pgs.map((_,i)=>`${3+i*3} 0 R`).join(' ')}] /Count ${pgs.length} >>`);
  pgs.forEach((p,i)=>{
    const n=3+i*3,cs=`q ${p.W} 0 0 ${p.H} 0 0 cm /Im0 Do Q`;
    obj(n,`<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ${p.W} ${p.H}] /Resources << /XObject << /Im0 ${n+2} 0 R >> >> /Contents ${n+1} 0 R >>`);
    obj(n+1,`<< /Length ${cs.length} >>\nstream\n${cs}\nendstream`);
    offs[n+2]=off;push(`${n+2} 0 obj\n<< /Type /XObject /Subtype /Image /Width ${p.wpx} /Height ${p.hpx} /ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length ${p.jpg.length} >>\nstream\n`);push(p.jpg);push('\nendstream\nendobj\n');
  });
  const N=2+pgs.length*3,xr=off;let x=`xref\n0 ${N+1}\n0000000000 65535 f \n`;for(let i=1;i<=N;i++)x+=String(offs[i]).padStart(10,'0')+' 00000 n \n';
  push(x+`trailer\n<< /Size ${N+1} /Root 1 0 R >>\nstartxref\n${xr}\n%%EOF`);
  return new Blob(parts,{type:'application/pdf'});
}
async function pageCanvas(i,sc){
  if(!doc.pages||i===doc.pg)return svgToCanvas(sc,true,false);
  const keep={w:doc.w,h:doc.h,bg:doc.bg,bgOn:doc.bgOn,shapes:doc.shapes},p=doc.pages[i];
  doc.w=p.w;doc.h=p.h;doc.bg=p.bg;doc.bgOn=p.bgOn;doc.shapes=p.shapes;
  try{return await svgToCanvas(sc,true,false);}finally{Object.assign(doc,keep);}
}
function toPhotos(b,n){
  try{const file=new File([b],n,{type:b.type});
    if(navigator.canShare&&navigator.canShare({files:[file]})){navigator.share({files:[file],title:n}).catch(()=>{});return;}}catch(e){}
  saveFile(b,n,'pic');
}
async function doExport(mode){
  const name=projName(),photos=mode==='photos',f=(photos&&(exo.fmt==='pdf'||exo.fmt==='svg'))?'png':exo.fmt;
  const dl=photos?toPhotos:(b,n)=>saveFile(b,n,'pic');
  try{
    if(f==='svg'){dl(new Blob([buildSVG({transparent:exo.transparent})],{type:'image/svg+xml'}),name+'.svg');return;}
    const z=exSize();toast('তৈরি হচ্ছে…',1500);
    if(f==='png'){const c=await svgToCanvas(z.sc,false,exo.transparent);c.toBlob(b=>dl(b,name+'.png'),'image/png');}
    else if(f==='jpg'){const c=await svgToCanvas(z.sc,true,false);c.toBlob(b=>dl(b,name+'.jpg'),'image/jpeg',.93);}
    else{
      const idxs=(exo.all&&doc.pages&&doc.pages.length>1)?doc.pages.map((_,i)=>i):[doc.pg||0],pgs=[];
      if(doc.pages)pgSave();
      for(const i of idxs){
        const c=await pageCanvas(i,z.sc);
        const b64=c.toDataURL('image/jpeg',.93).split(',')[1],bin=atob(b64),u=new Uint8Array(bin.length);for(let k=0;k<bin.length;k++)u[k]=bin.charCodeAt(k);
        const pw=doc.pages?doc.pages[i].w:doc.w,ph=doc.pages?doc.pages[i].h:doc.h;
        pgs.push({jpg:u,wpx:c.width,hpx:c.height,W:Math.round(pw*.75),H:Math.round(ph*.75)});
      }
      if(doc.pages)pgLoad(doc.pg);
      dl(makePDFn(pgs),name+(pgs.length>1?'-pages':'')+'.pdf');
    }
  }catch(e){toast('এক্সপোর্ট ব্যর্থ — SVG চেষ্টা করুন',3000);}
}
$('b-export').onclick=exportSheet;
sheet.addEventListener('click',e=>{
  const t=e.target;
  if(t.id==='x-dl')doExport('file');
  else if(t.id==='x-photos')doExport('photos');
  else if(t.dataset&&t.dataset.xf){exo.fmt=t.dataset.xf;exportSheet();}
});
sheet.addEventListener('change',e=>{
  const t=e.target;
  if(t.id==='x-fmt'){exo.fmt=t.value;exportSheet();}
  else if(t.id==='x-scale'){exo.scale=parseFloat(t.value);const z=exSize();const d=$('x-dim');if(d)d.textContent=z.w+' × '+z.h+'px';}
  else if(t.id==='x-all'){exo.all=t.checked;}
  else if(t.id==='x-trans'){exo.transparent=t.checked;$('x-svg').value=buildSVG({transparent:exo.transparent});exPreview();}
});

/* ---------- double-tap empty canvas = fit artboard ---------- */
(function(){
  let last=null,down=null;
  svg.addEventListener('pointerdown',e=>{down={x:e.clientX,y:e.clientY,t:Date.now()};},true);
  svg.addEventListener('pointerup',e=>{
    if(!down||(tool!=='select'&&tool!=='marquee'))return;
    const mv=Math.hypot(e.clientX-down.x,e.clientY-down.y),now=Date.now();
    if(mv<10&&now-down.t<300&&!(e.target.closest&&e.target.closest('[data-id],[data-h]'))){
      if(last&&now-last.t<350&&Math.hypot(e.clientX-last.x,e.clientY-last.y)<30){fitView();render();last=null;}
      else last={x:e.clientX,y:e.clientY,t:now};
    }else last=null;
  },true);
})();

;
/* ==== pro2.js ==== */
/* ===== Illustra pro features 2: clip mask, swatches, patterns, outline stroke, typography, pages ===== */

/* ---------- swatches ---------- */
const DEF_SW=['#000000','#ffffff','#e74c3c','#e67e22','#f1c40f','#2ecc71','#1abc9c','#3498db','#6c5ce7','#e84393'];
function swList(){return doc.swatches||(doc.swatches=DEF_SW.slice());}
function swatchUI(){
  const L=swList(),tgt=opt.swT||'fill';
  return `<div class="sec">Swatches</div>
  <div class="full" style="display:flex;flex-wrap:wrap;gap:6px;align-items:center">
   ${L.map((c,i)=>`<button class="keyswatch" style="background:${c};padding:0;cursor:pointer" data-a="sw-use" data-i="${i}" aria-label="${c}"></button>`).join('')}
  </div>
  <div class="acts full">
   <button class="btn sm${tgt==='fill'?' on':''}" data-a="sw-t-fill">Fill-এ</button>
   <button class="btn sm${tgt==='stroke'?' on':''}" data-a="sw-t-stroke">Stroke-এ</button>
   <button class="btn sm${opt.swDel?' on':''}" data-a="sw-del">${opt.swDel?'মুছুন: চালু':'মুছুন'}</button>
   <button class="btn sm" data-a="sw-add">＋ বর্তমান ${tgt==='fill'?'Fill':'Stroke'} সেভ</button>
  </div>`;
}
/* ---------- pattern ---------- */
function patternUI(s){
  const P=s.pat||{t:'',c:'#ffffff',sz:20,a:0};
  return `<div class="full"><div class="row"><label>Pattern</label><select data-pat="t">${[['','None'],['stripes','Stripes'],['dots','Dots'],['grid','Grid'],['checker','Checker']].map(([v,l])=>`<option value="${v}" ${P.t===v?'selected':''}>${l}</option>`).join('')}</select></div>
   ${P.t?`<div class="row" style="margin-top:4px"><label>রং</label><input type="color" data-pat="c" value="${P.c||'#ffffff'}"><label>Size</label><input type="range" data-pat="sz" min="6" max="120" value="${P.sz||20}"><span class="v">${P.sz||20}</span></div>
   <div class="row"><label>Angle</label><input type="range" data-pat="a" min="0" max="180" value="${P.a||0}"><span class="v">${P.a||0}°</span></div>`:''}</div>`;
}
function patInput(t){
  const k=t.dataset.pat,v=(k==='t'||k==='c')?t.value:parseFloat(t.value);
  getSels().forEach(s=>{
    if(s.type==='image'||s.type==='line')return;
    s.pat=Object.assign({t:'',c:'#ffffff',sz:20,a:0},s.pat||{});s.pat[k]=v;
    if(k==='t'&&v){s.fillOn=true;s.grad=false;}
  });
  if(k==='sz'||k==='a'){const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=v+(k==='a'?'°':'');}
  render();
}
/* ---------- typography ---------- */
function typoUI(s){
  const sel=(k,lab,opts,val)=>`<div class="row"><label>${lab}</label><select data-k="${k}">${opts.map(([v,l])=>`<option value="${v}" ${val===v?'selected':''}>${l}</option>`).join('')}</select></div>`;
  return sel('fw','Weight',[['100','Thin'],['200','Extra light'],['300','Light'],['normal','Regular'],['500','Medium'],['600','Semi bold'],['bold','Bold'],['800','Extra bold'],['900','Black']],s.fw||'normal')
   +`<div class="row"><input type="checkbox" data-k="fi" ${s.fi?'checked':''}><label>Italic</label></div>`
   +rng('Spacing','ls',-10,60,0.5,s.ls||0)+rng('Line gap','lh',.6,3,.05,s.lh||1.2,v=>Number(v).toFixed(2))
   +(s.tp?rng('Path start','tpo',0,100,1,s.tpo||0):'');
}

/* ---------- action router ---------- */
function proAction(a,el){
  switch(a){
    case 'sw-use':{
      const c=swList()[+el.dataset.i];if(!c)return true;
      if(opt.swDel){doc.swatches.splice(+el.dataset.i,1);commit();renderProps();return true;}
      const k=opt.swT||'fill',sels=getSels();
      if(sels.length){sels.forEach(s=>{if(s.type==='image')return;s[k]=c;if(k==='fill'){s.fillOn=true;s.grad=false;if(s.pat)s.pat.t='';}});commit();render();renderProps();}
      else{cur[k]=c;renderProps();}
      return true;}
    case 'sw-t-fill':opt.swT='fill';renderProps();return true;
    case 'sw-t-stroke':opt.swT='stroke';renderProps();return true;
    case 'sw-del':opt.swDel=!opt.swDel;renderProps();return true;
    case 'sw-add':{
      const k=opt.swT||'fill',o=getSel()||cur,c=o[k];
      if(c&&!swList().includes(c)){doc.swatches.push(c);commit();}renderProps();return true;}
    case 'clip':makeClip();return true;
    case 'unclip':releaseClip();return true;
    case 'outline':outlineStroke();return true;
  }
  return proAction3(a,el);
}

/* ---------- clipping mask ---------- */
function makeClip(){
  const sels=getSels();
  if(sels.length<2){toast('Mask-এর জন্য কমপক্ষে ২টি shape সিলেক্ট করুন',2600);return;}
  const order=doc.shapes.filter(s=>sels.includes(s)),mask=order[order.length-1],targets=order.slice(0,-1);
  if(!['rect','ellipse','poly','path'].includes(mask.type)){toast('সবচেয়ে উপরের shape-টি আকার (rect/ellipse/path) হতে হবে',3000);return;}
  const c=clone(mask);toPath(c);
  const clip={nodes:c.nodes,closed:true};if(c.more&&c.more.length)clip.more=c.more;
  const gid=doc.gnext++;
  targets.forEach(t=>{t.cp=clone(clip);t.gid=gid;});
  doc.shapes=doc.shapes.filter(s=>s!==mask);
  selIds=targets.map(t=>t.id);commit();fullRender();
  toast('Clipping mask তৈরি হয়েছে (গ্রুপ আকারে)',2400);
}
function releaseClip(){
  const sels=getSels().filter(s=>s.cp);if(!sels.length){toast('সিলেক্ট করা shape-এ mask নেই');return;}
  const cp=sels[0].cp;
  const m=base('path',{nodes:clone(cp.nodes),closed:true});if(cp.more)m.more=clone(cp.more);
  m.fillOn=false;m.stroke='#7c6cff';m.sw=2;m.name='Mask shape';
  sels.forEach(s=>delete s.cp);
  doc.shapes.push(m);selIds=sels.map(s=>s.id).concat(m.id);commit();fullRender();
  toast('Mask খোলা হয়েছে',2000);
}

/* ---------- outline stroke ---------- */
function flatNodes(nodes,closed){
  const pts=[],n=nodes.length,cnt=closed?n:n-1;
  for(let i=0;i<cnt;i++){
    const a=nodes[i],b=nodes[(i+1)%n],straight=a.ox===a.x&&a.oy===a.y&&b.ix===b.x&&b.iy===b.y;
    const steps=straight?1:24;
    for(let k=0;k<steps;k++){const t=k/steps,u=1-t;
      pts.push([u*u*u*a.x+3*u*u*t*a.ox+3*u*t*t*b.ix+t*t*t*b.x,u*u*u*a.y+3*u*u*t*a.oy+3*u*t*t*b.iy+t*t*t*b.y]);}
  }
  if(!closed&&n)pts.push([nodes[n-1].x,nodes[n-1].y]);
  return pts;
}
function offsetRing(pts,d){
  const n=pts.length,out=[];
  for(let i=0;i<n;i++){
    const p=pts[(i-1+n)%n],q=pts[i],r=pts[(i+1)%n];
    let a=[q[0]-p[0],q[1]-p[1]],b=[r[0]-q[0],r[1]-q[1]];
    const la=Math.hypot(...a)||1,lb=Math.hypot(...b)||1;a=[a[0]/la,a[1]/la];b=[b[0]/lb,b[1]/lb];
    const na=[-a[1],a[0]],nb=[-b[1],b[0]];let m=[na[0]+nb[0],na[1]+nb[1]];const lm=Math.hypot(...m)||1;m=[m[0]/lm,m[1]/lm];
    const k=Math.min(2.5,1/Math.max(.4,m[0]*na[0]+m[1]*na[1]));
    out.push([q[0]+m[0]*d*k,q[1]+m[1]*d*k]);
  }
  return out;
}
const ptsToNodes=pts=>pts.map(p=>({x:p[0],y:p[1],ix:p[0],iy:p[1],ox:p[0],oy:p[1],smooth:false}));
function outlineStroke(){
  const sels=getSels().filter(s=>s.sw>0&&['line','rect','ellipse','poly','path'].includes(s.type));
  if(!sels.length){toast('Stroke আছে এমন shape সিলেক্ট করুন',2600);return;}
  const made=[];
  if(window.__shapeLab){try{sels.slice().forEach(s=>{const ns=window.__shapeLab.outlineShape(s);if(ns){const hasFill=s.fillOn&&s.type!=='line';doc.shapes.splice(doc.shapes.indexOf(s)+1,0,ns);made.push(ns.id);if(hasFill)s.sw=0;else doc.shapes.splice(doc.shapes.indexOf(s),1);}});if(made.length){selIds=made;commit();fullRender();toast('Stroke → shape হয়েছে',2200);return;}}catch(e){}}
  sels.forEach(s=>{
    const c=clone(s);
    if(c.type==='line'){c.type='path';c.nodes=[{x:c.x1,y:c.y1,ix:c.x1,iy:c.y1,ox:c.x1,oy:c.y1},{x:c.x2,y:c.y2,ix:c.x2,iy:c.y2,ox:c.x2,oy:c.y2}];c.closed=false;}
    else toPath(c);
    const w=s.sw/2,subs=[{nodes:c.nodes,closed:c.closed},...(c.more||[])];
    const rings=[];
    subs.forEach(sb=>{
      const pts=flatNodes(sb.nodes,sb.closed);if(pts.length<2)return;
      if(sb.closed&&pts.length>=3){rings.push(ptsToNodes(offsetRing(pts,w)));rings.push(ptsToNodes(offsetRing(pts,-w)));}
      else{const poly=outlinePoly(pts,pts.map(()=>w));rings.push(ptsToNodes(poly));}
    });
    if(!rings.length)return;
    const ns=base('path',{nodes:rings[0],closed:true,more:rings.slice(1).map(r=>({nodes:r,closed:true}))});
    if(!ns.more.length)delete ns.more;
    ns.fill=s.stroke;ns.fillOn=true;ns.grad=false;ns.sw=0;ns.op=s.op;ns.name=s.name+' outline';
    ['bl','bm','shOn','shc','shx','shy','shb','sho'].forEach(k=>{if(s[k]!=null)ns[k]=s[k];});
    const i=doc.shapes.indexOf(s);
    doc.shapes.splice(i+1,0,ns);
    const hasFill=s.fillOn&&s.type!=='line';
    if(hasFill){s.sw=0;}else doc.shapes.splice(doc.shapes.indexOf(s),1);
    made.push(ns.id);
  });
  if(!made.length)return;
  selIds=made;commit();fullRender();toast('Stroke → shape হয়েছে',2200);
}

/* ---------- pages (multiple artboards) ---------- */
function pgInit(){if(!doc.pages){doc.pages=[{name:'Page 1',shapes:null}];doc.pg=0;}}
function pgSave(){
  pgInit();const p=doc.pages[doc.pg];
  p.w=doc.w;p.h=doc.h;p.bg=doc.bg;p.bgOn=doc.bgOn;p.shapes=doc.shapes;
}
function pgLoad(i){
  const p=doc.pages[i];doc.w=p.w;doc.h=p.h;doc.bg=p.bg;doc.bgOn=p.bgOn;doc.shapes=p.shapes;p.shapes=null;doc.pg=i;
}
function pgGo(i){
  pgInit();if(i===doc.pg||!doc.pages[i])return;
  if(pen)finishPen();
  pgSave();pgLoad(i);selIds=[];commit();fitView();fullRender();
}
function pgAdd(dup){
  pgInit();pgSave();
  const cur=doc.pages[doc.pg];
  const np={name:'Page '+(doc.pages.length+1),w:cur.w,h:cur.h,bg:cur.bg,bgOn:cur.bgOn,shapes:dup?clone(cur.shapes).map(s=>{s.id=doc.next++;return s;}):[]};
  doc.pages.push(np);
  // keep current page active data consistent (pgSave moved shapes into the entry; reload it)
  pgLoad(doc.pg);
  pgGo(doc.pages.length-1);
}
function pgDel(){
  pgInit();if(doc.pages.length<2){toast('কমপক্ষে ১টি পেজ থাকতে হবে');return;}
  const i=doc.pg;pgSave();
  doc.pages.splice(i,1);
  const j=Math.min(i,doc.pages.length-1);
  pgLoad(j);selIds=[];commit();fitView();fullRender();
}
function pagesUI(){
  pgInit();
  const L=doc.pages;
  return `<div class="sec" style="margin:0 0 4px">Pages (আর্টবোর্ড)</div>
  <div style="display:flex;gap:6px;flex-wrap:wrap;margin-bottom:6px">
   ${L.map((p,i)=>`<button class="btn sm${i===doc.pg?' on':''}" data-pg="go" data-i="${i}">${esc(p.name||('Page '+(i+1)))}</button>`).join('')}
   <button class="btn sm" data-pg="add">＋ নতুন</button><button class="btn sm" data-pg="dup">⧉ কপি</button>
  </div>
  <div class="row" style="margin-bottom:10px"><label>নাম</label><input type="text" id="pg-name" value="${esc(L[doc.pg].name||'')}" maxlength="24"><button class="btn sm red" data-pg="del">মুছুন</button></div>`;
}
sheet.addEventListener('click',e=>{
  const t=e.target,k=t.dataset&&t.dataset.pg;if(!k)return;
  if(k==='go')pgGo(+t.dataset.i);
  else if(k==='add')pgAdd(false);
  else if(k==='dup')pgAdd(true);
  else if(k==='del'){
    if(!t.dataset.armed){t.dataset.armed='1';t.textContent='নিশ্চিত?';setTimeout(()=>{if(t.isConnected){delete t.dataset.armed;t.textContent='মুছুন';}},3000);return;}
    pgDel();
  }
  if(layersOpen)renderLayers();
});
sheet.addEventListener('change',e=>{
  const t=e.target;
  if(t.id==='pg-name'){pgInit();doc.pages[doc.pg].name=t.value.trim()||('Page '+(doc.pg+1));commit();renderLayers();}
});

;
/* ==== pro3.js ==== */
/* ===== Illustra pro features 3: symbols, text on path, layer folders + drag reorder ===== */

/* ---------- matrix inverse ---------- */
function invM(M){
  const d=M[0]*M[3]-M[1]*M[2]||1e-9;
  const a=M[3]/d,b=-M[1]/d,c=-M[2]/d,dd=M[0]/d,e=-(a*M[4]+c*M[5]),f=-(b*M[4]+dd*M[5]);
  return [a,b,c,dd,e,f];
}

/* ---------- symbols ---------- */
let symEdit=null;
function symList(){return Object.values(doc.syms||{});}
function makeSymbol(){
  const sels=getSels().filter(s=>s.type!=='sym');
  if(!sels.length){toast('Symbol-এর জন্য shape সিলেক্ট করুন (Symbol নয়)',2600);return;}
  const set=new Set(sels),ordered=doc.shapes.filter(s=>set.has(s));
  doc.syms=doc.syms||{};doc.symN=(doc.symN||0)+1;
  const sid='s'+doc.symN,name='Symbol '+doc.symN;
  doc.syms[sid]={id:sid,name,shapes:ordered.map(s=>{const c=clone(s);delete c.gid;c.vis=true;c.lock=false;return c;})};
  const inst=base('sym',{sid,m:[1,0,0,1,0,0],name});
  const out=[];const top=ordered[ordered.length-1];
  doc.shapes.forEach(s=>{if(!set.has(s))out.push(s);else if(s===top)out.push(inst);});
  doc.shapes=out;selIds=[inst.id];commit();fullRender();
  toast('Symbol তৈরি হয়েছে — Layers থেকে আরও বসানো যায়',2800);
}
function placeSymbol(sid){
  const d=doc.syms&&doc.syms[sid];if(!d)return;
  const inst=base('sym',{sid,m:[1,0,0,1,0,0],name:d.name});
  doc.shapes.push(inst);render();
  const U=bboxOf(inst);
  if(U)moveS(inst,doc.ax+doc.w/2-(U.x+U.w/2),doc.ay+doc.h/2-(U.y+U.h/2));
  selIds=[inst.id];commit();fullRender();
}
function delSymbol(sid){
  const used=doc.shapes.some(s=>s.type==='sym'&&s.sid===sid);
  if(used){toast('এই Symbol কোথাও ব্যবহার হচ্ছে — আগে সেগুলো মুছুন বা Detach করুন',3200);return;}
  delete doc.syms[sid];commit();renderLayers();
}
function detachSym(inst,keepEdit){
  const d=doc.syms&&doc.syms[inst.sid];if(!d)return [];
  const gid=doc.gnext++,news=d.shapes.map(x=>{const c=clone(x);c.id=doc.next++;c.gid=gid;xformS(c,inst.m||I);return c;});
  const i=doc.shapes.indexOf(inst);
  doc.shapes.splice(i,1,...news);
  return news;
}
function detachSelected(){
  const insts=getSels().filter(s=>s.type==='sym');if(!insts.length)return;
  let all=[];insts.forEach(i=>{all=all.concat(detachSym(i));});
  selIds=all.map(s=>s.id);commit();fullRender();toast('Symbol খুলে shape হয়েছে',2000);
}
function editSymbol(){
  const inst=getSels().find(s=>s.type==='sym');if(!inst)return;
  const m=inst.m||I,sid=inst.sid,idx=doc.shapes.indexOf(inst);
  const news=detachSym(inst);
  symEdit={sid,m:m.slice(),minv:invM(m),ids:news.map(s=>s.id),idx};
  selIds=symEdit.ids.slice();fullRender();
  toast('Symbol এডিট করুন, শেষে ✓ আপডেট চাপুন',3000);
}
function symFinish(update){
  if(!symEdit)return;const E=symEdit;symEdit=null;
  const set=new Set(E.ids),cur_=doc.shapes.filter(s=>set.has(s.id));
  const d=doc.syms[E.sid];
  if(update&&d&&cur_.length){
    d.shapes=cur_.map(s=>{const c=clone(s);delete c.gid;xformS(c,E.minv);return c;});
  }
  const inst=base('sym',{sid:E.sid,m:E.m,name:d?d.name:'Symbol'});
  const at=cur_.length?doc.shapes.indexOf(cur_[cur_.length-1]):doc.shapes.length;
  doc.shapes=doc.shapes.filter(s=>!set.has(s.id));
  doc.shapes.splice(Math.min(at-cur_.length+1,doc.shapes.length),0,inst);
  selIds=[inst.id];commit();fullRender();
}
function symUI(){
  const L=symList();
  return `<div class="sec" style="margin:8px 0 4px">Symbols</div>`+(L.length?`<div style="display:flex;gap:6px;flex-wrap:wrap;margin-bottom:8px">${L.map(d=>`<span style="display:inline-flex;gap:2px"><button class="btn sm" data-sy="place" data-sid="${d.id}">◆ ${esc(d.name)} বসান</button><button class="btn sm red" data-sy="del" data-sid="${d.id}">✕</button></span>`).join('')}</div>`:`<p class="muted" style="margin:0 0 8px">কোনো Symbol নেই। shape সিলেক্ট করে "◆ Symbol বানান" চাপুন।</p>`);
}
$('sym-update').onclick=()=>symFinish(true);
$('sym-cancel').onclick=()=>symFinish(false);
sheet.addEventListener('click',e=>{
  const t=e.target,k=t.dataset&&t.dataset.sy;if(!k)return;
  if(k==='place'){placeSymbol(t.dataset.sid);closeModal();}
  else if(k==='del')delSymbol(t.dataset.sid);
});
(function(){
  const f=updateBars;
  window.updateBars=function(){f.apply(this,arguments);const b=$('symbar');if(b)b.classList.toggle('show',!!symEdit);};
})();

/* ---------- text on path ---------- */
function makeTextPath(){
  const sels=getSels(),T=sels.find(s=>s.type==='text'),P=sels.find(s=>['path','rect','ellipse','poly','line'].includes(s.type));
  if(!T||!P||sels.length!==2){toast('১টি লেখা + ১টি পাথ/shape সিলেক্ট করুন',2800);return;}
  if(P.type!=='path')toPath(P);
  T.tp=P.id;T.ta='start';delete T.m;
  commit();fullRender();toast('লেখা পাথের উপর বসেছে (পাথ সরালে লেখাও সরবে)',3000);
}
function releaseTextPath(){
  getSels().forEach(s=>{if(s.type==='text'&&s.tp){const P=byId(s.tp);if(P&&P.nodes){const n=P.nodes[0];s.x=n.x;s.y=n.y;}delete s.tp;delete s.tpo;}});
  commit();fullRender();
}

/* ---------- buttons + router ---------- */
function proBtns(sels){
  let h='';
  const nonSym=sels.filter(s=>s.type!=='sym');
  if(nonSym.length&&nonSym.length===sels.length)h+=btn('sym-make','◆ Symbol বানান');
  if(sels.some(s=>s.type==='sym'))h+=btn('sym-detach','Detach')+(sels.length===1?btn('sym-edit','✎ Symbol এডিট'):'');
  if(sels.length===2&&sels.some(s=>s.type==='text')&&sels.some(s=>['path','rect','ellipse','poly','line'].includes(s.type)))h+=btn('tp-make','Text on path');
  if(sels.some(s=>s.type==='text'&&s.tp))h+=btn('tp-release','Release path');
  return h;
}
function proAction3(a,el){
  switch(a){
    case 'sym-make':makeSymbol();return true;
    case 'sym-detach':detachSelected();return true;
    case 'sym-edit':editSymbol();return true;
    case 'tp-make':makeTextPath();return true;
    case 'tp-release':releaseTextPath();return true;
  }
  return false;
}

/* ---------- layer rows: folders + drag reorder ---------- */
const folded={};let grpRen=null;
function layerRow(s,inFolder){
  const nm=renId===s.id?`<input class="rn" type="text" value="${esc(s.name)}" style="flex:1;min-width:0;background:#12121a;color:#fff;border:1px solid #7c6cff;border-radius:8px;padding:6px">`:`<span class="nm" data-a="pick">${esc(s.name)}</span>`;
  return `<div class="layer${selIds.includes(s.id)?' sel':''}${inFolder?' in':''}" data-id="${s.id}">
    <span class="sw" style="background:${s.type==='line'?s.stroke:(s.type==='sym'?'#38e1d3':(s.fillOn?s.fill:'transparent'))}"></span>${nm}${s.er?'<span class="tag">erased</span>':''}${s.cp?'<span class="tag">mask</span>':''}${s.tp?'<span class="tag">path</span>':''}
    <div class="btns"><button class="mini dh" data-a="drag" aria-label="Drag">≡</button><button class="mini" data-a="ren">✎</button><button class="mini${s.vis?'':' off'}" data-a="vis">👁</button><button class="mini${s.lock?'':' off'}" data-a="lock">🔒</button><button class="mini del" data-a="del" aria-label="Delete">🗑</button></div>
  </div>`;
}
function layerRows(L){
  const seen=new Set();let out='';
  L.forEach(s=>{
    if(s.gid&&!seen.has(s.gid)){
      seen.add(s.gid);
      const mem=L.filter(x=>x.gid===s.gid),nm=(doc.gnames&&doc.gnames[s.gid])||('Group '+s.gid),av=mem.some(x=>x.vis),al=mem.every(x=>x.lock);
      const title=grpRen===s.gid?`<input class="rg" type="text" value="${esc(nm)}" style="flex:1;min-width:0;background:#12121a;color:#fff;border:1px solid #7c6cff;border-radius:8px;padding:6px">`:`<span class="nm" data-g="pick">📁 ${esc(nm)} <span class="muted">(${mem.length})</span></span>`;
      out+=`<div class="layer grp" data-gid="${s.gid}">${title}<div class="btns"><button class="mini" data-g="fold">${folded[s.gid]?'▸':'▾'}</button><button class="mini" data-g="ren">✎</button><button class="mini${av?'':' off'}" data-g="vis">👁</button><button class="mini${al?'':' off'}" data-g="lock">🔒</button></div></div>`;
    }
    if(s.gid&&folded[s.gid])return;
    out+=layerRow(s,!!s.gid);
  });
  return out;
}
sheet.addEventListener('click',e=>{
  const t=e.target,k=t.dataset&&t.dataset.g;if(!k)return;
  const row=t.closest('.layer.grp');if(!row)return;const gid=+row.dataset.gid;
  const mem=doc.shapes.filter(x=>x.gid===gid);
  if(k==='fold')folded[gid]=!folded[gid];
  else if(k==='ren'){grpRen=grpRen===gid?null:gid;renderLayers();setTimeout(()=>{const i=sheet.querySelector('.rg');if(i){i.focus();i.select();}},30);return;}
  else if(k==='vis'){const v=!mem.some(x=>x.vis);mem.forEach(x=>x.vis=v);if(!v)selIds=selIds.filter(i=>!mem.some(x=>x.id===i));commit();}
  else if(k==='lock'){const v=!mem.every(x=>x.lock);mem.forEach(x=>x.lock=v);commit();}
  else if(k==='pick')selIds=mem.filter(x=>x.vis).map(x=>x.id);
  fullRender();
});
sheet.addEventListener('change',e=>{
  const t=e.target;
  if(t.classList&&t.classList.contains('rg')){const row=t.closest('.layer.grp'),gid=row&&+row.dataset.gid;if(gid){doc.gnames=doc.gnames||{};doc.gnames[gid]=(t.value.trim()||('Group '+gid)).slice(0,30);grpRen=null;commit();renderLayers();}}
});
/* drag to reorder (live, smooth) */
(function(){
  let drag=null;
  const rowsOf=()=>[...sheet.querySelectorAll('.layer[data-id]')];
  function layout(){
    const d=drag,dy=d.y-d.y0+(sheet.scrollTop-d.sc0);
    d.row.style.transform=`translateY(${dy}px)`;
    const cy=d.c0+dy;let t=d.i;
    d.rects.forEach((r,k)=>{if(k===d.i)return;const m=r.top+r.height/2;if(k>d.i&&cy>m)t=k;else if(k<d.i&&cy<m&&k<t&&t===d.i)t=k;});
    // recompute target for upward moves
    t=d.i;d.rects.forEach((r,k)=>{const m=r.top+r.height/2;if(k>d.i&&cy>m)t=Math.max(t,k);if(k<d.i&&cy<m)t=Math.min(t,k);});
    d.t=t;
    d.rows.forEach((el,k)=>{if(k===d.i)return;let s=0;if(d.i<k&&k<=t)s=-d.h;else if(t<=k&&k<d.i)s=d.h;el.style.transform=s?`translateY(${s}px)`:'';});
  }
  function tick(){
    if(!drag)return;
    const r=sheet.getBoundingClientRect(),y=drag.y,z=46;
    let sp=0;if(y<r.top+z)sp=-Math.min(14,(r.top+z-y)/3);else if(y>r.bottom-z)sp=Math.min(14,(y-(r.bottom-z))/3);
    if(sp){sheet.scrollTop+=sp;layout();}
    drag.raf=requestAnimationFrame(tick);
  }
  sheet.addEventListener('pointerdown',e=>{
    const h=e.target.closest&&e.target.closest('.dh');if(!h)return;
    const row=h.closest('.layer[data-id]');if(!row)return;
    e.preventDefault();
    const rows=rowsOf(),rects=rows.map(r=>r.getBoundingClientRect()),i=rows.indexOf(row);
    drag={id:+row.dataset.id,row,rows,rects,i,t:i,y0:e.clientY,y:e.clientY,sc0:sheet.scrollTop,c0:rects[i].top+rects[i].height/2,h:rects[i].height+(parseFloat(getComputedStyle(row).marginBottom)||4)};
    rows.forEach(r=>{r.style.transition=r===row?'none':'transform .16s ease';r.style.willChange='transform';});
    row.style.zIndex=5;row.style.boxShadow='0 8px 22px rgba(0,0,0,.55)';row.style.opacity='.95';row.style.position='relative';
    try{h.setPointerCapture(e.pointerId);}catch(_){}
    drag.raf=requestAnimationFrame(tick);
  });
  sheet.addEventListener('pointermove',e=>{if(!drag)return;drag.y=e.clientY;layout();});
  const end=()=>{
    if(!drag)return;const d=drag;drag=null;cancelAnimationFrame(d.raf);
    if(d.t!==d.i){
      const L=doc.shapes,s=byId(d.id),tg=byId(+d.rows[d.t].dataset.id);
      if(s&&tg){
        const i=L.indexOf(s),j0=L.indexOf(tg),below=j0>i;
        L.splice(i,1);const j=L.indexOf(tg);L.splice(below?j+1:j,0,s);
        commit();
      }
    }
    fullRender();
  };
  sheet.addEventListener('pointerup',end);sheet.addEventListener('pointercancel',end);
})();

;
/* ==== pro4.js ==== */
/* ===== Illustra: artboard size with units + auto-fit ===== */
const UNITS={px:'px',in:'inch',cm:'cm',mm:'mm',pt:'pt'};
const SIZE_PRESETS=[
  ['Instagram Post','px',1080,1080,72],['Instagram Story','px',1080,1920,72],['YouTube Thumbnail','px',1280,720,72],
  ['Facebook Cover','px',820,312,72],['HD 1920×1080','px',1920,1080,72],
  ['A5','mm',148,210,300],['A4','mm',210,297,300],['A3','mm',297,420,300],['Letter','in',8.5,11,300],
  ['Business Card','in',3.5,2,300],['Poster 18×24','in',18,24,150]
];
const unitFactor=(u,dpi)=>u==='px'?1:u==='in'?dpi:u==='cm'?dpi/2.54:u==='mm'?dpi/25.4:dpi/72;
const fmtU=v=>String(Math.round(v*100)/100);
function sizeUI(){
  const u=doc.unit||'px',dpi=doc.dpi||300,f=unitFactor(u,dpi),dis=doc.abLock?'disabled':'';
  return `<div class="row" style="margin-bottom:8px"><label>Preset</label><select id="sz-pre" ${dis}><option value="">Custom…</option>${SIZE_PRESETS.map((p,i)=>`<option value="${i}">${p[0]} (${p[2]}×${p[3]} ${p[1]})</option>`).join('')}</select></div>
  <div class="row" style="margin-bottom:8px"><label>Unit</label><select id="sz-unit" ${dis}>${Object.entries(UNITS).map(([k,l])=>`<option value="${k}" ${u===k?'selected':''}>${l}</option>`).join('')}</select>
   <label>DPI</label><select id="sz-dpi" ${dis||u==='px'?'disabled':''}>${[72,96,150,300,600].map(v=>`<option value="${v}" ${dpi===v?'selected':''}>${v}</option>`).join('')}</select></div>
  <div class="row" style="margin-bottom:4px"><label>W</label><input type="number" step="any" id="sz-w" value="${fmtU(doc.w/f)}" ${dis}><button class="btn sm" id="sz-swap" ${dis}>⇄</button><label>H</label><input type="number" step="any" id="sz-h" value="${fmtU(doc.h/f)}" ${dis}></div>
  <p class="muted" style="margin:0 0 8px">= ${Math.round(doc.w)} × ${Math.round(doc.h)} px${u!=='px'?` @ ${dpi} DPI`:''} ${doc.abLock?'· আনলক করলে বদলানো যায়':''}</p>`;
}
function applySize(wU,hU){
  const u=doc.unit||'px',dpi=doc.dpi||300,f=unitFactor(u,dpi);
  let w=Math.round(wU*f),h=Math.round(hU*f),warn=false;
  const cl=v=>{const c=Math.max(20,Math.min(10000,v));if(c!==v)warn=true;return c;};
  doc.w=cl(w);doc.h=cl(h);
  commit();render();fitView();renderLayers();
  if(warn)toast('সাইজ ২০–১০০০০ px-এর মধ্যে রাখা হয়েছে',2800);
}
sheet.addEventListener('change',e=>{
  const t=e.target;if(!t.id||t.id.indexOf('sz-')!==0)return;
  if(doc.abLock)return;
  const u=doc.unit||'px',f=unitFactor(u,doc.dpi||300);
  if(t.id==='sz-pre'){
    if(t.value==='')return;
    const p=SIZE_PRESETS[+t.value];doc.unit=p[1];doc.dpi=p[4];applySize(p[2],p[3]);
  }else if(t.id==='sz-unit'){doc.unit=t.value;renderLayers();}   // same physical px size, shown in the new unit
  else if(t.id==='sz-dpi'){const oldF=f;const wU=doc.w/oldF,hU=doc.h/oldF;doc.dpi=parseInt(t.value);applySize(wU,hU);}
  else if(t.id==='sz-w'||t.id==='sz-h'){
    const wU=parseFloat($('sz-w').value)||doc.w/f,hU=parseFloat($('sz-h').value)||doc.h/f;applySize(wU,hU);
  }
});
sheet.addEventListener('click',e=>{
  if(e.target.id==='sz-swap'&&!doc.abLock){const t=doc.w;doc.w=doc.h;doc.h=t;commit();render();fitView();renderLayers();}
});
/* keep the artboard fitted when the layout changes (panels open/close, rotate phone) */
(function(){
  const m=document.querySelector('main');if(!m||!window.ResizeObserver)return;
  let t=null;
  new ResizeObserver(()=>{clearTimeout(t);t=setTimeout(()=>{if(autoFit&&!pinch&&!action){fitView();render();}},60);}).observe(m);
})();

/* ---------- font picker ---------- */
(function(){
  const LS=(k,d)=>{try{return JSON.parse(localStorage.getItem(k))||d;}catch(e){return d;}};
  const SV=(k,v)=>{try{localStorage.setItem(k,JSON.stringify(v));}catch(e){}};
  let box=null,st=null,watch=null;
  const E=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
  function curFont(){const s=getSels().find(x=>x.type==='text');return s?s.font:cur.font;}
  function lists(){
    const mine=(doc.fonts||[]).map(f=>f.name),def=BUILTIN_FONTS.slice();
    const q=st.q.trim().toLowerCase();
    if(q)return [...new Set([...mine,...def])].filter(f=>f.toLowerCase().includes(q));
    if(st.tab==='my')return mine;
    if(st.tab==='recent')return LS('illustra-fonts-recent',[]).filter(f=>allFonts().includes(f));
    if(st.tab==='fav')return LS('illustra-fonts-fav',[]).filter(f=>allFonts().includes(f));
    return def;
  }
  function paint(){
    if(!box)return;
    const fav=new Set(LS('illustra-fonts-fav',[])),L=lists(),mine=new Set((doc.fonts||[]).map(f=>f.name));
    box.querySelector('.fm-prev').style.fontFamily=`'${st.pick}',sans-serif`;
    box.querySelector('.fm-list').innerHTML=L.length?L.map(f=>`<div class="fm-it${f===st.pick?' on':''}" data-f="${E(f)}"><span class="fm-n" style="font-family:'${E(f)}',sans-serif">${E(f)}${mine.has(f)?' <i>· my</i>':''}</span><button class="fm-s${fav.has(f)?' on':''}" data-fav="${E(f)}">${fav.has(f)?'★':'☆'}</button></div>`).join(''):'<p class="muted" style="padding:14px;text-align:center">কোনো ফন্ট পাওয়া যায়নি</p>';
    box.querySelectorAll('.fm-tab').forEach(b=>b.classList.toggle('on',b.dataset.tab===st.tab&&!st.q.trim()));
  }
  function open(){
    st={tab:'def',q:'',pick:curFont()};
    box=document.createElement('div');box.id='fmodal';
    box.innerHTML=`<div class="fm-sheet">
      <div class="fm-prev">${E(getSels().find(x=>x.type==='text')?.text||'New Text')}</div>
      <div class="fm-tabs"><button class="fm-tab on" data-tab="def">Default</button><button class="fm-tab" data-tab="my">My fonts</button><button class="fm-tab" data-tab="recent">Recent</button><button class="fm-tab" data-tab="fav">Favorite</button></div>
      <div class="fm-bar"><label class="btn sm filebtn fm-add">＋ Font<input type="file" accept="*/*" multiple data-file="font"></label><input class="fm-q" type="search" placeholder="Search font name…"></div>
      <div class="fm-list"></div>
      <div class="fm-foot"><button class="btn" data-fm="cancel">Cancel</button><button class="btn pri" data-fm="ok">OK</button></div></div>`;
    document.body.appendChild(box);paint();
    let n=(doc.fonts||[]).length;
    watch=setInterval(()=>{const m=(doc.fonts||[]).length;if(m!==n){n=m;st.tab='my';st.q='';box.querySelector('.fm-q').value='';const f=(doc.fonts||[])[m-1];if(f)st.pick=f.name;paint();}},400);
  }
  function close(){clearInterval(watch);if(box)box.remove();box=null;}
  document.addEventListener('click',e=>{
    const t=e.target;
    if(t.dataset&&t.dataset.a==='fontpick'){e.stopPropagation();open();return;}
    if(!box||!box.contains(t))return;
    if(t.dataset.tab){st.tab=t.dataset.tab;st.q='';box.querySelector('.fm-q').value='';paint();return;}
    if(t.dataset.fav){const f=t.dataset.fav,a=LS('illustra-fonts-fav',[]),i=a.indexOf(f);if(i>=0)a.splice(i,1);else a.unshift(f);SV('illustra-fonts-fav',a);paint();return;}
    const it=t.closest&&t.closest('.fm-it');if(it){st.pick=it.dataset.f;paint();return;}
    if(t.dataset.fm==='cancel'){close();return;}
    if(t.dataset.fm==='ok'){
      const v=st.pick;getSels().forEach(s=>{if(s.type==='text')s.font=v;});cur.font=v;
      const r=LS('illustra-fonts-recent',[]).filter(f=>f!==v);r.unshift(v);SV('illustra-fonts-recent',r.slice(0,15));
      close();commit();render();renderProps();return;
    }
  },true);
  document.addEventListener('input',e=>{if(box&&e.target.classList&&e.target.classList.contains('fm-q')){st.q=e.target.value;paint();}});
})();

;
/* ==== pro5.js ==== */
/* ===== Illustra pro5: more tools — Lasso, Magic Wand, Scale, Shear, Reflect, Scissors, Eyedropper, Zoom, Hand, Rounded Rect, Spiral ===== */
const PANEL5={};
(function(){
  const ADD=(id,label,hint,icon)=>{TOOLINFO[id]=[label,hint];ICONS[id]=icon;};
  ADD('lasso','Lasso','টেনে ঘিরে ফেলুন — ভেতরের shape সিলেক্ট হবে','<path d="M12 4c5 0 9 2 9 5s-4 5-9 5-9-2-9-5 4-5 9-5z"/><path d="M9 14c-1 3 0 5 3 6"/>');
  ADD('wand','Magic Wand','একটা shape-এ ট্যাপ করুন — একই রঙের সব shape সিলেক্ট হবে','<path d="M5 19L16 8M14 4v3M14 4l-1.5 1.5M20 10h-3M19 6l-2 2M10 4l1 2M18 14l-2-1"/>');
  ADD('scale','Scale','সিলেক্ট করে টেনে ছোট/বড় করুন (কেন্দ্র ঠিক থাকে)','<rect x="4" y="12" width="8" height="8"/><path d="M12 12l8-8M14 4h6v6"/>');
  ADD('shear','Shear','সিলেক্ট করে ডানে-বামে টেনে হেলান','<path d="M7 18l3-12h9l-3 12z"/>');
  ADD('reflect','Reflect','সিলেক্ট করে আয়না-উল্টান (Horizontal/Vertical, কপি সহ)','<path d="M12 3v18" stroke-dasharray="2 2"/><path d="M9 7L3 12l6 5zM15 7l6 5-6 5z"/>');
  ADD('scissors','Scissors','পাথের লাইনে ট্যাপ করে কাটুন','<circle cx="6" cy="6" r="3"/><circle cx="6" cy="18" r="3"/><path d="M8.5 7.5L20 18M8.5 16.5L20 6"/>');
  ADD('eyedrop','Eyedropper','shape-এ ট্যাপ করে তার রঙ/স্টাইল নিন (সিলেক্ট করা shape-এ বসে)','<path d="M14 6l4 4M4 20l1-4 9-9 4 4-9 9zM15 5l2-2 4 4-2 2"/>');
  ADD('hand','Hand','টেনে ক্যানভাস সরান','<path d="M8 12V6a1.5 1.5 0 013 0v5M11 11V4.5a1.5 1.5 0 013 0V11M14 11V6a1.5 1.5 0 013 0v7c0 4-2 7-6 7-3 0-5-2-6-5l-1-4a1.5 1.5 0 013 0z"/>');
  ADD('zoom','Zoom','ট্যাপ = জুম ইন • টেনে সরান • নিচের বাটনে জুম আউট/ফিট','<circle cx="10" cy="10" r="6"/><path d="M15 15l5 5M10 7v6M7 10h6"/>');
  ADD('rrect','Rounded Rect','টেনে গোল-কোণা আয়তক্ষেত্র আঁকুন (Radius প্রপার্টিতে বদলান)','<rect x="3" y="6" width="18" height="12" rx="5"/>');
  ADD('spiral','Spiral','টেনে স্পাইরাল আঁকুন','<path d="M12 12a1.5 1.5 0 013 0 4 4 0 01-7 0 7 7 0 0114 0 10 10 0 01-17 0"/>');
  const grp=id=>GROUPS.find(g=>g[0]===id);
  grp('sel')[2].splice(2,0,'lasso','wand');
  grp('pen')[2].push('scissors');
  grp('shape')[2].splice(grp('shape')[2].indexOf('line')+1,0,'spiral');
  grp('xform')[2].splice(1,0,'scale','shear','reflect');
  GROUPS.splice(GROUPS.length-1,0,['view','View',['hand','zoom']]);groupCur.view='hand';

  const hitId=t=>{const g=t.closest&&t.closest('[data-id]');return g?+g.dataset.id:null;};
  const done=()=>{commit();render();renderProps();updateBars();};

  /* ---- selection helpers ---- */
  NEWT.wand=(e,p,t)=>{
    const id=hitId(t);if(id==null){setSel([]);panStart(e);return;}
    const src=byId(id);if(!src)return;
    const col=s=>s.type==='line'?s.stroke:(s.fillOn?s.fill:null);
    const key=col(src),ids=[];
    doc.shapes.forEach(s=>{if(s.vis&&!s.lock&&s.type!=='image'&&s.type!=='sym'&&col(s)===key)ids.push(s.id);});
    setSel([...new Set(ids.flatMap(i=>expandGroup(i)))]);
    toast(ids.length+'টি shape সিলেক্ট হয়েছে',1500);
  };
  NEWT.lasso=(e,p)=>{
    action={type:'lasso',pts:[[p.x,p.y]],
      cm:(a,q)=>{const l=a.pts[a.pts.length-1];if(Math.hypot(q.x-l[0],q.y-l[1])*view.z>3){a.pts.push([q.x,q.y]);renderOverlay();}},
      cu:a=>{
        const P=a.pts;
        if(P.length<4){setSel([]);return;}
        const inside=(x,y)=>{let c=false;for(let i=0,j=P.length-1;i<P.length;j=i++){const xi=P[i][0],yi=P[i][1],xj=P[j][0],yj=P[j][1];if((yi>y)!==(yj>y)&&x<(xj-xi)*(y-yi)/(yj-yi)+xi)c=!c;}return c;};
        const ids=[];
        doc.shapes.forEach(s=>{if(!s.vis||s.lock)return;const b=bboxOf(s);if(!b)return;if(inside(b.x+b.w/2,b.y+b.h/2))ids.push(s.id);});
        setSel([...new Set(ids.flatMap(i=>expandGroup(i)))]);
        toast(ids.length+'টি shape সিলেক্ট হয়েছে',1500);
      },
      cr:()=>{}};
    renderOverlay();
  };

  /* ---- transform tools (drag on canvas) ---- */
  function xfDown(kind){
    return (e,p,t)=>{
      const id=hitId(t);
      if(id!=null&&!selIds.includes(id)){setSel(expandGroup(id));return;}
      const sels=getSels();if(!sels.length){panStart(e);return;}
      const U=unionBox(sels);if(!U){panStart(e);return;}
      const c={x:U.x+U.w/2,y:U.y+U.h/2},d0=Math.max(8,Math.hypot(p.x-c.x,p.y-c.y));
      action={type:'xf',origs:sels.map(clone),c,moved:false,
        cm:(a,q)=>{
          let M,msg;
          if(kind==='scale'){
            let k=Math.max(.05,Math.hypot(q.x-c.x,q.y-c.y)/d0);
            if(snapOn)k=Math.round(k*10)/10;
            if(Math.abs(k-1)<.01&&!a.moved)return;
            M=scaleAbout(c.x,c.y,k,k);M[4]=c.x-k*c.x;M[5]=c.y-k*c.y;msg='Scale: '+Math.round(k*100)+'%';
          }else{
            let tn=(q.x-p.x)/Math.max(60,U.h);
            tn=Math.max(-3,Math.min(3,tn));
            if(Math.abs(tn)<.003&&!a.moved)return;
            M=[1,0,tn,1,-tn*c.y,0];msg='Shear: '+Math.round(Math.atan(tn)*180/Math.PI)+'°';
          }
          a.moved=true;
          a.origs.forEach(o=>{const i=doc.shapes.findIndex(s=>s.id===o.id);if(i<0)return;const s=clone(o);xformS(s,M);doc.shapes[i]=s;});
          showHint(msg,1200);render();
        },
        cu:a=>{if(a.moved)commit();render();renderProps();updateBars();}};
    };
  }
  NEWT.scale=xfDown('scale');NEWT.shear=xfDown('shear');

  /* ---- reflect (panel buttons) ---- */
  PANEL5.reflect=()=>`<div class="full muted">আগে shape সিলেক্ট করুন (ক্যানভাসে ট্যাপ), তারপর বাটন চাপুন।</div>
    <div class="acts full">${btn('rf-h','⇋ Horizontal')}${btn('rf-v','⇅ Vertical')}</div>
    <div class="acts full">${btn('rf-hc','⇋ কপি সহ')}${btn('rf-vc','⇅ কপি সহ')}</div>`;

  /* ---- zoom ---- */
  function zoomAt(cx,cy,f){
    const r=rectOf(),z=Math.max(.05,Math.min(20,view.z*f)),wx=(cx-r.left-view.x)/view.z,wy=(cy-r.top-view.y)/view.z;
    autoFit=false;view.z=z;view.x=cx-r.left-wx*z;view.y=cy-r.top-wy*z;applyView();render();
  }
  NEWT.zoom=(e)=>{
    action={type:'zoom',v0:{...view},cx:e.clientX,cy:e.clientY,moved:false,
      cm:(a,q,ev)=>{const dx=ev.clientX-a.cx,dy=ev.clientY-a.cy;if(!a.moved&&Math.hypot(dx,dy)<8)return;a.moved=true;view.x=a.v0.x+dx;view.y=a.v0.y+dy;applyView();},
      cu:a=>{if(!a.moved)zoomAt(a.cx,a.cy,1.8);else render();},
      cr:a=>{view.x=a.v0.x;view.y=a.v0.y;applyView();}};
  };
  PANEL5.zoom=()=>`<div class="full muted">ট্যাপ করলে জুম ইন হয়। টেনে ক্যানভাস সরানো যায়।</div>
    <div class="acts full">${btn('zm-out','− Zoom out')}${btn('zm-in','+ Zoom in')}${btn('zm-fit','⤢ Fit')}${btn('zm-100','100%')}</div>`;

  /* ---- eyedropper ---- */
  NEWT.eyedrop=(e,p,t)=>{
    const id=hitId(t);if(id==null){panStart(e);return;}
    const src=byId(id);if(!src)return;
    const keys=[...STYLE_KEYS,'gs','pat'],targets=getSels().filter(s=>s.id!==src.id);
    if(!targets.length){
      keys.forEach(k=>{if(k in cur&&src[k]!==undefined)cur[k]=src[k];});
      toast('ডিফল্ট স্টাইল নেওয়া হলো — এখন নতুন shape এই রঙে আঁকা হবে',2200);renderProps();return;
    }
    targets.forEach(s=>{
      keys.forEach(k=>{
        if((s.type==='image'||s.type==='sym')&&!FX_KEYS.includes(k))return;
        if(src[k]===undefined){delete s[k];return;}
        s[k]=JSON.parse(JSON.stringify(src[k]));
      });
      if(s.type==='line')s.fillOn=false;
    });
    done();toast('স্টাইল বসানো হয়েছে',1400);
  };

  /* ---- scissors ---- */
  function splitPath(s,p){
    if(s.type==='text'||s.type==='image'||s.type==='sym'){toast('এই ধরনের অবজেক্ট কাটা যায় না',1800);return;}
    toPath(s);
    if(!s.nodes||s.nodes.length<2)return;
    if(s.more&&s.more.length){toast('একাধিক-অংশের পাথ কাটা যায় না',2000);return;}
    const h=segHit(s.nodes,s.closed,p,18/view.z);
    if(!h){toast('পাথের লাইনের কাছে ট্যাপ করুন',1600);return;}
    const N=s.nodes,a=N[h.i],c=N[(h.i+1)%N.length],tt=h.t;
    const L=(A,B)=>[A[0]+(B[0]-A[0])*tt,A[1]+(B[1]-A[1])*tt];
    const P0=[a.x,a.y],P1=[a.ox,a.oy],P2=[c.ix,c.iy],P3=[c.x,c.y];
    const P01=L(P0,P1),P12=L(P1,P2),P23=L(P2,P3),P012=L(P01,P12),P123=L(P12,P23),P=L(P012,P123);
    a.ox=P01[0];a.oy=P01[1];c.ix=P23[0];c.iy=P23[1];
    const nn={x:P[0],y:P[1],ix:P012[0],iy:P012[1],ox:P123[0],oy:P123[1],smooth:false};
    N.splice(h.i+1,0,nn);
    const k=h.i+1;
    if(s.closed){
      const first=clone(nn),last=clone(nn);first.ix=first.x;first.iy=first.y;last.ox=last.x;last.oy=last.y;
      s.nodes=[first,...N.slice(k+1),...N.slice(0,k),last];s.closed=false;s.fillOn=false;
      selIds=[s.id];done();toast('পাথ কাটা হয়েছে (খোলা হলো)',1800);return;
    }
    const A=N.slice(0,k+1).map(clone),B=N.slice(k).map(clone);
    A[A.length-1].ox=A[A.length-1].x;A[A.length-1].oy=A[A.length-1].y;
    B[0].ix=B[0].x;B[0].iy=B[0].y;
    s.nodes=A;s.fillOn=false;
    const s2=clone(s);s2.id=doc.next++;s2.name=s.name+' b';s2.nodes=B;
    doc.shapes.splice(doc.shapes.indexOf(s)+1,0,s2);
    selIds=[s.id,s2.id];done();toast('পাথ দুই ভাগ হয়েছে',1800);
  }
  NEWT.scissors=(e,p,t)=>{
    const id=hitId(t);
    if(id==null){panStart(e);return;}
    const s=byId(id);if(!s||s.lock)return;
    splitPath(s,p);
  };

  /* ---- panel button router ---- */
  document.addEventListener('click',e=>{
    const a=e.target&&e.target.dataset&&e.target.dataset.a;if(!a)return;
    if(a[0]==='r'&&a[1]==='f'&&a[2]==='-'){
      const sels=getSels();if(!sels.length){toast('আগে shape সিলেক্ট করুন',1600);return;}
      if(a==='rf-hc'||a==='rf-vc'){dupSel();const d=getSels();const U=unionBox(d);if(U){const M=a==='rf-hc'?scaleAbout(U.x+U.w/2,0,-1,1):scaleAbout(0,U.y+U.h/2,1,-1);d.forEach(s=>xformS(s,M));d.forEach(s=>moveS(s,a==='rf-hc'?U.w+20:0,a==='rf-vc'?U.h+20:0));}done();return;}
      flipSel(a==='rf-h');return;
    }
    if(a==='zm-in'||a==='zm-out'){const r=rectOf();zoomAt(r.left+r.width/2,r.top+r.height/2,a==='zm-in'?1.6:1/1.6);}
    else if(a==='zm-fit')fitView(),render();
    else if(a==='zm-100'){const r=rectOf();autoFit=false;view.z=1;view.x=(r.width-doc.w)/2-doc.ax;view.y=(r.height-doc.h)/2-doc.ay;applyView();render();}
  });
})();

;
/* ==== pro6.js ==== */
/* ===== Illustra pro6: Gradient tool, Smooth, Join, Offset Path, Blend, Align to Key Object ===== */
(function(){
  const ADD=(id,label,hint,icon)=>{TOOLINFO[id]=[label,hint];ICONS[id]=icon;};
  ADD('gradient','Gradient','সিলেক্ট করা shape-এ টেনে গ্রেডিয়েন্টের দিক দিন • ট্যাপ = Linear/Radial বদল','<defs><linearGradient id="gic" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="currentColor" stop-opacity=".1"/><stop offset="1" stop-color="currentColor"/></linearGradient></defs><rect x="4" y="6" width="16" height="12" rx="2" fill="url(#gic)"/>');
  ADD('smooth','Smooth','পাথে ট্যাপ করুন — কোণ ঠিক রেখে বাকি অংশ মসৃণ হবে','<path d="M3 16c3-8 6-8 9 0s6 8 9 0"/>');
  ADD('join','Join','২টি খোলা পাথ সিলেক্ট করে জোড়া লাগান, বা ১টি খোলা পাথ বন্ধ করুন','<path d="M4 17l6-6M14 13l6-6"/><circle cx="12" cy="12" r="1.6"/>');
  ADD('offset','Offset Path','পাথের চারপাশে সমান দূরত্বে নতুন কপি বানান','<rect x="8" y="8" width="8" height="8" rx="1"/><rect x="4" y="4" width="16" height="16" rx="3" stroke-dasharray="2 2"/>');
  ADD('blend','Blend','২টি shape সিলেক্ট করুন — মাঝে ধাপে ধাপে রূপান্তর তৈরি হবে','<rect x="3" y="9" width="6" height="6"/><rect x="9" y="9" width="6" height="6" opacity=".55"/><circle cx="18" cy="12" r="3"/>');
  const grp=id=>GROUPS.find(g=>g[0]===id);
  grp('brush')[2].push('eyedrop');
  grp('pen')[2].push('smooth');
  grp('path')[2].push('join','offset','blend');
  opt.offD=20;opt.blN=5;

  const hitId=t=>{const g=t.closest&&t.closest('[data-id]');return g?+g.dataset.id:null;};
  const done=()=>{commit();render();renderProps();updateBars();};

  /* ---------- Gradient tool ---------- */
  const gradOK=s=>s&&!['line','image','sym','text'].includes(s.type);
  NEWT.gradient=(e,p,t)=>{
    const id=hitId(t);
    if(id!=null&&!selIds.includes(id)){setSel(expandGroup(id));return;}
    const sels=getSels().filter(gradOK);
    if(!sels.length){panStart(e);return;}
    action={type:'grad',origs:getSels().map(clone),moved:false,sx:p.x,sy:p.y,
      cm:(a,q)=>{
        const dx=q.x-a.sx,dy=q.y-a.sy;
        if(!a.moved&&Math.hypot(dx,dy)*view.z<8)return;
        a.moved=true;
        let ang=Math.atan2(dy,dx)*180/Math.PI;if(snapOn)ang=Math.round(ang/15)*15;
        sels.forEach(s=>{s.fillOn=true;s.grad=true;const g=ensureGs(s);g.t='linear';g.a=Math.round(ang);});
        showHint('Gradient: '+Math.round(ang)+'°',1200);render();
      },
      cu:a=>{
        if(!a.moved){
          sels.forEach(s=>{s.fillOn=true;const was=s.grad;s.grad=true;const g=ensureGs(s);if(was)g.t=g.t==='radial'?'linear':'radial';});
          toast(sels[0].gs.t==='radial'?'Radial':'Linear',1200);
        }
        commit();render();renderProps();updateBars();
      }};
  };
  PANEL5.gradient=()=>{
    const s=getSels().find(gradOK);
    if(!s)return `<div class="muted full">আগে একটি shape সিলেক্ট করুন, তারপর ক্যানভাসে টেনে গ্রেডিয়েন্টের দিক দিন। ট্যাপ করলে Linear ↔ Radial বদলায়।</div>`;
    if(!s.grad)return `<div class="muted full">ক্যানভাসে টানুন — গ্রেডিয়েন্ট শুরু হবে।</div><div class="acts full">${btn('gt-on','＋ গ্রেডিয়েন্ট চালু')}</div>`;
    return gradEditor(s)+`<div class="acts full">${btn('gt-rev','⇄ Reverse')}${btn('gt-off','✕ বন্ধ')}</div>`;
  };

  /* ---------- Smooth tool ---------- */
  NEWT.smooth=(e,p,t)=>{
    const id=hitId(t);if(id==null){panStart(e);return;}
    const s=byId(id);if(!s||s.lock||['text','image','sym'].includes(s.type))return;
    toPath(s);
    if(!s.nodes||s.nodes.length<3){toast('কমপক্ষে ৩টি পয়েন্ট লাগে',1600);return;}
    s.nodes=smoothNodes(s.nodes.map(n=>[n.x,n.y]),s.closed,1/6,70);
    selIds=[s.id];done();toast('পাথ মসৃণ হয়েছে (তীক্ষ্ণ কোণ ঠিক আছে)',2000);
  };

  /* ---------- Join ---------- */
  const isOpenPath=s=>s&&s.type==='path'&&s.nodes&&s.nodes.length>=2&&!s.closed&&!(s.more&&s.more.length);
  const rev=nodes=>nodes.slice().reverse().map(n=>({...n,ix:n.ox,iy:n.oy,ox:n.ix,oy:n.iy}));
  function joinSel(){
    const sels=getSels().filter(isOpenPath);
    if(sels.length===1){
      const s=sels[0];s.closed=true;
      const a=s.nodes[0],b=s.nodes[s.nodes.length-1];
      if(Math.hypot(a.x-b.x,a.y-b.y)<1){a.ix=b.ix;a.iy=b.iy;s.nodes.pop();}
      s.fillOn=true;done();toast('পাথ বন্ধ হয়েছে',1800);return;
    }
    if(sels.length!==2){toast('২টি খোলা পাথ (বা ১টি) সিলেক্ট করুন',2200);return;}
    const [A,B]=sels;
    const ends=(s)=>[s.nodes[0],s.nodes[s.nodes.length-1]];
    let best=null;
    [0,1].forEach(i=>[0,1].forEach(j=>{const a=ends(A)[i],b=ends(B)[j],d=Math.hypot(a.x-b.x,a.y-b.y);if(!best||d<best.d)best={i,j,d};}));
    let na=best.i===1?A.nodes.map(clone):rev(A.nodes.map(clone)); // A ends at the join
    let nb=best.j===0?B.nodes.map(clone):rev(B.nodes.map(clone)); // B starts at the join
    const la=na[na.length-1],fb=nb[0];
    if(best.d<1){la.ox=fb.ox;la.oy=fb.oy;nb.shift();}
    A.nodes=[...na,...nb];A.closed=false;
    doc.shapes=doc.shapes.filter(s=>s!==B);selIds=[A.id];done();toast('পাথ জোড়া লেগেছে',1800);
  }
  PANEL5.join=()=>`<div class="muted full">২টি খোলা পাথ সিলেক্ট করুন (মাল্টি-সিলেক্ট) — কাছের প্রান্ত দুটি জুড়ে যাবে। ১টি খোলা পাথ হলে সেটি বন্ধ হবে।</div><div class="acts full">${btn('jn-go','🔗 Join')}</div>`;

  /* ---------- Offset path ---------- */
  function offsetSel(){
    const sels=getSels().filter(s=>['rect','ellipse','poly','path'].includes(s.type));
    if(!sels.length){toast('আকার/পাথ সিলেক্ট করুন',2200);return;}
    const made=[];
    sels.forEach(s=>{
      if(window.__shapeLab){try{const n2=window.__shapeLab.offsetShape(s,opt.offD);if(n2){doc.shapes.splice(doc.shapes.indexOf(s)+1,0,n2);made.push(n2.id);return;}}catch(e){}}
      const c=clone(s);toPath(c);
      if(!c.closed){return;}
      const ring=flatNodes(c.nodes,true);
      if(ring.length<3)return;
      let area=0;for(let i=0;i<ring.length;i++){const a=ring[i],b=ring[(i+1)%ring.length];area+=a[0]*b[1]-b[0]*a[1];}
      const d=(area>0?-1:1)*opt.offD;
      const out=offsetRing(ring,d);
      const ns=base('path',{nodes:smoothNodes(out,true,1/6,55),closed:true,more:[]});
      ['fill','fill2','grad','fillOn','stroke','sw','op','dash','cap','join','bl','bm'].forEach(k=>{if(s[k]!==undefined)ns[k]=s[k];});
      if(s.gs)ns.gs=JSON.parse(JSON.stringify(s.gs));
      ns.name=s.name+' offset';
      doc.shapes.splice(doc.shapes.indexOf(s)+1,0,ns);made.push(ns.id);
    });
    if(!made.length){toast('শুধু বন্ধ পাথে অফসেট হয়',2000);return;}
    selIds=made;done();toast('অফসেট কপি তৈরি হয়েছে',1800);
  }
  PANEL5.offset=()=>`<div class="muted full">বন্ধ আকার সিলেক্ট করুন। + = বাইরে, − = ভেতরে।</div>${orng('Distance','offD',-200,200,1)}<div class="acts full">${btn('of-go','◎ Offset বানান')}</div>`;

  /* ---------- Blend ---------- */
  const hx=c=>{c=String(c||'#000000');if(c[0]!=='#')return [0,0,0];if(c.length===4)c='#'+c[1]+c[1]+c[2]+c[2]+c[3]+c[3];return [1,3,5].map(i=>parseInt(c.slice(i,i+2),16)||0);};
  const lh=(a,b,t)=>{const A=hx(a),B=hx(b);return '#'+A.map((v,i)=>Math.round(v+(B[i]-v)*t).toString(16).padStart(2,'0')).join('');};
  function blendSel(){
    const sels=getSels().filter(s=>!['text','image','sym'].includes(s.type));
    if(sels.length!==2){toast('ঠিক ২টি shape সিলেক্ট করুন',2200);return;}
    let [A,B]=sels;if(doc.shapes.indexOf(A)>doc.shapes.indexOf(B))[A,B]=[B,A];
    const bA=bboxOf(A),bB=bboxOf(B);if(!bA||!bB)return;
    const N=opt.blN,gid=doc.gnext++,made=[];
    for(let i=1;i<=N;i++){
      const t=i/(N+1),c=clone(A);c.id=doc.next++;c.gid=gid;c.name='Blend '+i;
      const w=bA.w+(bB.w-bA.w)*t,h=bA.h+(bB.h-bA.h)*t,x=bA.x+(bB.x-bA.x)*t,y=bA.y+(bB.y-bA.y)*t;
      const sx=bA.w?w/bA.w:1,sy=bA.h?h/bA.h:1;
      xformS(c,[sx,0,0,sy,x-sx*bA.x,y-sy*bA.y]);
      if(!A.grad){c.fill=lh(A.fill,B.fill,t);}
      c.stroke=lh(A.stroke,B.stroke,t);c.sw=A.sw+(B.sw-A.sw)*t;c.op=(A.op??1)+((B.op??1)-(A.op??1))*t;
      made.push(c);
    }
    doc.shapes.splice(doc.shapes.indexOf(A)+1,0,...made);
    selIds=made.map(s=>s.id);done();toast(N+' ধাপের ব্লেন্ড তৈরি হয়েছে',2000);
  }
  PANEL5.blend=()=>`<div class="muted full">২টি shape সিলেক্ট করুন (মাল্টি-সিলেক্ট)। মাঝের ধাপগুলো মাপ, জায়গা ও রঙ মিলিয়ে তৈরি হবে।</div>${orng('Steps','blN',1,20,1)}<div class="acts full">${btn('bl-go','✦ Blend বানান')}</div>`;

  /* ---------- Align to key object ---------- */
  const oldAlign=window.alignSel;
  window.alignSel=function(kind){
    const sels=getSels(),key=opt.keyId&&sels.length>1?byId(opt.keyId):null;
    if(!key||!sels.includes(key))return oldAlign(kind);
    const ref=bboxOf(key);if(!ref)return oldAlign(kind);
    sels.forEach(s=>{
      if(s===key)return;const b=bboxOf(s);if(!b)return;let dx=0,dy=0;
      switch(kind){
        case 'l':dx=ref.x-b.x;break;case 'ch':dx=ref.x+ref.w/2-(b.x+b.w/2);break;case 'r':dx=ref.x+ref.w-(b.x+b.w);break;
        case 't':dy=ref.y-b.y;break;case 'cv':dy=ref.y+ref.h/2-(b.y+b.h/2);break;case 'b':dy=ref.y+ref.h-(b.y+b.h);break;
      }
      moveS(s,dx,dy);
    });
    render();commit();renderProps();
  };

  /* ---------- button router ---------- */
  document.addEventListener('click',e=>{
    const a=e.target&&e.target.dataset&&e.target.dataset.a;if(!a)return;
    if(a==='jn-go')joinSel();
    else if(a==='of-go')offsetSel();
    else if(a==='bl-go')blendSel();
    else if(a==='gt-on'){getSels().filter(gradOK).forEach(s=>{s.fillOn=true;s.grad=true;ensureGs(s);});done();}
    else if(a==='gt-off'){getSels().forEach(s=>{s.grad=false;});done();}
    else if(a==='gt-rev'){getSels().filter(gradOK).forEach(s=>{if(s.gs)s.gs.stops=s.gs.stops.map(t=>({...t,o:1-t.o}));});done();}
    else if(a==='al-key'){
      if(opt.keyId){opt.keyId=null;toast('Key object বন্ধ',1400);}
      else if(selIds.length>=2){opt.keyId=selIds[selIds.length-1];toast('Key: '+(byId(opt.keyId)||{}).name+' — বাকিরা এর সাপেক্ষে সাজবে',2400);}
      else toast('২+ shape সিলেক্ট করুন; সর্বশেষ সিলেক্ট করাটি key হবে',2600);
      renderProps();
    }
  });
})();

/* ===== Path visibility: selected shapes show their path + anchor points; Outline mode shows every path ===== */
(function(){
  const oldOv=window.renderOverlay;
  window.renderOverlay=function(){
    oldOv();
    try{
      if(opt.hidePaths||pen||sb||tool==='crop'||ANCHOR_TOOLS.includes(tool)||['hand','zoom','touch'].includes(tool))return;
      const z=view.z,sels=getSels().filter(isShown);let h='';
      sels.forEach(s=>{
        if(['text','image','sym'].includes(s.type))return;
        const c=clone(s);
        if(c.type==='line'){c.type='path';c.nodes=[{x:c.x1,y:c.y1,ix:c.x1,iy:c.y1,ox:c.x1,oy:c.y1},{x:c.x2,y:c.y2,ix:c.x2,iy:c.y2,ox:c.x2,oy:c.y2}];c.closed=false;}
        else toPath(c);
        if(!c.nodes)return;
        const subs=[{nodes:c.nodes,closed:c.closed},...(c.more||[])];
        let g=`<path d="${subs.map(sb=>subD(sb.nodes,sb.closed)).join(' ')}" fill="none" stroke="#2d9cff" stroke-width="${1.4/z}" pointer-events="none"/>`;
        const r=3.6/z;
        subs.forEach(sb=>sb.nodes.forEach(n=>{g+=`<rect x="${n.x-r}" y="${n.y-r}" width="${2*r}" height="${2*r}" fill="#fff" stroke="#2d9cff" stroke-width="${1.2/z}" pointer-events="none"/>`;}));
        h+=s.m?`<g transform="matrix(${s.m.map(num4).join(' ')})">${g}</g>`:g;
      });
      if(h)over.insertAdjacentHTML('afterbegin',h);
    }catch(e){}
  };
  // Outline mode (Illustrator-style wireframe of all paths)
  const sty=document.createElement('style');
  sty.textContent='#world.olmode #shapes *{fill:none !important;stroke:#2d9cff !important;stroke-width:1.2px !important;vector-effect:non-scaling-stroke;opacity:1 !important;filter:none !important}#world.olmode #shapes image{display:none}#world.olmode #board{fill:#fff}';
  document.head.appendChild(sty);
  const apply=()=>world.classList.toggle('olmode',!!opt.outline);
  document.addEventListener('change',e=>{if(e.target&&e.target.dataset&&e.target.dataset.o==='outline'){opt.outline=e.target.checked;apply();}},true);
  const oldRL=window.renderLayers;
  window.renderLayers=function(){oldRL.apply(this,arguments);try{if(!sheet.querySelector('[data-o=outline]')){const h=sheet.querySelector('h3');if(h)h.insertAdjacentHTML('afterend',ochk('Outline mode — সব পাথ দেখুন','outline'));}}catch(e){}};
  apply();
})();

// Edit Path button (bottom bar) — only way into node editing
(function(){
  const eb=document.getElementById('sb-edit'),dn=document.getElementById('n-done');
  if(eb)eb.onclick=()=>{
    const s=getSels()[0];
    if(!s||s.type==='text'||s.type==='image'||s.type==='sym'){toast('আগে একটি শেপ সিলেক্ট করুন');return;}
    setTool('node');commit&&commit();
    showHint('পয়েন্ট টেনে সরান, হ্যান্ডেল টেনে কার্ভ বদলান, লাইনে টেনে বাঁকান');
  };
  if(dn)dn.onclick=()=>{nodeSel=null;setTool('select');};
})();

/* ===== Round corners (real geometry) for poly / path ===== */
(function(){
  const oldFx=window.strokeFx;
  window.strokeFx=function(s,onlyImg){
    let h=oldFx(s,onlyImg);
    const sels=getSels();
    if(!onlyImg&&sels.length===1&&(s.type==='poly'||s.type==='path')){
      const v=s.rcv||0;
      h=h.replace('<div class="sec">Effects</div>',
        `<div class="row"><label>Round corners</label><input type="range" data-rc="1" min="0" max="200" step="1" value="${v}"><span class="v">${v}</span></div><div class="sec">Effects</div>`);
    }
    return h;
  };
  const sharp=n=>n.ix===n.x&&n.iy===n.y&&n.ox===n.x&&n.oy===n.y;
  function roundSub(nodes,closed,r){
    const N=nodes.length,out=[];
    for(let i=0;i<N;i++){
      const V=nodes[i],P=nodes[(i-1+N)%N],Q=nodes[(i+1)%N];
      const edge=!closed&&(i===0||i===N-1);
      if(edge||r<=0||!sharp(V)||!sharp(P)&&false){out.push(Object.assign({},V));continue;}
      // neighbours must reach V with straight segments
      const pOk=sharp(V)&&P.ox===P.x&&P.oy===P.y,qOk=Q.ix===Q.x&&Q.iy===Q.y;
      if(!pOk||!qOk){out.push(Object.assign({},V));continue;}
      let ax=P.x-V.x,ay=P.y-V.y,bx=Q.x-V.x,by=Q.y-V.y;
      const l1=Math.hypot(ax,ay),l2=Math.hypot(bx,by);
      if(l1<1e-6||l2<1e-6){out.push(Object.assign({},V));continue;}
      ax/=l1;ay/=l1;bx/=l2;by/=l2;
      const cos=Math.max(-1,Math.min(1,ax*bx+ay*by)),th=Math.acos(cos);
      if(th<0.05||th>Math.PI-0.05){out.push(Object.assign({},V));continue;}
      const t=Math.min(r/Math.tan(th/2),l1/2,l2/2),R=t*Math.tan(th/2),phi=Math.PI-th;
      const L=4/3*Math.tan(phi/4)*R;
      const A={x:V.x+ax*t,y:V.y+ay*t},B={x:V.x+bx*t,y:V.y+by*t};
      out.push({x:A.x,y:A.y,ix:A.x,iy:A.y,ox:A.x-ax*L,oy:A.y-ay*L,smooth:false});
      out.push({x:B.x,y:B.y,ix:B.x-bx*L,iy:B.y-by*L,ox:B.x,oy:B.y,smooth:false});
    }
    return out;
  }
  let snap=null;
  document.getElementById('props').addEventListener('input',e=>{
    const t=e.target;if(!t.dataset||!t.dataset.rc)return;
    const s=getSel();if(!s)return;
    if(!snap||snap.id!==s.id){toPath(s);snap={id:s.id,nodes:clone(s.nodes),closed:s.closed,more:clone(s.more||[])};}
    const r=+t.value;s.rcv=r;
    s.nodes=roundSub(clone(snap.nodes),snap.closed,r);
    if(snap.more.length)s.more=snap.more.map(m=>Object.assign({},m,{nodes:roundSub(clone(m.nodes),m.closed,r)}));
    const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=r;
    render();
  },true);
  document.getElementById('props').addEventListener('change',e=>{
    if(e.target.dataset&&e.target.dataset.rc){snap=null;const s=getSel();if(s)s.rcv=0;commit();renderProps();}
  },true);
})();


/* ===== Eyedropper buttons + PixelLab-style Gradient sheet ===== */
(function(){
  const P=document.getElementById('props');
  const srcColor=(src,key)=>{
    if(key==='stroke')return src.stroke;
    if(src.grad&&src.gs){const st=src.gs.stops.slice().sort((a,b)=>a.o-b.o);return st[0].c;}
    return src.fill;
  };
  /* PixelLab-style colour picker: drag the loupe, see live colour on top, ✎ = type hex, ✓ apply */
  async function pickColor(cb,key,hideEls){
    let cvs;
    const sc=Math.min(2,2400/Math.max(doc.w,doc.h));
    try{cvs=await svgToCanvas(sc,false,false);}catch(err){toast('রঙ পড়া যায়নি');return;}
    const ctx=cvs.getContext('2d',{willReadFrequently:true});
    (hideEls||[]).forEach(x=>x.style.display='none');
    const svgEl=document.getElementById('cv'),r0=svgEl.getBoundingClientRect();
    const hx=n=>n.toString(16).padStart(2,'0');
    const sample=(cx,cy)=>{
      const r=svgEl.getBoundingClientRect(),wx=(cx-r.left-view.x)/view.z-doc.ax,wy=(cy-r.top-view.y)/view.z-doc.ay;
      const px=Math.floor(wx*sc),py=Math.floor(wy*sc);
      if(px<0||py<0||px>=cvs.width||py>=cvs.height)return null;
      const d=ctx.getImageData(px,py,1,1).data;
      if(d[3]===0)return '#ffffff';
      return '#'+hx(d[0])+hx(d[1])+hx(d[2]);
    };
    const bar=document.createElement('div');
    bar.style.cssText='position:fixed;left:0;right:0;top:0;z-index:99;display:flex;align-items:center;gap:8px;padding:10px;background:#14141fee;border-bottom:1px solid #333';
    bar.innerHTML='<div id="pk-sw" style="width:44px;height:44px;border-radius:10px;border:2px solid #fff;background:#fff"></div>'
      +'<input id="pk-hex" value="#ffffff" maxlength="7" spellcheck="false" autocomplete="off" style="flex:1;min-width:0;height:44px;background:#222233;color:#fff;border:1px solid #444;border-radius:10px;padding:0 10px;font-size:16px">'
      +'<button id="pk-pen" class="btn" style="width:44px;height:44px" title="Hex লিখুন">✎</button>'
      +'<button id="pk-x" class="btn red" style="width:44px;height:44px">✕</button>'
      +'<button id="pk-ok" class="btn pri" style="width:44px;height:44px">✓</button>';
    const lp=document.createElement('div');
    let lx=r0.left+r0.width/2,ly=r0.top+r0.height/2;
    lp.style.cssText='position:fixed;z-index:98;width:46px;height:46px;margin:-23px 0 0 -23px;border-radius:50%;border:4px solid #fff;box-shadow:0 0 0 2px #000,0 2px 8px #000a;touch-action:none;background:#fff0';
    lp.innerHTML='<div style="position:absolute;left:50%;top:50%;width:4px;height:4px;margin:-2px;border-radius:50%;background:#000;box-shadow:0 0 0 1px #fff"></div>';
    document.body.appendChild(bar);document.body.appendChild(lp);
    const sw=bar.querySelector('#pk-sw'),hex=bar.querySelector('#pk-hex');
    let cur=null;
    const setC=c=>{cur=c;sw.style.background=c;hex.value=c;lp.style.background=c+'55';};
    const place=()=>{lp.style.left=lx+'px';lp.style.top=ly+'px';const c=sample(lx,ly);if(c)setC(c);};
    place();
    let drag=false;
    lp.addEventListener('pointerdown',e=>{drag=true;lp.setPointerCapture(e.pointerId);e.preventDefault();});
    lp.addEventListener('pointermove',e=>{if(!drag)return;lx=e.clientX;ly=e.clientY;place();});
    lp.addEventListener('pointerup',()=>{drag=false;});
    lp.addEventListener('pointercancel',()=>{drag=false;});
    // tapping the canvas also moves the loupe
    const tap=e=>{if(e.target===lp||bar.contains(e.target))return;};
    hex.addEventListener('input',()=>{const n=normHex(hex.value);if(n){cur=n;sw.style.background=n;lp.style.background=n+'55';}});
    bar.querySelector('#pk-pen').onclick=()=>{hex.focus();hex.select();};
    const end=()=>{bar.remove();lp.remove();(hideEls||[]).forEach(x=>x.style.display='');};
    bar.querySelector('#pk-x').onclick=end;
    bar.querySelector('#pk-ok').onclick=()=>{const n=normHex(hex.value)||cur;end();if(n)cb(n);};
    toast('গোলটা টেনে রঙের উপর নিন, তারপর ✓',2500);
  }
  P.addEventListener('click',e=>{
    const b=e.target.closest&&e.target.closest('[data-ed]');
    if(b){
      e.stopImmediatePropagation();e.preventDefault();
      const key=b.dataset.ed;
      pickColor(c=>{setProp(key,c);if(getSels().length===0&&key in cur)cur[key]=c;render();commit();renderProps();},key);
      return;
    }
    const g=e.target.closest&&e.target.closest('[data-gpop]');
    if(g){e.stopImmediatePropagation();e.preventDefault();openGrad();}
  },true);

  /* ---- PixelLab-style colour picker sheet (wheel + sliders + hex) ---- */
  function hsv2rgb(h,s,v){const f=n=>{const k=(n+h/60)%6;return v-v*s*Math.max(0,Math.min(k,4-k,1));};return [Math.round(f(5)*255),Math.round(f(3)*255),Math.round(f(1)*255)];}
  function rgb2hsv(r,g,b){r/=255;g/=255;b/=255;const mx=Math.max(r,g,b),mn=Math.min(r,g,b),d=mx-mn;let h=0;
    if(d){if(mx===r)h=((g-b)/d)%6;else if(mx===g)h=(b-r)/d+2;else h=(r-g)/d+4;h*=60;if(h<0)h+=360;}
    return [h,mx?d/mx:0,mx];}
  const toHex=(r,g,b)=>'#'+[r,g,b].map(n=>n.toString(16).padStart(2,'0')).join('');
  const fromHex=h=>{const n=normHex(h);return n?[parseInt(n.slice(1,3),16),parseInt(n.slice(3,5),16),parseInt(n.slice(5,7),16)]:null;};
  const CHK='repeating-conic-gradient(#bbb 0 25%,#fff 0 50%) 0 0/14px 14px';
  {const st=document.createElement('style');st.textContent='.cpr input[type=range]{-webkit-appearance:none;appearance:none;display:block;width:100%;height:46px;margin:10px 0;border:2px solid #888;border-radius:4px;background-clip:padding-box;outline:none}.cpr input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:36px;height:36px;border-radius:50%;background:#fff;border:2px solid #666;box-shadow:0 1px 4px #0008}.cpr input[type=range]::-moz-range-thumb{width:34px;height:34px;border-radius:50%;background:#fff;border:2px solid #666}';document.head.appendChild(st);}
  function openColorPicker(init,onLive,onOk,onCancel,alpha0){
    let [h,s,v]=rgb2hsv(...(fromHex(init)||[255,255,255]));let al=alpha0==null?1:alpha0;
    const m=document.createElement('div');
    m.style.cssText='position:fixed;inset:0;background:#000a;z-index:97;display:flex;align-items:flex-end;justify-content:center';
    const W=290;
    m.innerHTML=`<div style="background:#0b0e18;width:100%;max-width:560px;border-radius:24px 24px 0 0;padding:14px;color:#e8e8f5;max-height:95vh;overflow:auto">
      <div style="display:flex;align-items:center;margin-bottom:10px"><b style="flex:1;font-size:18px">Color</b><button class="mini" id="cp-x">✕</button></div>
      <div style="display:flex;align-items:center;gap:8px;margin-bottom:10px">
        <div id="cp-sw" style="width:46px;height:46px;border-radius:50%;border:3px solid #fff"></div>
        <div style="flex:1;min-width:0"><div id="cp-txt" style="font-size:15px;white-space:nowrap;overflow:hidden"></div>
          <input id="cp-hex" maxlength="7" spellcheck="false" autocomplete="off" style="display:none;width:100%;height:38px;background:#222233;color:#fff;border:1px solid #555;border-radius:8px;padding:0 8px;font-size:16px"></div>
        <button class="btn" id="cp-drop" style="width:46px;height:46px" title="Eyedropper">💧</button>
        <button class="btn" id="cp-pen" style="width:46px;height:46px" title="Hex লিখুন">✎</button></div>
      <div style="display:flex;justify-content:center"><div id="cp-wheel" style="position:relative;width:${W}px;height:${W}px;touch-action:none">
        <canvas id="cp-cv" width="${W}" height="${W}" style="border-radius:50%"></canvas>
        <div id="cp-dim" style="position:absolute;inset:0;border-radius:50%;pointer-events:none;background:#000"></div>
        <div id="cp-mk" style="position:absolute;width:22px;height:22px;margin:-11px;border-radius:50%;border:3px solid #fff;box-shadow:0 0 0 1px #000;pointer-events:none"></div></div></div>
      <div class="cpr" style="margin-top:10px"><input type="range" id="cp-s" min="0" max="100"><input type="range" id="cp-v" min="0" max="100"><input type="range" id="cp-a" min="0" max="100"></div>
      <div style="display:flex;gap:8px;margin-top:12px"><button class="btn" id="cp-cancel" style="flex:1;height:48px">Cancel</button><button class="btn pri" id="cp-ok" style="flex:1;height:48px">OK</button></div></div>`;
    document.body.appendChild(m);
    const $q=id=>m.querySelector(id),cv=$q('#cp-cv'),ctx=cv.getContext('2d');
    {const img=ctx.createImageData(W,W),R=W/2;
      for(let y=0;y<W;y++)for(let x=0;x<W;x++){const dx=x+.5-R,dy=y+.5-R,r=Math.hypot(dx,dy);if(r>R)continue;
        const hh=(Math.atan2(dy,dx)*180/Math.PI+360)%360,[a,b,c]=hsv2rgb(hh,r/R,1),i=(y*W+x)*4;img.data[i]=a;img.data[i+1]=b;img.data[i+2]=c;img.data[i+3]=255;}
      ctx.putImageData(img,0,0);}
    const cur=()=>toHex(...hsv2rgb(h,s,v));
    function ui(skipHex){
      const c=cur(),[r,g,b]=hsv2rgb(h,s,v);
      $q('#cp-sw').style.background=`linear-gradient(rgba(${r},${g},${b},${al}),rgba(${r},${g},${b},${al})),${CHK}`;$q('#cp-txt').textContent=`${c.toUpperCase()} - (${Math.round(al*255)},${r},${g},${b})`;
      if(!skipHex)$q('#cp-hex').value=c;
      const R=W/2,a=h*Math.PI/180;$q('#cp-mk').style.left=(R+Math.cos(a)*s*R)+'px';$q('#cp-mk').style.top=(R+Math.sin(a)*s*R)+'px';
      $q('#cp-dim').style.opacity=1-v;
      $q('#cp-s').value=Math.round(s*100);$q('#cp-v').value=Math.round(v*100);
      const full=toHex(...hsv2rgb(h,1,v)),vfull=toHex(...hsv2rgb(h,s,1));
      $q('#cp-s').style.background=`linear-gradient(90deg,${toHex(...hsv2rgb(h,0,v))},${full})`;
      $q('#cp-v').style.background=`linear-gradient(90deg,#000,${vfull})`;
      $q('#cp-a').value=Math.round(al*100);$q('#cp-a').style.background=`linear-gradient(90deg,rgba(${r},${g},${b},0),rgba(${r},${g},${b},1)),${CHK}`;
      onLive&&onLive(c,al);
    }
    const wheel=$q('#cp-wheel');let dr=false;
    const mv=e=>{const rc=wheel.getBoundingClientRect(),R=W/2,dx=e.clientX-rc.left-R,dy=e.clientY-rc.top-R;
      h=(Math.atan2(dy,dx)*180/Math.PI+360)%360;s=Math.min(1,Math.hypot(dx,dy)/R);ui();};
    wheel.addEventListener('pointerdown',e=>{dr=true;wheel.setPointerCapture(e.pointerId);mv(e);e.preventDefault();});
    wheel.addEventListener('pointermove',e=>{if(dr)mv(e);});
    wheel.addEventListener('pointerup',()=>dr=false);
    $q('#cp-s').addEventListener('input',e=>{s=e.target.value/100;ui();});
    $q('#cp-v').addEventListener('input',e=>{v=e.target.value/100;ui();});
    $q('#cp-a').addEventListener('input',e=>{al=e.target.value/100;ui();});
    const hx=$q('#cp-hex');
    $q('#cp-pen').onclick=()=>{hx.style.display=hx.style.display==='none'?'block':'none';$q('#cp-txt').style.display=hx.style.display==='block'?'none':'';if(hx.style.display==='block'){hx.focus();hx.select();}};
    hx.addEventListener('input',()=>{const rgb=fromHex(hx.value);if(rgb){[h,s,v]=rgb2hsv(...rgb);ui(true);}});
    $q('#cp-drop').onclick=()=>{pickColor(c=>{[h,s,v]=rgb2hsv(...fromHex(c));ui();},'fill',[m]);};
    const close=()=>m.remove();
    $q('#cp-ok').onclick=()=>{const c=cur();close();onOk&&onOk(c,al);};
    const cancel=()=>{close();onCancel&&onCancel();};
    $q('#cp-cancel').onclick=cancel;$q('#cp-x').onclick=cancel;
    ui();
  }

  const rgba=t=>{const r=fromHex(t.c)||[0,0,0];return `rgba(${r[0]},${r[1]},${r[2]},${t.a==null?1:t.a})`;};
  function applyShadow(g,k){
    const A={down:90,up:270,right:0,left:180};
    g.stops=[{o:0,c:'#000000',a:0},{o:1,c:'#000000',a:.9}];
    if(k==='vig'){g.t='radial';g.stops=[{o:.45,c:'#000000',a:0},{o:1,c:'#000000',a:.85}];}
    else{g.t='linear';g.a=A[k];}
  }
  window.__applyShadow=applyShadow;
  /* ---- Gradient sheet ---- */
  let modal=null,snap=null;
  const targets=()=>getSels().filter(x=>!['line','image','sym'].includes(x.type));
  function openGrad(){
    const ts=targets();if(!ts.length){toast('আগে একটি shape সিলেক্ট করুন');return;}
    snap=ts.map(s=>({id:s.id,grad:s.grad,gs:s.gs?clone(s.gs):undefined,fill:s.fill,fill2:s.fill2}));
    const s=ts[0];ensureGs(s);s.grad=true;gsSync(s);render();
    modal=document.createElement('div');
    modal.style.cssText='position:fixed;inset:0;background:#0009;z-index:95;display:flex;align-items:flex-end;justify-content:center';
    document.body.appendChild(modal);
    modal.addEventListener('input',onIn);modal.addEventListener('click',onClk);
    draw();
  }
  function closeGrad(ok){
    if(!modal)return;
    if(!ok&&snap)snap.forEach(o=>{const s=byId(o.id);if(!s)return;s.grad=o.grad;if(o.gs)s.gs=o.gs;else delete s.gs;s.fill=o.fill;s.fill2=o.fill2;});
    modal.remove();modal=null;snap=null;
    if(ok)commit();render();renderProps();
  }
  function draw(){
    const s=targets()[0],g=ensureGs(s);
    const css=g.stops.slice().sort((a,b)=>a.o-b.o).map(t=>`${rgba(t)} ${Math.round(t.o*100)}%`).join(',');
    modal.innerHTML=`<div style="background:#14141f;width:100%;max-width:560px;border-radius:20px 20px 0 0;padding:14px;max-height:88vh;overflow:auto;color:#e8e8f5">
      <div style="display:flex;align-items:center;margin-bottom:10px"><b style="flex:1;font-size:17px">Gradient</b><button class="mini" data-g="x">✕</button></div>
      <div id="gm-prev" style="height:70px;border-radius:12px;border:1px solid #333;background:${g.t==='radial'?'radial-gradient(circle,':'linear-gradient('+(g.a+90)+'deg,'}${css}),${CHK}"></div>
      <div style="display:flex;gap:8px;margin:12px 0">
        <button class="btn ${g.t==='linear'?'pri':''}" style="flex:1" data-g="lin">Linear</button>
        <button class="btn ${g.t==='radial'?'pri':''}" style="flex:1" data-g="rad">Radial</button></div>
      <div style="display:flex;gap:6px;flex-wrap:wrap;margin-bottom:8px"><span style="font-size:13px;color:#aab;align-self:center">Shadow:</span>${[['down','⬇ নিচে'],['up','⬆ উপরে'],['right','➡ ডানে'],['left','⬅ বামে'],['vig','◉ Vignette']].map(([k,l])=>`<button class="btn sm" data-g="sh" data-k="${k}">${l}</button>`).join('')}</div>
      ${g.t==='linear'?`<div class="row"><label>Angle</label><input type="range" data-gm="a" min="0" max="360" value="${g.a}"><span class="v">${Math.round(g.a)}°</span></div>`:''}
      <div style="margin-top:8px">${g.stops.map((t,i)=>`<div class="row" style="margin-bottom:8px;gap:6px">
        <button data-g="pick" data-i="${i}" style="width:44px;height:40px;border-radius:10px;border:2px solid #fff;background:linear-gradient(${rgba(t)},${rgba(t)}),${CHK}"></button>
        <input type="range" data-gm="o" data-i="${i}" min="0" max="100" value="${Math.round(t.o*100)}" style="flex:1"><span class="v" style="min-width:36px">${Math.round(t.o*100)}%</span>
        <button class="mini" data-g="drop" data-i="${i}" title="Eyedropper">💧</button>
        ${g.stops.length>2?`<button class="mini" data-g="del" data-i="${i}">🗑</button>`:''}</div>`).join('')}</div>
      <div style="display:flex;gap:8px;margin:6px 0 12px"><button class="btn" style="flex:1" data-g="add">＋ Color</button><button class="btn" style="flex:1" data-g="rev">⇄ Reverse</button></div>
      <div style="display:flex;gap:8px"><button class="btn" style="flex:1;height:46px" data-g="cancel">Cancel</button><button class="btn pri" style="flex:1;height:46px" data-g="ok">OK</button></div></div>`;
  }
  function sync(){const s=targets()[0];gsSync(s);render();}
  function onIn(e){
    const t=e.target,k=t.dataset.gm;if(!k)return;
    const s=targets()[0],g=ensureGs(s),i=+t.dataset.i;
    if(k==='a'){g.a=parseFloat(t.value);}
    else if(k==='c')g.stops[i].c=t.value;
    else if(k==='o')g.stops[i].o=parseFloat(t.value)/100;
    sync();
    const css=g.stops.slice().sort((a,b)=>a.o-b.o).map(x=>`${rgba(x)} ${Math.round(x.o*100)}%`).join(',');
    const pv=modal.querySelector('#gm-prev');if(pv)pv.style.background=(g.t==='radial'?`radial-gradient(circle,${css})`:`linear-gradient(${g.a+90}deg,${css})`)+','+CHK;
    const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=k==='a'?Math.round(g.a)+'°':t.value+'%';
  }
  function onClk(e){
    const b=e.target.closest('[data-g]');if(!b)return;
    const a=b.dataset.g,s=targets()[0],g=ensureGs(s),i=+b.dataset.i;
    if(a==='ok'){closeGrad(true);return;}
    if(a==='cancel'||a==='x'){closeGrad(false);return;}
    if(a==='pick'){const old=g.stops[i].c,olda=g.stops[i].a;modal.style.display='none';
      openColorPicker(old,(c,al)=>{g.stops[i].c=c;g.stops[i].a=al;sync();},()=>{modal.style.display='';draw();},()=>{g.stops[i].c=old;g.stops[i].a=olda;sync();modal.style.display='';draw();},olda==null?1:olda);return;}
    if(a==='sh'){applyShadow(g,b.dataset.k);sync();draw();return;}
    if(a==='lin')g.t='linear';else if(a==='rad')g.t='radial';
    else if(a==='rev')g.stops.forEach(t=>t.o=1-t.o);
    else if(a==='del'){if(g.stops.length>2)g.stops.splice(i,1);}
    else if(a==='add'){
      const st=g.stops.slice().sort((p,q)=>p.o-q.o);let bi=0,bd=0;
      for(let j=0;j<st.length-1;j++){const d=st[j+1].o-st[j].o;if(d>bd){bd=d;bi=j;}}
      g.stops.push({o:(st[bi].o+st[bi+1].o)/2,c:st[bi].c});
    }else if(a==='drop'){
      pickColor(c=>{g.stops[i].c=c;sync();draw();},'fill',[modal]);return;
    }
    sync();draw();
  }
})();


/* ===== Gradient shadow overlay for images / shapes ===== */
(function(){
  const oldFx=window.strokeFx;
  window.strokeFx=function(s,onlyImg){
    let h=oldFx(s,onlyImg);
    if(getSels().length===1)h=`<div class="row full"><button class="btn pri" style="flex:1" data-shadow="1">▓ Gradient Shadow যোগ করুন</button></div>`+h;
    return h;
  };
  document.getElementById('props').addEventListener('click',e=>{
    const b=e.target.closest&&e.target.closest('[data-shadow]');if(!b)return;
    e.stopImmediatePropagation();e.preventDefault();
    const s=getSel();if(!s)return;
    const bb=bboxOf(s);
    const r=Object.assign(base('rect'),{type:'rect',x:bb.x,y:bb.y,w:bb.w,h:bb.h,r:0,fillOn:true,grad:true,sw:0,op:1,name:'Shadow '+s.id});
    r.gs={t:'linear',a:90,stops:[]};window.__applyShadow(r.gs,'down');
    r.fill='#000000';r.fill2='#000000';
    const i=doc.shapes.indexOf(s);doc.shapes.splice(i+1,0,r);
    selIds=[r.id];commit();render();renderProps();updateBars();
    toast('Shadow তৈরি — ◧✎ চেপে দিক/গাঢ়ত্ব বদলান',2800);
  },true);
})();


/* ===== Text customisation: character extras, change case, create outlines, warp ===== */
(function(){
  /* --- extra Character / Paragraph controls --- */
  const oldT=window.typoUI;
  window.typoUI=function(s){
    let h=oldT(s);
    const ck=(k,l)=>`<label class="chip" style="display:inline-flex;align-items:center;gap:4px;margin:2px 6px 2px 0"><input type="checkbox" data-k="${k}" ${s[k]?'checked':''}>${l}</label>`;
    h+=`<div class="sec">Character</div><div class="row full" style="flex-wrap:wrap">${ck('ul','<u>U</u>nderline')}${ck('st','<s>S</s>trike')}${ck('sc','Small caps')}</div>`
      +rng('Baseline shift','bs',-80,80,1,s.bs||0)+rng('First-line indent','ind',0,300,1,s.ind||0)
      +`<div class="sec">Change case</div><div class="acts full"><button class="btn" data-tcase="up">AB</button><button class="btn" data-tcase="low">ab</button><button class="btn" data-tcase="title">Ab</button></div>`
      +`<div class="sec">Convert</div><div class="acts full"><button class="btn pri" data-tout="1">⬡ Create Outlines</button></div>`;
    return h;
  };
  /* --- outlines via high-res alpha contour --- */
  function outlineText(s){
    const lines=String(s.text).split('\n'),lh=s.size*(s.lh||1.2),W=Math.max(textW(s),s.size)+(s.ind||0);
    const pad=s.size*.6,x0=s.x-pad,y0=s.y-s.size*1.2-pad-(s.bs>0?s.bs:0),
      bw=W+pad*2+(s.ls||0)*2,bh=(lines.length-1)*lh+s.size*1.8+pad*2+Math.abs(s.bs||0);
    const k=Math.max(1,Math.min(10,1500/Math.max(bw,bh)));
    const cw=Math.ceil(bw*k),ch=Math.ceil(bh*k);
    const cv=document.createElement('canvas');cv.width=cw;cv.height=ch;
    const x=cv.getContext('2d',{willReadFrequently:true});
    const fam=ffam(s.font).replace(/&apos;/g,"'");
    x.font=`${s.fi?'italic ':''}${s.fw&&s.fw!=='normal'?s.fw+' ':''}${s.size*k}px ${fam}`;
    try{x.letterSpacing=((s.ls||0)*k)+'px';}catch(e){}
    try{if(s.sc)x.fontVariantCaps='small-caps';}catch(e){}
    x.fillStyle='#000';x.textBaseline='alphabetic';
    lines.forEach((ln,i)=>{
      let w=x.measureText(ln).width/k,lx=s.x+(i===0?(s.ind||0):0);
      if(s.ta==='middle')lx=s.x+textW(s)/2-w/2;else if(s.ta==='end')lx=s.x+textW(s)-w;
      const ly=s.y+i*lh-(s.bs||0);
      x.fillText(ln,(lx-x0)*k,(ly-y0)*k);
      if(s.ul)x.fillRect((lx-x0)*k,(ly+s.size*.1-y0)*k,w*k,Math.max(1,s.size*.07*k));
      if(s.st)x.fillRect((lx-x0)*k,(ly-s.size*.3-y0)*k,w*k,Math.max(1,s.size*.07*k));
    });
    const d=x.getImageData(0,0,cw,ch).data,F=new Float32Array(cw*ch);
    for(let i=0;i<F.length;i++)F[i]=d[i*4+3]/255;
    const subs=[];
    fieldToLoops(F,cw,ch).forEach(loop=>{
      if(loopArea(loop)<4*k)return;
      let pts=simplifyClosed(loop,.7);if(pts.length<3)return;
      pts=mergeClose(pts,Math.max(2,k*.5));if(pts.length<3)return;
      pts=pts.map(p=>[x0+p[0]/k,y0+p[1]/k]);
      subs.push({nodes:smoothNodes(pts,true,.12,50),closed:true});
    });
    if(!subs.length)return null;
    const ns=base('path',{nodes:subs[0].nodes,closed:true,more:subs.slice(1)});
    if(!ns.more.length)delete ns.more;
    ['fill','fill2','fillOn','grad','gs','pat','stroke','sw','op','dash','cap','join','sh','blur','blend','gid'].forEach(q=>{if(s[q]!==undefined)ns[q]=clone(s[q]);});
    if(s.m)ns.m=clone(s.m);
    ns.name='Outlines '+ns.id;
    return ns;
  }
  window.outlineText=outlineText;
  /* --- warp --- */
  function subdiv(nodes,closed,maxLen){
    const n=nodes.length,segs=closed?n:n-1,res=nodes.map(nd=>Object.assign({},nd)),list=[];
    for(let i=0;i<segs;i++){
      const a=res[i],b=res[(i+1)%n];
      let P0=[a.x,a.y],C1=[a.ox,a.oy],C2=[b.ix,b.iy];const P3=[b.x,b.y];
      const L=Math.hypot(P3[0]-P0[0],P3[1]-P0[1])+Math.hypot(C1[0]-P0[0],C1[1]-P0[1])+Math.hypot(P3[0]-C2[0],P3[1]-C2[1]);
      const m=Math.max(1,Math.min(40,Math.ceil(L/maxLen))),pcs=[];
      for(let q=0;q<m;q++){
        const t=1/(m-q),lp=(u,v)=>[u[0]+(v[0]-u[0])*t,u[1]+(v[1]-u[1])*t];
        const a1=lp(P0,C1),b1=lp(C1,C2),c1=lp(C2,P3),a2=lp(a1,b1),b2=lp(b1,c1),mid=lp(a2,b2);
        pcs.push({p0:P0,c1:a1,c2:a2,p3:mid});P0=mid;C1=b2;C2=c1;
      }
      list.push(a);
      for(let q=1;q<m;q++)list.push({x:pcs[q].p0[0],y:pcs[q].p0[1],ix:pcs[q-1].c2[0],iy:pcs[q-1].c2[1],ox:pcs[q].c1[0],oy:pcs[q].c1[1],smooth:true});
      a.ox=pcs[0].c1[0];a.oy=pcs[0].c1[1];
      b.ix=pcs[m-1].c2[0];b.iy=pcs[m-1].c2[1];
    }
    if(!closed)list.push(res[n-1]);
    return list;
  }
  const FN={
    arc:(u,v,a,B)=>[0,-a*B.w*.35*(1-(2*u-1)**2)],
    wave:(u,v,a,B)=>[0,a*B.h*.9*Math.sin(2*Math.PI*u)],
    flag:(u,v,a,B)=>[0,a*B.h*.6*Math.sin(2*Math.PI*u+v*1.2)],
    rise:(u,v,a,B)=>[0,-a*B.h*(u-.5)*1.2],
    bulge:(u,v,a,B)=>[0,(v-.5)*B.h*a*.8*(1-(2*u-1)**2)],
    squeeze:(u,v,a,B)=>[-(u-.5)*B.w*a*.6*(1-(2*v-1)**2),0],
  };
  function warpSel(){
    const sels=getSels();if(!sels.length){toast('আগে shape বা টেক্সট সিলেক্ট করুন');return;}
    const style=opt.warpS||'arc',a=(opt.warpA==null?50:opt.warpA)/100;
    const out=[];
    for(const s0 of sels){
      let s=s0;
      if(s.type==='image'||s.type==='sym'){out.push(s);continue;}
      if(s.type==='text'){const o=outlineText(s);if(!o){out.push(s);continue;}
        const i=doc.shapes.indexOf(s);doc.shapes[i]=o;s=o;}
      else toPath(s);
      if(s.type!=='path'){out.push(s);continue;}
      if(s.m){xfNodes(s.nodes,s.m);(s.more||[]).forEach(m=>xfNodes(m.nodes,s.m));delete s.m;}
      out.push(s);
    }
    const B=unionBox(out.filter(s=>s.nodes));if(!B||!B.w||!B.h)return;
    const maxLen=Math.max(2,Math.max(B.w,B.h)/28);
    out.forEach(s=>{
      if(!s.nodes)return;
      const subs=[{nodes:s.nodes,closed:s.closed!==false}].concat((s.more||[]).map(m=>({nodes:m.nodes,closed:m.closed!==false})));
      const res=subs.map(sp=>{
        const nn=subdiv(sp.nodes.map(n=>Object.assign({},n)),sp.closed,maxLen);
        nn.forEach(n=>{
          for(const [kx,ky] of [['x','y'],['ix','iy'],['ox','oy']]){
            const u=(n[kx]-B.x)/B.w,v=(n[ky]-B.y)/B.h,[dx,dy]=FN[style](u,v,a,B);
            n[kx]+=dx;n[ky]+=dy;
          }
          n.smooth=true;
        });
        return {nodes:nn,closed:sp.closed};
      });
      s.nodes=res[0].nodes;s.closed=res[0].closed;
      if(res.length>1)s.more=res.slice(1);
    });
    selIds=out.map(s=>s.id);commit();render();renderProps();updateBars();
    toast('Warp প্রয়োগ হয়েছে — Undo দিয়ে ফেরত যায়',2500);
  }
  /* --- warp UI inside strokeFx --- */
  const oldFx2=window.strokeFx;
  window.strokeFx=function(s,onlyImg){
    let h=oldFx2(s,onlyImg);
    if(!onlyImg&&getSels().length){
      const S=opt.warpS||'arc',A=opt.warpA==null?50:opt.warpA;
      h+=`<div class="sec">Warp (বাঁকানো)</div>
       <div class="row"><label>Style</label><select data-o="warpS">${[['arc','Arc'],['wave','Wave'],['flag','Flag'],['rise','Rise'],['bulge','Bulge'],['squeeze','Squeeze']].map(([v,l])=>`<option value="${v}" ${S===v?'selected':''}>${l}</option>`).join('')}</select></div>
       ${orng('Bend','warpA',-100,100,1)}
       <div class="acts full"><button class="btn pri" data-warp="1">Warp প্রয়োগ</button></div>`;
    }
    return h;
  };
  /* --- click handlers --- */
  document.getElementById('props').addEventListener('click',e=>{
    const t=e.target.closest&&e.target.closest('[data-tcase],[data-tout],[data-warp]');if(!t)return;
    e.stopImmediatePropagation();e.preventDefault();
    if(t.dataset.warp){warpSel();return;}
    const texts=getSels().filter(s=>s.type==='text');
    if(!texts.length){toast('আগে টেক্সট সিলেক্ট করুন');return;}
    if(t.dataset.tcase){
      const f={up:x=>x.toUpperCase(),low:x=>x.toLowerCase(),title:x=>x.toLowerCase().replace(/(^|[\s\-_(])(\p{L})/gu,(m,a,b)=>a+b.toUpperCase())}[t.dataset.tcase];
      texts.forEach(s=>{s.text=f(String(s.text));});
      commit();render();renderProps();return;
    }
    if(t.dataset.tout){
      const ids=[];
      texts.forEach(s=>{const o=outlineText(s);if(!o)return;const i=doc.shapes.indexOf(s);doc.shapes[i]=o;ids.push(o.id);});
      if(!ids.length){toast('Outline বানানো যায়নি');return;}
      selIds=ids;commit();render();renderProps();updateBars();
      toast('টেক্সট এখন এডিটযোগ্য পাথ — ✎ Edit Path দিয়ে এডিট করুন',3000);
    }
  },true);
})();

;
/* ==== adv.js ==== */
'use strict';
/* ===== Illustra advanced: pathfinder, shape builder, blob merge, trace, bg remove, import, init ===== */

/* ---------- paper.js (boolean path ops) ---------- */
let paperP=null;
function loadPaper(){
  if(window.paper&&window.paper.Path&&paper.project)return Promise.resolve(window.paper);
  if(paperP)return paperP;
  const urls=['https://cdn.jsdelivr.net/npm/paper@0.12.17/dist/paper-core.min.js',
              'https://cdnjs.cloudflare.com/ajax/libs/paper.js/0.12.17/paper-core.min.js',
              'https://unpkg.com/paper@0.12.17/dist/paper-core.min.js'];
  paperP=new Promise((res,rej)=>{
    let i=0;
    const next=()=>{
      if(window.paper&&window.paper.Path){try{paper.setup(document.createElement('canvas'));}catch(e){}res(window.paper);return;}
      if(i>=urls.length){paperP=null;rej(new Error('paper load failed'));return;}
      const sc=document.createElement('script');sc.src=urls[i++];sc.onload=next;sc.onerror=next;document.head.appendChild(sc);
    };
    next();
  });
  return paperP;
}
const NOBOOL=['text','image','line','sym'];
function pathSubs(s){
  const c=clone(s);toPath(c);
  if(c.type!=='path')return null;
  return [{nodes:c.nodes,closed:c.closed},...(c.more||[])];
}
function paperItem(subs){
  const mk=sp=>new paper.Path({segments:sp.nodes.map(n=>new paper.Segment(new paper.Point(n.x,n.y),new paper.Point(n.ix-n.x,n.iy-n.y),new paper.Point(n.ox-n.x,n.oy-n.y))),closed:true,insert:false});
  if(subs.length===1)return mk(subs[0]);
  return new paper.CompoundPath({children:subs.map(mk),fillRule:'evenodd',insert:false});
}
function paperSubs(item){
  const arr=item.className==='CompoundPath'?item.children:[item],out=[];
  arr.forEach(p=>{
    if(!p.segments||p.segments.length<2)return;
    out.push({closed:true,nodes:p.segments.map(sg=>({x:sg.point.x,y:sg.point.y,ix:sg.point.x+sg.handleIn.x,iy:sg.point.y+sg.handleIn.y,ox:sg.point.x+sg.handleOut.x,oy:sg.point.y+sg.handleOut.y,smooth:false}))});
  });
  return out;
}
function makeFromSubs(subs,src){
  const ns=base('path',{nodes:subs[0].nodes,closed:true,more:subs.slice(1)});
  if(!ns.more.length)delete ns.more;
  Object.assign(ns,{fill:src.fill,fill2:src.fill2,grad:src.grad,fillOn:src.fillOn,stroke:src.stroke,sw:src.sw,op:src.op});
  return ns;
}
function sourcesZ(){
  const set=new Set(getSels().filter(s=>!NOBOOL.includes(s.type)));
  return doc.shapes.filter(s=>set.has(s));
}
function replaceShapes(list,result){
  const set=new Set(list),topS=list[list.length-1];
  const news=result.map(r=>makeFromSubs(r.subs,r.src));
  if(news.length>1){const g=doc.gnext++;news.forEach(n=>{n.gid=g;});}
  const out=[];
  doc.shapes.forEach(s=>{if(!set.has(s))out.push(s);else if(s===topS)out.push(...news);});
  doc.shapes=out;selIds=news.map(n=>n.id);
  commit();
}
function computeFaces(list,items){
  const EPS=0.5;let faces=[];
  list.forEach((s,i)=>{
    const it=items[i],next=[];let rest=it;
    faces.forEach(f=>{
      const inter=f.item.intersect(it,{insert:false}),diff=f.item.subtract(it,{insert:false});
      if(Math.abs(inter.area)>EPS)next.push({item:inter,src:i});
      if(Math.abs(diff.area)>EPS)next.push({item:diff,src:f.src});
      rest=rest.subtract(f.item,{insert:false});
    });
    if(Math.abs(rest.area)>EPS)next.push({item:rest,src:i});
    faces=next;
  });
  return faces;
}
async function needPaper(){
  try{await loadPaper();return true;}
  catch(e){toast('Pathfinder লাইব্রেরি লোড হয়নি — ইন্টারনেট চেক করে আবার চেষ্টা করুন',3500);return false;}
}
async function pathfinder(op){
  const list=sourcesZ();
  if(list.length<2){toast('২+ shape সিলেক্ট করুন (টেক্সট/ছবি/লাইন বাদে)');return;}
  if(!(await needPaper()))return;
  try{
    const items=list.map(s=>paperItem(pathSubs(s)));
    let result;
    if(op==='divide'){
      result=computeFaces(list,items).map(f=>({subs:paperSubs(f.item),src:list[f.src]}));
    }else{
      let r=items[0];
      for(let i=1;i<items.length;i++){
        r=op==='minus'?r.subtract(items[i],{insert:false}):op==='unite'?r.unite(items[i],{insert:false}):op==='intersect'?r.intersect(items[i],{insert:false}):r.exclude(items[i],{insert:false});
      }
      result=[{subs:paperSubs(r),src:op==='minus'?list[0]:list[list.length-1]}];
    }
    result=result.filter(r=>r.subs.length);
    if(!result.length){toast('ফলাফল ফাঁকা হয়েছে');return;}
    replaceShapes(list,result);fullRender();
  }catch(err){toast('Pathfinder ব্যর্থ: '+err.message,3500);}
}

/* ---------- shape builder ---------- */
async function startBuilder(){
  const list=sourcesZ();
  if(list.length<2){toast('আগে ২+ shape সিলেক্ট করুন, তারপর Shape Builder চালান',3000);setTool('select');return;}
  toast('প্রস্তুত হচ্ছে…',1500);
  if(!(await needPaper())){setTool('select');return;}
  if(tool!=='builder')return;
  try{
    const items=list.map(s=>paperItem(pathSubs(s)));
    const faces=computeFaces(list,items).map(f=>({item:f.item,subs:paperSubs(f.item),src:f.src,fill:list[f.src].fill}));
    sb={faces,touched:new Set(),list,ids:new Set(list.map(s=>s.id))};
    render();updateBars();
    toast('একাধিক অংশের উপর দিয়ে টেনে Merge/Erase করুন, শেষে ✓ Apply',3500);
  }catch(err){toast('Shape Builder ব্যর্থ: '+err.message,3500);setTool('select');}
}
function sbHit(p){
  const pt=new paper.Point(p.x,p.y);
  for(let i=sb.faces.length-1;i>=0;i--)if(sb.faces[i].item.contains(pt))return i;
  return -1;
}
function sbTouch(p){const i=sbHit(p);if(i>=0&&!sb.touched.has(i)){sb.touched.add(i);renderOverlay();}}
function sbDown(p){action={type:'sb'};sbTouch(p);}
function sbMove(p){if(sb)sbTouch(p);}
function sbUp(){
  if(!sb||!sb.touched.size)return;
  const idxs=[...sb.touched].sort((a,b)=>a-b);
  if(opt.sbMode==='erase'){
    sb.faces=sb.faces.filter((_,i)=>!sb.touched.has(i));
  }else if(idxs.length>1){
    try{
      let r=sb.faces[idxs[0]].item;
      for(let k=1;k<idxs.length;k++)r=r.unite(sb.faces[idxs[k]].item,{insert:false});
      const top=idxs.reduce((m,i)=>sb.faces[i].src>sb.faces[m].src?i:m,idxs[0]);
      const nf={item:r,subs:paperSubs(r),src:sb.faces[top].src,fill:sb.faces[top].fill};
      sb.faces=sb.faces.filter((_,i)=>!sb.touched.has(i));sb.faces.push(nf);
    }catch(e){toast('Merge ব্যর্থ');}
  }
  sb.touched=new Set();renderOverlay();
}
function applyBuilder(){
  if(!sb)return;
  const list=sb.list,result=sb.faces.filter(f=>f.subs.length).map(f=>({subs:f.subs,src:list[f.src]}));
  sb=null;
  if(result.length)replaceShapes(list,result);
  else{const set=new Set(list);doc.shapes=doc.shapes.filter(s=>!set.has(s));selIds=[];commit();}
  tool='select';renderTools();fullRender();
}
function cancelBuilder(){
  sb=null;if(tool==='builder')tool='select';
  renderTools();render();renderProps();updateBars();
}

/* ---------- blob brush merge ---------- */
async function mergeBlob(s){
  try{await loadPaper();}catch(e){return;}
  try{
    let it=paperItem(pathSubs(s));
    try{const r=it.resolveCrossings?it.resolveCrossings():null;if(r)it=r;}catch(e){}
    const sb0=bboxOf(s),removed=new Set();
    doc.shapes.filter(o=>o!==s&&o.blob&&o.vis&&o.fill===s.fill).forEach(v=>{
      const vb=bboxOf(v);
      if(!sb0||!vb||vb.x>sb0.x+sb0.w||vb.x+vb.w<sb0.x||vb.y>sb0.y+sb0.h||vb.y+vb.h<sb0.y)return;
      const iv=paperItem(pathSubs(v));
      const p0=pathSubs(s)[0].nodes[0],q0=pathSubs(v)[0].nodes[0];
      const touching=it.getIntersections(iv).length>0||iv.contains(new paper.Point(p0.x,p0.y))||it.contains(new paper.Point(q0.x,q0.y));
      if(touching){it=it.unite(iv,{insert:false});removed.add(v);}
    });
    if(removed.size){
      const ns=paperSubs(it);
      if(ns.length){
        s.nodes=ns[0].nodes;s.closed=true;
        if(ns.length>1)s.more=ns.slice(1);else delete s.more;
        doc.shapes=doc.shapes.filter(x=>!removed.has(x));
        selIds=[s.id];
      }
    }
  }catch(e){}
}

/* ---------- image helpers ---------- */
const tick=()=>new Promise(r=>setTimeout(r,30));
function loadImage(src){return new Promise((res,rej)=>{const i=new Image();i.onload=()=>res(i);i.onerror=rej;i.src=src;});}
function selImage(){
  const s=getSel();
  if(!s||s.type!=='image'){toast('আগে একটি ছবি সিলেক্ট করুন');return null;}
  return s;
}

/* ---------- image trace ---------- */
function maskToLoops(mask,w,h){
  const W=w+1,out=new Map();
  const addE=(x1,y1,x2,y2)=>{const k=y1*W+x1;let a=out.get(k);if(!a){a=[];out.set(k,a);}a.push(y2*W+x2);};
  const at=(x,y)=>x>=0&&y>=0&&x<w&&y<h&&mask[y*w+x];
  for(let y=0;y<h;y++)for(let x=0;x<w;x++){
    if(!mask[y*w+x])continue;
    if(!at(x,y-1))addE(x,y,x+1,y);
    if(!at(x+1,y))addE(x+1,y,x+1,y+1);
    if(!at(x,y+1))addE(x+1,y+1,x,y+1);
    if(!at(x-1,y))addE(x,y+1,x,y);
  }
  const loops=[];
  for(const [k0,arr0] of out){
    while(arr0.length){
      const loop=[];let k=k0,guard=0;
      while(guard++<5e6){
        const arr=out.get(k);if(!arr||!arr.length)break;
        const nk=arr.pop();loop.push(k);k=nk;if(k===k0)break;
      }
      if(loop.length>=4)loops.push(loop.map(k=>[k%W,(k/W)|0]));
    }
  }
  return loops;
}
function dropCollinear(pts){
  const n=pts.length,out=[];
  for(let i=0;i<n;i++){
    const a=pts[(i+n-1)%n],b=pts[i],c=pts[(i+1)%n];
    if((b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0])!==0)out.push(b);
  }
  return out;
}
function simplifyClosed(pts,tol){
  const n=pts.length;if(n<=4)return pts;
  let f=0,fd=-1;
  for(let i=1;i<n;i++){const d=(pts[i][0]-pts[0][0])**2+(pts[i][1]-pts[0][1])**2;if(d>fd){fd=d;f=i;}}
  const A=dpIdx(pts,tol,0,f);
  const rest=pts.slice(f).concat([pts[0]]);
  const B=dpIdx(rest,tol).map(i=>f+i).filter(i=>i<n&&i!==f);
  return [...new Set([...A,...B])].sort((a,b)=>a-b).map(i=>pts[i]);
}
const loopArea=p=>{let a=0;for(let i=0;i<p.length;i++){const q=p[(i+1)%p.length];a+=p[i][0]*q[1]-q[0]*p[i][1];}return Math.abs(a)/2;};
function maskToSubs(mask,w,h,map){
  const subs=[];
  maskToLoops(mask,w,h).forEach(loop=>{
    if(loopArea(loop)<opt.speckle)return;
    let pts=dropCollinear(loop);
    if(pts.length<3)return;
    pts=simplifyClosed(pts,opt.simp);
    if(pts.length<3)return;
    pts=pts.map(map);
    subs.push({nodes:smoothNodes(pts,true,opt.smooth/6,60),closed:true});
  });
  return subs;
}
function kmeans(px,k){
  const n=px.length/3;if(!n)return {centers:[[255,255,255]],labels:new Uint8Array(0)};
  // weighted colour histogram (5 bits/channel) so tiny anti-alias shades don't become clusters
  const H=new Map();
  for(let i=0;i<n;i++){const r=px[i*3],g=px[i*3+1],b=px[i*3+2],key=((r>>3)<<10)|((g>>3)<<5)|(b>>3);
    let e=H.get(key);if(!e){e=[0,0,0,0];H.set(key,e);}e[0]+=r;e[1]+=g;e[2]+=b;e[3]++;}
  let bins=[...H.values()].map(e=>({c:[e[0]/e[3],e[1]/e[3],e[2]/e[3]],w:e[3]}));
  const minW=Math.max(2,n*0.002);
  const big=bins.filter(b=>b.w>=minW);if(big.length>=k)bins=big;
  bins.sort((p,q)=>q.w-p.w);
  const dist=(p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2+(p[2]-q[2])**2;
  const centers=[bins[0].c.slice()];
  while(centers.length<k&&centers.length<bins.length){
    let bi=0,bd=-1;
    bins.forEach((b,i)=>{let md=1e18;centers.forEach(c=>{const d=dist(b.c,c);if(d<md)md=d;});const sc=md*Math.sqrt(b.w);if(sc>bd){bd=sc;bi=i;}});
    centers.push(bins[bi].c.slice());
  }
  const nearestC=c3=>{let bi=0,bd=1e18;for(let c=0;c<centers.length;c++){const d=dist(c3,centers[c]);if(d<bd){bd=d;bi=c;}}return bi;};
  for(let it=0;it<10;it++){
    const sum=centers.map(()=>[0,0,0,0]);
    bins.forEach(b=>{const c=nearestC(b.c);sum[c][0]+=b.c[0]*b.w;sum[c][1]+=b.c[1]*b.w;sum[c][2]+=b.c[2]*b.w;sum[c][3]+=b.w;});
    sum.forEach((s,c)=>{if(s[3])centers[c]=[s[0]/s[3],s[1]/s[3],s[2]/s[3]];});
  }
  const labels=new Uint8Array(n);
  for(let i=0;i<n;i++)labels[i]=nearestC([px[i*3],px[i*3+1],px[i*3+2]]);
  return {centers,labels};
}
const hex2=v=>Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0');
const rgbHex=(r,g,b)=>'#'+hex2(r)+hex2(g)+hex2(b);
/* smooth sub-pixel contours (marching squares on a blurred field) */
function fieldToLoops(F,w,h){
  const Wp=w+2,Hp=h+2,P=new Float32Array(Wp*Hp);
  for(let y=0;y<h;y++)for(let x=0;x<w;x++)P[(y+1)*Wp+x+1]=F[y*w+x];
  const nxt=new Map(),pos=new Map();
  const hk=(x,y)=>(y*Wp+x)*2,vk=(x,y)=>(y*Wp+x)*2+1;
  const setP=(k,px,py)=>{if(!pos.has(k))pos.set(k,[px,py]);};
  for(let y=0;y<Hp-1;y++)for(let x=0;x<Wp-1;x++){
    const a=P[y*Wp+x],b=P[y*Wp+x+1],c=P[(y+1)*Wp+x+1],d=P[(y+1)*Wp+x];
    const idx=(a>=.5?1:0)|(b>=.5?2:0)|(c>=.5?4:0)|(d>=.5?8:0);
    if(idx===0||idx===15)continue;
    const T=hk(x,y),B=hk(x,y+1),L=vk(x,y),R=vk(x+1,y);
    const ens=k=>{
      if(pos.has(k))return;
      if(k===T)setP(T,x+(.5-a)/(b-a)-.5,y-.5);
      else if(k===B)setP(B,x+(.5-d)/(c-d)-.5,y+.5);
      else if(k===L)setP(L,x-.5,y+(.5-a)/(d-a)-.5);
      else setP(R,x+.5,y+(.5-b)/(c-b)-.5);
    };
    const add=(f,t)=>{ens(f);ens(t);nxt.set(f,t);};
    switch(idx){
      case 1:add(L,T);break;case 2:add(T,R);break;case 4:add(R,B);break;case 8:add(B,L);break;
      case 3:add(L,R);break;case 6:add(T,B);break;case 12:add(R,L);break;case 9:add(B,T);break;
      case 5:add(L,T);add(R,B);break;case 10:add(T,R);add(B,L);break;
      case 7:add(L,B);break;case 11:add(B,R);break;case 13:add(R,T);break;case 14:add(T,L);break;
    }
  }
  const seen=new Set(),loops=[];
  for(const k0 of nxt.keys()){
    if(seen.has(k0))continue;
    const loop=[];let k=k0,ok=false;
    while(k!==undefined&&!seen.has(k)){seen.add(k);loop.push(pos.get(k));k=nxt.get(k);if(k===k0){ok=true;break;}}
    if(ok&&loop.length>=3)loops.push(loop);
  }
  return loops;
}
function mergeClose(pts,dmin){
  let p=pts.slice(),ch=true,guard=0;
  while(ch&&p.length>4&&guard++<200){
    ch=false;
    for(let i=0;i<p.length&&p.length>4;i++){
      const q=p[(i+1)%p.length];
      if(Math.hypot(p[i][0]-q[0],p[i][1]-q[1])<dmin){
        const m=[(p[i][0]+q[0])/2,(p[i][1]+q[1])/2];
        if(i+1<p.length){p.splice(i,2,m);}else{p.splice(i,1);p[0]=m;}
        ch=true;
      }
    }
  }
  return p;
}
function fieldToSubs(F,w,h,map){
  const subs=[];
  fieldToLoops(F,w,h).forEach(loop=>{
    if(loopArea(loop)<opt.speckle)return;
    let pts=simplifyClosed(loop,opt.simp*.6);
    pts=mergeClose(pts,3.6);
    if(pts.length<3)return;
    pts=pts.map(map);
    subs.push({nodes:smoothNodes(pts,true,opt.smooth/6,60),closed:true});
  });
  return subs;
}
const softMask=(lum,N,thr)=>{const f=new Float32Array(N);for(let i=0;i<N;i++){const v=.5+(thr-lum[i])/20;f[i]=v<0?0:v>1?1:v;}return f;};
async function traceSelected(){
  const s=selImage();if(!s)return;
  toast('Trace হচ্ছে…',2000);await tick();
  try{
    const img=await loadImage(assets[s.aid]);
    const sc=Math.min(1,opt.detail/Math.max(img.width,img.height));
    const w=Math.max(2,Math.round(img.width*sc)),h=Math.max(2,Math.round(img.height*sc));
    const c=document.createElement('canvas');c.width=w;c.height=h;
    const cx=c.getContext('2d',{willReadFrequently:true});
    cx.clearRect(0,0,w,h);cx.drawImage(img,0,0,w,h);
    const d=cx.getImageData(0,0,w,h).data,N=w*h;
    const lum=new Float32Array(N),opaque=new Uint8Array(N);
    for(let i=0;i<N;i++){
      const a=d[i*4+3]/255;opaque[i]=a>.5?1:0;
      // composite over white for luminance
      const r=d[i*4]*a+255*(1-a),g=d[i*4+1]*a+255*(1-a),b=d[i*4+2]*a+255*(1-a);
      lum[i]=.299*r+.587*g+.114*b;
    }
    const layers=[];
    const blur=(f,n)=>{for(let k=0;k<n;k++)f=boxBlur(f,w,h,1);return f;};
    if(opt.tmode==='bw'){
      const f=softMask(lum,N,opt.thr);
      layers.push({F:blur(f,1),color:'#000000'});
    }else if(opt.tmode==='gray'){
      const L=Math.round(opt.levels);
      for(let i=L;i>=1;i--){
        const thr=255*i/(L+1),g=255*(i-.5)/(L+1);
        layers.push({F:blur(softMask(lum,N,thr),1),color:rgbHex(g,g,g)});
      }
    }else{
      const idxs=[];for(let i=0;i<N;i++)if(opaque[i])idxs.push(i);
      if(!idxs.length){toast('ছবিতে কিছু নেই');return;}
      const px=new Float32Array(idxs.length*3);
      idxs.forEach((p,j)=>{px[j*3]=d[p*4];px[j*3+1]=d[p*4+1];px[j*3+2]=d[p*4+2];});
      const {centers,labels}=kmeans(px,Math.round(opt.k));
      const lab=new Int16Array(N).fill(-1);idxs.forEach((p,j)=>{lab[p]=labels[j];});
      // anti-alias fix: pixels that are just a blend of two neighbouring colours join the nearer one
      {
        const src=lab.slice(),cn=centers,K=cn.length;
        for(let y=2;y<h-2;y++)for(let x=2;x<w-2;x++){
          const p=y*w+x,L=src[p];if(L<0)continue;
          const cnt=new Int16Array(K);
          for(let dy=-2;dy<=2;dy++)for(let dx=-2;dx<=2;dx++){const l=src[p+dy*w+dx];if(l>=0&&l!==L)cnt[l]++;}
          let A=-1,B=-1;
          for(let c=0;c<K;c++){if(cnt[c]<4)continue;if(A<0||cnt[c]>cnt[A]){B=A;A=c;}else if(B<0||cnt[c]>cnt[B])B=c;}
          if(A<0||B<0)continue;
          const ca=cn[A],cb=cn[B],vx=cb[0]-ca[0],vy=cb[1]-ca[1],vz=cb[2]-ca[2],vv=vx*vx+vy*vy+vz*vz||1;
          const rx=d[p*4]-ca[0],ry=d[p*4+1]-ca[1],rz=d[p*4+2]-ca[2];
          const t=(rx*vx+ry*vy+rz*vz)/vv;if(t<0||t>1)continue;
          const ex=rx-t*vx,ey=ry-t*vy,ez=rz-t*vz;
          if(Math.sqrt(ex*ex+ey*ey+ez*ez)<45)lab[p]=t<.5?A:B;
        }
      }
      const order=centers.map((cc,i)=>i).sort((a,b)=>(.299*centers[b][0]+.587*centers[b][1]+.114*centers[b][2])-(.299*centers[a][0]+.587*centers[a][1]+.114*centers[a][2]));
      const rank=new Int16Array(centers.length);order.forEach((ci,r)=>{rank[ci]=r;});
      order.forEach((ci,r)=>{
        const cc=centers[ci];
        if(r===0&&opt.ignBg!==false&&.299*cc[0]+.587*cc[1]+.114*cc[2]>225)return; // ignore white background
        const m=new Float32Array(N);for(let p=0;p<N;p++)m[p]=(lab[p]>=0&&rank[lab[p]]>=r)?1:0;
        layers.push({F:blur(m,2),color:rgbHex(cc[0],cc[1],cc[2])});
      });
    }
    const kx=s.w/w,ky=s.h/h,map=p=>[s.x+p[0]*kx,s.y+p[1]*ky];
    const news=[];
    layers.forEach((L,li)=>{
      const subs=fieldToSubs(L.F,w,h,map);if(!subs.length)return;
      if(s.m)subs.forEach(sp=>xfNodes(sp.nodes,s.m));
      const ns=base('path',{nodes:subs[0].nodes,closed:true,more:subs.slice(1)});
      if(!ns.more.length)delete ns.more;
      Object.assign(ns,{fill:L.color,fillOn:true,grad:false,sw:0,name:'Trace '+(li+1)+' #'+ns.id});
      news.push(ns);
    });
    if(!news.length){toast('Trace-এ কিছু পাওয়া যায়নি — Threshold/Speckle বদলান');return;}
    const g=doc.gnext++;news.forEach(n=>{n.gid=g;});
    const i=doc.shapes.indexOf(s);
    doc.shapes.splice(i+1,0,...news);
    if(opt.delImg)doc.shapes.splice(i,1);
    selIds=news.map(n=>n.id);commit();fullRender();
    toast(news.length+' টি ভেক্টর লেয়ার তৈরি হয়েছে',2500);
  }catch(err){toast('Trace ব্যর্থ: '+(err&&err.message||err),3500);}
}

/* ---------- background remove ---------- */
function boxBlur(a,w,h,r){
  if(r<1)return a;
  const t=new Float32Array(a.length),o=new Float32Array(a.length);
  for(let y=0;y<h;y++){let s=0,c=0;for(let x=-r;x<=r;x++)if(x>=0&&x<w){s+=a[y*w+x];c++;}
    for(let x=0;x<w;x++){t[y*w+x]=s/c;const xa=x+r+1,xr=x-r;if(xa<w){s+=a[y*w+xa];c++;}if(xr>=0){s-=a[y*w+xr];c--;}}}
  for(let x=0;x<w;x++){let s=0,c=0;for(let y=-r;y<=r;y++)if(y>=0&&y<h){s+=t[y*w+x];c++;}
    for(let y=0;y<h;y++){o[y*w+x]=s/c;const ya=y+r+1,yr=y-r;if(ya<h){s+=t[ya*w+x];c++;}if(yr>=0){s-=t[yr*w+x];c--;}}}
  return o;
}
async function removeBgSelected(){
  const s=selImage();if(!s)return;
  toast('ব্যাকগ্রাউন্ড সরানো হচ্ছে…',2000);await tick();
  try{
    const img=await loadImage(assets[s.aid]);
    const w=img.width,h=img.height;
    const c=document.createElement('canvas');c.width=w;c.height=h;
    const cx=c.getContext('2d',{willReadFrequently:true});cx.drawImage(img,0,0);
    const id=cx.getImageData(0,0,w,h),d=id.data;
    let key=opt.bgKey;
    if(!key){
      const cnt=new Map();
      const add=(x,y)=>{const i=(y*w+x)*4;if(d[i+3]<10)return;const q=((d[i]>>4)<<8)|((d[i+1]>>4)<<4)|(d[i+2]>>4);let e=cnt.get(q);if(!e){e={n:0,r:0,g:0,b:0};cnt.set(q,e);}e.n++;e.r+=d[i];e.g+=d[i+1];e.b+=d[i+2];};
      for(let x=0;x<w;x++){add(x,0);add(x,h-1);}
      for(let y=0;y<h;y++){add(0,y);add(w-1,y);}
      let best=null;cnt.forEach(e=>{if(!best||e.n>best.n)best=e;});
      key=best?[best.r/best.n,best.g/best.n,best.b/best.n]:[255,255,255];
    }
    const tol=opt.bgTol*1.7;
    const dist=p=>{const i=p*4;return Math.hypot(d[i]-key[0],d[i+1]-key[1],d[i+2]-key[2]);};
    const rem=new Uint8Array(w*h);
    if(opt.bgAll){for(let p=0;p<w*h;p++)if(dist(p)<=tol)rem[p]=1;}
    else{
      const st=[];
      const push=(x,y)=>{if(x<0||y<0||x>=w||y>=h)return;const p=y*w+x;if(rem[p])return;if(dist(p)<=tol){rem[p]=1;st.push(p);}};
      for(let x=0;x<w;x++){push(x,0);push(x,h-1);}
      for(let y=0;y<h;y++){push(0,y);push(w-1,y);}
      while(st.length){const p=st.pop(),x=p%w,y=(p/w)|0;push(x+1,y);push(x-1,y);push(x,y+1);push(x,y-1);}
    }
    let a=new Float32Array(w*h);for(let p=0;p<w*h;p++)a[p]=rem[p]?0:1;
    a=boxBlur(a,w,h,Math.round(opt.bgFeather));
    let removed=0;
    for(let p=0;p<w*h;p++){if(rem[p])removed++;d[p*4+3]=Math.round(d[p*4+3]*Math.max(0,Math.min(1,a[p])));}
    if(!removed){toast('কিছু মোছা হয়নি — Tolerance বাড়ান বা রঙ বাছুন');return;}
    cx.putImageData(id,0,0);
    s.aid=addAsset(c.toDataURL('image/png'));
    commit();render();
    toast('ব্যাকগ্রাউন্ড সরানো হয়েছে (আনডু করা যায়)',2500);
  }catch(err){toast('ব্যর্থ: '+(err&&err.message||err),3500);}
}
async function bgPickAt(t,p){
  const g=t.closest&&t.closest('[data-id]'),s=g?byId(+g.dataset.id):null;
  if(!s||s.type!=='image'||s.m){toast('ছবির উপর ট্যাপ করুন (রোটেট করা ছবিতে চলে না)');return;}
  try{
    const img=await loadImage(assets[s.aid]);
    const c=document.createElement('canvas');c.width=img.width;c.height=img.height;
    const cx=c.getContext('2d',{willReadFrequently:true});cx.drawImage(img,0,0);
    const px=Math.max(0,Math.min(img.width-1,Math.floor((p.x-s.x)/s.w*img.width)));
    const py=Math.max(0,Math.min(img.height-1,Math.floor((p.y-s.y)/s.h*img.height)));
    const d=cx.getImageData(px,py,1,1).data;
    opt.bgKey=[d[0],d[1],d[2]];opt.bgPick=false;renderProps();
  }catch(e){toast('রঙ পড়া যায়নি');}
}

/* ---------- import: photo / svg / text ---------- */
let fileInput=null;
function pickFile(accept,kind){
  if(!fileInput){
    fileInput=document.createElement('input');fileInput.type='file';fileInput.style.display='none';
    document.body.appendChild(fileInput);
    fileInput.addEventListener('change',()=>{const fl=[...fileInput.files],k=fileInput._kind;fileInput.value='';fl.forEach(f=>importFile(f,k));});
  }
  fileInput.accept=accept;fileInput._kind=kind;fileInput.multiple=(kind==='photo'||kind==='any');
  fileInput.click();
}
const readAs=(f,mode)=>new Promise((res,rej)=>{const r=new FileReader();r.onload=()=>res(r.result);r.onerror=rej;mode==='text'?r.readAsText(f):r.readAsDataURL(f);});
async function importFile(f,kind){
  const name=(f.name||'').toLowerCase(),type=f.type||'';
  try{
    if(type==='image/svg+xml'||name.endsWith('.svg')){importSVG(await readAs(f,'text'));}
    else if(type.startsWith('image/')){
      const url=await readAs(f,'url'),img=await loadImage(url);
      const sc=Math.min(1,2000/Math.max(img.width,img.height));
      let w=img.width,h=img.height,out=url;
      if(sc<1||!/^image\/(png|jpeg)$/.test(type)){
        w=Math.round(img.width*sc);h=Math.round(img.height*sc);
        const c=document.createElement('canvas');c.width=w;c.height=h;c.getContext('2d').drawImage(img,0,0,w,h);
        out=c.toDataURL(type==='image/png'?'image/png':'image/jpeg',.92);
      }
      addImageShape(out,w,h,f.name);
    }
    else if(type.startsWith('text/')||name.endsWith('.txt')){addText(await readAs(f,'text'));}
    else toast('এই ফাইল টাইপ সাপোর্টেড নয় (ছবি, SVG, TXT)');
  }catch(err){toast('ইমপোর্ট ব্যর্থ',3000);}
}
function addImageShape(dataUrl,w,h,name){
  const k=Math.min(doc.w*.7/w,doc.h*.7/h,1.5),W=w*k,H=h*k;
  const s=base('image',{x:doc.ax+(doc.w-W)/2,y:doc.ay+(doc.h-H)/2,w:W,h:H,aid:addAsset(dataUrl)});
  s.fillOn=false;s.sw=0;s.name=(name?name.replace(/\.[^.]+$/,'').slice(0,18):'Image')+' '+s.id;
  doc.shapes.push(s);selIds=[s.id];commit();render();renderProps();updateBars();
  toast('ছবি যোগ হয়েছে — Trace বা BG Remove ব্যবহার করুন',2500);
}
function addText(text){
  text=String(text).replace(/\r/g,'').slice(0,5000);
  if(!text.trim()){toast('টেক্সট ফাঁকা');return;}
  const s=base('text',{x:doc.ax+60,y:doc.ay+120,text,size:56,font:'sans-serif'});
  s.sw=0;s.fillOn=true;s.grad=false;
  doc.shapes.push(s);selIds=[s.id];commit();render();renderProps();updateBars();
  toast('টেক্সট যোগ হয়েছে',2000);
}
function addTextFromBox(){const el=$('imp-text');addText(el?el.value:'');if(el)el.value='';}

/* SVG import */
let _cx2=null;
function toHex(c){
  if(!c||c==='none'||c==='transparent')return null;
  if(/^url\(/.test(c))return '#888888';
  if(!_cx2)_cx2=document.createElement('canvas').getContext('2d');
  _cx2.fillStyle='#000';_cx2.fillStyle=c;const v=_cx2.fillStyle;
  if(v[0]==='#')return v;
  const m=/rgba?\((\d+),\s*(\d+),\s*(\d+)/.exec(v);
  return m?rgbHex(+m[1],+m[2],+m[3]):'#000000';
}
function parseTransform(str){
  let M=I;
  const re=/(matrix|translate|scale|rotate)\s*\(([^)]*)\)/g;let m;
  while((m=re.exec(str||''))){
    const a=m[2].split(/[\s,]+/).filter(Boolean).map(Number);let T=I;
    if(m[1]==='matrix'&&a.length>=6)T=a.slice(0,6);
    else if(m[1]==='translate')T=Tr(a[0]||0,a[1]||0);
    else if(m[1]==='scale')T=[a[0],0,0,a.length>1?a[1]:a[0],0,0];
    else if(m[1]==='rotate')T=rotAbout(a[0]||0,a[1]||0,a[2]||0);
    M=mul(M,T);
  }
  return M;
}
function parsePathD(d){
  const tok=d.match(/[MmLlHhVvCcSsQqTtAaZz]|[-+]?(?:\d*\.\d+|\d+\.?)(?:[eE][-+]?\d+)?/g)||[];
  let i=0,cmd='',x=0,y=0,sx=0,sy=0,cur=null,lastC=null,lastQ=null;const subs=[];
  const nx=()=>parseFloat(tok[i++]);
  const start=(px,py)=>{cur={nodes:[mkNode(px,py)],closed:false};subs.push(cur);};
  const ensure=()=>{if(!cur||cur.closed)start(x,y);};
  const lineTo=(px,py)=>{ensure();cur.nodes.push(mkNode(px,py));};
  const cubic=(x1,y1,x2,y2,px,py)=>{ensure();const a=cur.nodes[cur.nodes.length-1];a.ox=x1;a.oy=y1;const n=mkNode(px,py);n.ix=x2;n.iy=y2;cur.nodes.push(n);};
  let guard=0;
  while(i<tok.length&&guard++<200000){
    if(/[A-Za-z]/.test(tok[i]))cmd=tok[i++];
    else if(cmd==='M')cmd='L';else if(cmd==='m')cmd='l';
    if(!cmd)break;
    const rel=cmd===cmd.toLowerCase(),C=cmd.toUpperCase(),ox=rel?x:0,oy=rel?y:0;
    if(C==='Z'){
      if(cur){
        cur.closed=true;const n=cur.nodes;
        if(n.length>2){const a=n[0],b=n[n.length-1];if(Math.abs(a.x-b.x)<1e-6&&Math.abs(a.y-b.y)<1e-6){a.ix=b.ix;a.iy=b.iy;n.pop();}}
      }
      x=sx;y=sy;lastC=lastQ=null;continue;
    }
    if(C==='M'){x=ox+nx();y=oy+nx();sx=x;sy=y;start(x,y);lastC=lastQ=null;}
    else if(C==='L'){x=ox+nx();y=oy+nx();lineTo(x,y);lastC=lastQ=null;}
    else if(C==='H'){x=ox+nx();lineTo(x,y);lastC=lastQ=null;}
    else if(C==='V'){y=oy+nx();lineTo(x,y);lastC=lastQ=null;}
    else if(C==='C'){const x1=ox+nx(),y1=oy+nx(),x2=ox+nx(),y2=oy+nx(),px=ox+nx(),py=oy+nx();cubic(x1,y1,x2,y2,px,py);lastC=[x2,y2];lastQ=null;x=px;y=py;}
    else if(C==='S'){const x1=lastC?2*x-lastC[0]:x,y1=lastC?2*y-lastC[1]:y,x2=ox+nx(),y2=oy+nx(),px=ox+nx(),py=oy+nx();cubic(x1,y1,x2,y2,px,py);lastC=[x2,y2];lastQ=null;x=px;y=py;}
    else if(C==='Q'){const qx=ox+nx(),qy=oy+nx(),px=ox+nx(),py=oy+nx();cubic(x+2/3*(qx-x),y+2/3*(qy-y),px+2/3*(qx-px),py+2/3*(qy-py),px,py);lastQ=[qx,qy];lastC=null;x=px;y=py;}
    else if(C==='T'){const qx=lastQ?2*x-lastQ[0]:x,qy=lastQ?2*y-lastQ[1]:y,px=ox+nx(),py=oy+nx();cubic(x+2/3*(qx-x),y+2/3*(qy-y),px+2/3*(qx-px),py+2/3*(qy-py),px,py);lastQ=[qx,qy];lastC=null;x=px;y=py;}
    else if(C==='A'){nx();nx();nx();nx();nx();x=ox+nx();y=oy+nx();lineTo(x,y);lastC=lastQ=null;}
    else break;
  }
  return subs.filter(s=>s.nodes.length>=2);
}
function importSVG(text){
  const dom=new DOMParser().parseFromString(text,'image/svg+xml'),root=dom.documentElement;
  if(!root||root.nodeName.toLowerCase()!=='svg'||dom.querySelector('parsererror')){toast('SVG পড়া যায়নি');return;}
  const out=[];let skipped=0;
  const styleOf=(el,inh)=>{
    const st={...inh},css={};
    (el.getAttribute('style')||'').split(';').forEach(p=>{const i=p.indexOf(':');if(i>0)css[p.slice(0,i).trim()]=p.slice(i+1).trim();});
    const g=k=>css[k]!==undefined?css[k]:el.getAttribute(k);
    const f=g('fill'),sk=g('stroke'),sw=g('stroke-width'),op=g('opacity');
    if(f!==null&&f!==undefined&&f!=='')st.fill=f==='currentColor'?'#000000':f;
    if(sk!==null&&sk!==undefined&&sk!=='')st.stroke=sk==='currentColor'?'#000000':sk;
    if(sw)st.sw=parseFloat(sw)||0;
    if(op)st.op=Math.max(0,Math.min(1,parseFloat(op)));
    return st;
  };
  const walk=(el,inh,M)=>{
    [...el.children].forEach(ch=>{
      const tag=ch.nodeName.toLowerCase().replace(/^.*:/,'');
      if(['defs','clippath','mask','symbol','style','title','desc','metadata','lineargradient','radialgradient','pattern'].includes(tag))return;
      const st=styleOf(ch,inh),M2=ch.getAttribute('transform')?mul(M,parseTransform(ch.getAttribute('transform'))):M;
      if(tag==='g'||tag==='a'){walk(ch,st,M2);return;}
      const A=n=>parseFloat(ch.getAttribute(n))||0;
      let s=null;
      if(tag==='rect'){const rx=A('rx')||A('ry');s=base('rect',{x:A('x'),y:A('y'),w:A('width'),h:A('height'),r:rx});}
      else if(tag==='circle'){s=base('ellipse',{cx:A('cx'),cy:A('cy'),rx:A('r'),ry:A('r')});}
      else if(tag==='ellipse'){s=base('ellipse',{cx:A('cx'),cy:A('cy'),rx:A('rx'),ry:A('ry')});}
      else if(tag==='line'){s=base('line',{x1:A('x1'),y1:A('y1'),x2:A('x2'),y2:A('y2')});}
      else if(tag==='polygon'||tag==='polyline'){
        const nums=(ch.getAttribute('points')||'').split(/[\s,]+/).filter(Boolean).map(Number),pts=[];
        for(let i=0;i+1<nums.length;i+=2)pts.push([nums[i],nums[i+1]]);
        if(pts.length>=2)s=tag==='polygon'?base('poly',{pts}):base('path',{nodes:pts.map(p=>mkNode(p[0],p[1])),closed:false});
      }
      else if(tag==='path'){
        const subs=parsePathD(ch.getAttribute('d')||'');
        if(subs.length){s=base('path',{nodes:subs[0].nodes,closed:subs[0].closed,more:subs.slice(1)});if(!s.more.length)delete s.more;}
      }
      else if(tag==='text'||tag==='image'||tag==='use')skipped++;
      if(!s)return;
      const fill=toHex(st.fill===undefined?'#000000':st.fill),stroke=toHex(st.stroke);
      s.fillOn=!!fill&&s.type!=='line';s.fill=fill||'#000000';s.grad=false;
      s.sw=stroke?(st.sw===undefined?1:st.sw):0;s.stroke=stroke||'#000000';s.op=st.op===undefined?1:st.op;
      if(s.type==='line'&&!stroke){s.stroke=fill||'#000000';s.sw=1;}
      xformS(s,M2);
      out.push(s);
    });
  };
  walk(root,{},I);
  if(!out.length){toast('SVG-তে ইমপোর্টযোগ্য আকার পাওয়া যায়নি');return;}
  const g=doc.gnext++;out.forEach(s=>{s.gid=g;doc.shapes.push(s);});
  selIds=out.map(s=>s.id);render();
  const U=unionBox(out);
  if(U&&U.w>0&&U.h>0){
    const k=Math.min(doc.w*.8/U.w,doc.h*.8/U.h,6);
    const M=mul(Tr(doc.ax+doc.w/2,doc.ay+doc.h/2),mul(scaleAbout(0,0,k,k),Tr(-(U.x+U.w/2),-(U.y+U.h/2))));
    out.forEach(s=>xformS(s,M));
  }
  commit();fullRender();
  toast(out.length+' টি আকার ইমপোর্ট হয়েছে'+(skipped?` (${skipped}টি টেক্সট/ছবি বাদ)`:''),3000);
}

/* ---------- fonts ---------- */
const BUILTIN_FONTS=['sans-serif','serif','monospace','cursive','Arial','Georgia','Impact','Courier New','Times New Roman','Verdana','Trebuchet MS','Poppins','Playfair Display','Pacifico','Bebas Neue','Lobster','Roboto Mono','Hind Siliguri','Noto Sans Bengali','Baloo Da 2','Tiro Bangla'];
function allFonts(){return [...BUILTIN_FONTS,...(doc.fonts||[]).map(f=>f.name)];}
async function registerFont(name,aid){
  try{const ff=new FontFace(name,'url('+assetURL(aid)+')');await ff.load();document.fonts.add(ff);return true;}catch(e){return false;}
}
async function addFontFile(file){
  const name=(file.name||'Custom').replace(/\.[^.]+$/,'').replace(/[^\w\- ]/g,'').trim().slice(0,30)||'Custom';
  try{
    const url=await readAs(file,'url'),aid=addAsset(url);
    const ok=await registerFont(name,aid);
    if(!ok){toast('ফন্ট লোড হয়নি (.ttf / .otf / .woff দিন)',3000);return;}
    doc.fonts=(doc.fonts||[]).filter(f=>f.name!==name);doc.fonts.push({name,aid});
    getSels().forEach(s=>{if(s.type==='text')s.font=name;});cur.font=name;
    commit();render();renderProps();toast('ফন্ট যোগ হয়েছে: '+name,2500);
  }catch(e){toast('ফন্ট যোগ ব্যর্থ',3000);}
}

/* ---------- init ---------- */
(function init(){
  try{
    const t=localStorage.getItem('illustra-doc2');
    if(t){const o=JSON.parse(t);if(o&&o.doc&&Array.isArray(o.doc.shapes)){doc=Object.assign({w:1080,h:1080,ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:true,gnext:1,next:1},o.doc);assets=o.assets||{};assetN=o.assetN||1;}}
  }catch(e){}
  doc.ax=0;doc.ay=0;
  (doc.fonts||[]).forEach(f=>registerFont(f.name,f.aid));
  if(!doc.shapes.length){
    const a=base('rect',{x:140,y:140,w:800,h:800,r:80});a.grad=true;a.fill='#6c5ce7';a.fill2='#00cec9';a.sw=0;
    const b=base('ellipse',{cx:540,cy:480,rx:220,ry:220});b.fill='#ffffff';b.sw=0;b.op=.9;b.grad=false;
    const c=base('text',{x:290,y:830,text:'Illustra',size:130,font:'sans-serif'});c.fill='#ffffff';c.sw=0;c.fillOn=true;c.grad=false;
    doc.shapes.push(a,b,c);
  }
  hist=[snapshot()];hi=0;
  renderTools();render();renderProps();updateBars();
  requestAnimationFrame(()=>{fitView();render();showHint(TOOLINFO[tool][1]);});
  setTimeout(()=>{loadPaper().catch(()=>{});},2500);
})();

;
/* ==== pro8.js ==== */
/* ===== Step 1: Guides, Smart-guide settings, Transform panel ===== */
(function(){
  const SN={obj:true,ab:true,gd:true};
  let showG=true,lockG=false;
  const G=()=>{if(!Array.isArray(doc.guides))doc.guides=[];return doc.guides;};
  const r1=v=>Math.round(v*100)/100;
  const CY='#19c6d4';

  /* ---- smart snapping uses only the sources the user enabled ---- */
  window.smartPrep=function(a){
    const sels=getSels(),ids=new Set(sels.map(s=>s.id));
    a.box0=unionBox(sels);
    const xs=[],ys=[];
    if(SN.ab){xs.push(doc.ax,doc.ax+doc.w/2,doc.ax+doc.w);ys.push(doc.ay,doc.ay+doc.h/2,doc.ay+doc.h);}
    if(SN.obj)doc.shapes.forEach(s=>{if(ids.has(s.id)||!s.vis)return;const b=bboxOf(s);if(!b)return;xs.push(b.x,b.x+b.w/2,b.x+b.w);ys.push(b.y,b.y+b.h/2,b.y+b.h);});
    if(SN.gd&&showG)G().forEach(g=>{if(g.a==='v')xs.push(g.p);else ys.push(g.p);});
    a.cx=xs;a.cy=ys;
  };

  /* ---- draw user guides on the canvas ---- */
  const oldOv=window.renderOverlay;
  window.renderOverlay=function(){
    oldOv();
    try{
      if(!showG||!G().length)return;
      const z=view.z;let h='';
      G().forEach((g,i)=>{
        const hit=lockG?'':`<${g.a==='v'?`line x1="${g.p}" y1="${doc.ay-4000}" x2="${g.p}" y2="${doc.ay+doc.h+4000}"`:`line x1="${doc.ax-4000}" y1="${g.p}" x2="${doc.ax+doc.w+4000}" y2="${g.p}"`} data-gd="${i}" stroke="transparent" stroke-width="${26/z}" pointer-events="stroke"/>`;
        const vis=g.a==='v'
          ?`<line x1="${g.p}" y1="${doc.ay-4000}" x2="${g.p}" y2="${doc.ay+doc.h+4000}" stroke="${CY}" stroke-width="${1.2/z}" pointer-events="none"/>`
          :`<line x1="${doc.ax-4000}" y1="${g.p}" x2="${doc.ax+doc.w+4000}" y2="${g.p}" stroke="${CY}" stroke-width="${1.2/z}" pointer-events="none"/>`;
        h+=vis+hit;
      });
      over.insertAdjacentHTML('afterbegin',h);
    }catch(e){}
  };

  /* ---- drag a guide with one finger (when unlocked) ---- */
  let gd=null;
  const cv=document.getElementById('cv');
  cv.addEventListener('pointerdown',e=>{
    const t=e.target;
    if(!t||!t.dataset||t.dataset.gd==null||lockG||pen||sb||tool==='crop')return;
    e.preventDefault();e.stopImmediatePropagation();
    try{cv.setPointerCapture(e.pointerId);}catch(_){}
    gd={i:+t.dataset.gd,id:e.pointerId,moved:false};
  },true);
  cv.addEventListener('pointermove',e=>{
    if(!gd||e.pointerId!==gd.id)return;
    e.stopImmediatePropagation();
    const g=G()[gd.i];if(!g)return;
    const p=toWorld(e);gd.moved=true;
    g.p=r1(g.a==='v'?p.x:p.y);
    render();
  },true);
  const gup=e=>{
    if(!gd||e.pointerId!==gd.id)return;
    e.stopImmediatePropagation();
    const g=G()[gd.i];
    if(g&&gd.moved){
      const lo=g.a==='v'?doc.ax:doc.ay,hi=lo+(g.a==='v'?doc.w:doc.h);
      if(g.p<lo-80||g.p>hi+80){G().splice(gd.i,1);toast('গাইড মুছে ফেলা হয়েছে',1400);}
      commit();
    }
    gd=null;render();
  };
  cv.addEventListener('pointerup',gup,true);
  cv.addEventListener('pointercancel',gup,true);

  /* ---- header button ---- */
  const hdr=document.getElementById('b-snap');
  const gb=document.createElement('button');gb.className='ib';gb.id='b-guides';gb.setAttribute('aria-label','Guides');gb.textContent='📐';
  hdr.insertAdjacentElement('afterend',gb);

  const chk=(k,label,on)=>`<div class="row" style="margin:6px 0"><input type="checkbox" data-g="${k}" ${on?'checked':''}><label style="font-size:13px;color:#e8e8f4">${label}</label></div>`;
  function guidesSheet(){
    const L=G();
    const rows=L.map((g,i)=>`<div class="row" style="margin:4px 0"><label style="width:64px">${g.a==='v'?'│ উল্লম্ব':'─ আনুভূমিক'}</label><input type="number" data-gv="${i}" value="${r1(g.p-(g.a==='v'?doc.ax:doc.ay))}"><button class="btn sm red" data-gdel="${i}">✕</button></div>`).join('');
    sheet.innerHTML=`<h3>Guides &amp; Snap <button class="mini" id="m-close">✕</button></h3>
    <p class="muted" style="margin:0 0 6px">স্ন্যাপ: টেনে সরানোর সময় এই জায়গাগুলোতে আটকে যাবে</p>
    ${chk('obj','অন্য অবজেক্টের কিনারা ও মাঝ',SN.obj)}
    ${chk('ab','আর্টবোর্ডের কিনারা ও মাঝ',SN.ab)}
    ${chk('gd','আমার গাইড লাইন',SN.gd)}
    <p class="muted" style="margin:6px 0">গ্রিড স্ন্যাপ আলাদা: উপরের ▦ বাটন</p>
    <h3 style="font-size:14px;margin-top:10px">গাইড যোগ করুন</h3>
    <div class="row" style="margin-bottom:6px;flex-wrap:wrap">
      <button class="btn sm" id="g-cv">│ মাঝে</button><button class="btn sm" id="g-ch">─ মাঝে</button>
      <button class="btn sm" id="g-sel">সিলেকশন থেকে</button><button class="btn sm" id="g-mar">৫% মার্জিন</button>
    </div>
    <div class="row" style="margin-bottom:8px"><select id="g-dir"><option value="v">│ উল্লম্ব</option><option value="h">─ আনুভূমিক</option></select><input type="number" id="g-pos" placeholder="দূরত্ব (px)" value="100"><button class="btn sm pri" id="g-add">＋ যোগ</button></div>
    <div class="row" style="margin:6px 0">${''}<input type="checkbox" data-g="show" ${showG?'checked':''}><label style="font-size:13px;color:#e8e8f4">গাইড দেখান</label><input type="checkbox" data-g="lock" ${lockG?'checked':''} style="margin-left:14px"><label style="font-size:13px;color:#e8e8f4">লক (টেনে সরানো বন্ধ)</label></div>
    ${L.length?`<h3 style="font-size:14px;margin-top:10px">আপনার গাইড (${L.length}) <button class="mini" id="g-clr">সব মুছুন</button></h3>${rows}`:'<p class="muted">কোনো গাইড নেই। আনলক থাকলে গাইড লাইন আঙুলে টেনে সরাতে বা বাইরে ফেলে মুছতে পারবেন।</p>'}`;
    modal.classList.add('show');
  }
  gb.onclick=()=>{if(pen)finishPen();layersOpen=false;guidesSheet();};

  /* ---- Transform panel ---- */
  let ratio=true;
  const tbtn=document.createElement('button');tbtn.className='btn sm';tbtn.id='sb-xf';tbtn.textContent='⌗ Transform';
  const eb=document.getElementById('sb-edit');eb.insertAdjacentElement('beforebegin',tbtn);
  function transformSheet(){
    const sels=getSels();
    if(!sels.length){toast('আগে কিছু সিলেক্ট করুন',1600);return;}
    const B=unionBox(sels);if(!B){toast('মাপ পাওয়া যায়নি',1600);return;}
    const f=(k,l,v)=>`<div class="num" style="flex:1"><label>${l}</label><input type="number" data-t="${k}" value="${r1(v)}" style="width:100%;min-width:0;background:#262637;color:#fff;border:1px solid #34344c;border-radius:8px;padding:7px;font:inherit"></div>`;
    sheet.innerHTML=`<h3>Transform <button class="mini" id="m-close">✕</button></h3>
    <p class="muted" style="margin:0 0 6px">${sels.length>1?sels.length+'টি অবজেক্ট একসাথে':'১টি অবজেক্ট'} · মাপ আর্টবোর্ডের বাঁ-উপরের কোণ থেকে</p>
    <div class="row" style="margin-bottom:6px">${f('x','X',B.x-doc.ax)}${f('y','Y',B.y-doc.ay)}</div>
    <div class="row" style="margin-bottom:6px">${f('w','W',B.w)}${f('h','H',B.h)}</div>
    <div class="row" style="margin-bottom:10px"><input type="checkbox" data-t="ratio" ${ratio?'checked':''}><label style="font-size:13px;color:#e8e8f4">অনুপাত ঠিক রাখুন (W:H)</label></div>
    <div class="row" style="margin-bottom:10px"><label>ঘোরান °</label><input type="number" id="t-rot" value="0"><button class="btn sm pri" id="t-rotgo">ঘোরান</button></div>
    <div class="row" style="margin-bottom:10px;flex-wrap:wrap"><button class="btn sm" id="t-fh">⇋ Flip H</button><button class="btn sm" id="t-fv">⇅ Flip V</button><button class="btn sm" id="t-r90">↻ ৯০°</button></div>
    <h3 style="font-size:14px">আর্টবোর্ডের সাথে এলাইন</h3>
    <div class="row" style="flex-wrap:wrap;gap:6px"><button class="btn sm" data-al="l">⇤ বাঁ</button><button class="btn sm" data-al="cx">↔ মাঝ</button><button class="btn sm" data-al="r">⇥ ডান</button><button class="btn sm" data-al="t">⤒ উপর</button><button class="btn sm" data-al="cy">↕ মাঝ</button><button class="btn sm" data-al="b">⤓ নিচ</button></div>`;
    modal.classList.add('show');
  }
  tbtn.onclick=()=>{if(pen)finishPen();layersOpen=false;transformSheet();};

  const applyM=M=>{getSels().forEach(s=>xformS(s,M));render();commit();transformSheet();};

  sheet.addEventListener('click',e=>{
    const t=e.target;
    if(t.id==='g-cv'){G().push({a:'v',p:doc.ax+doc.w/2});commit();render();guidesSheet();return;}
    if(t.id==='g-ch'){G().push({a:'h',p:doc.ay+doc.h/2});commit();render();guidesSheet();return;}
    if(t.id==='g-mar'){const mx=doc.w*.05,my=doc.h*.05;G().push({a:'v',p:r1(doc.ax+mx)},{a:'v',p:r1(doc.ax+doc.w-mx)},{a:'h',p:r1(doc.ay+my)},{a:'h',p:r1(doc.ay+doc.h-my)});commit();render();guidesSheet();return;}
    if(t.id==='g-sel'){const B=unionBox(getSels());if(!B){toast('আগে কিছু সিলেক্ট করুন',1600);return;}
      G().push({a:'v',p:r1(B.x)},{a:'v',p:r1(B.x+B.w)},{a:'h',p:r1(B.y)},{a:'h',p:r1(B.y+B.h)});commit();render();guidesSheet();return;}
    if(t.id==='g-add'){const d=$('g-dir').value,v=parseFloat($('g-pos').value);if(!isFinite(v)){toast('সংখ্যা লিখুন',1400);return;}
      G().push({a:d,p:r1((d==='v'?doc.ax:doc.ay)+v)});commit();render();guidesSheet();return;}
    if(t.id==='g-clr'){doc.guides=[];commit();render();guidesSheet();return;}
    if(t.dataset&&t.dataset.gdel!=null){G().splice(+t.dataset.gdel,1);commit();render();guidesSheet();return;}
    if(t.id==='t-fh'||t.id==='t-fv'){const B=unionBox(getSels());if(!B)return;const cx=B.x+B.w/2,cy=B.y+B.h/2;applyM(t.id==='t-fh'?scaleAbout(cx,cy,-1,1):scaleAbout(cx,cy,1,-1));return;}
    if(t.id==='t-r90'||t.id==='t-rotgo'){const B=unionBox(getSels());if(!B)return;const d=t.id==='t-r90'?90:parseFloat($('t-rot').value);if(!isFinite(d)||!d)return;applyM(rotAbout(d,B.x+B.w/2,B.y+B.h/2));return;}
    if(t.dataset&&t.dataset.al){
      const B=unionBox(getSels());if(!B)return;let dx=0,dy=0;
      switch(t.dataset.al){
        case 'l':dx=doc.ax-B.x;break;case 'r':dx=doc.ax+doc.w-(B.x+B.w);break;case 'cx':dx=doc.ax+doc.w/2-(B.x+B.w/2);break;
        case 't':dy=doc.ay-B.y;break;case 'b':dy=doc.ay+doc.h-(B.y+B.h);break;case 'cy':dy=doc.ay+doc.h/2-(B.y+B.h/2);break;
      }
      applyM(Tr(dx,dy));return;
    }
  });
  sheet.addEventListener('change',e=>{
    const t=e.target,d=t.dataset||{};
    if(d.g){
      if(d.g==='show'){showG=t.checked;render();return;}
      if(d.g==='lock'){lockG=t.checked;render();return;}
      SN[d.g]=t.checked;return;
    }
    if(d.gv!=null){const g=G()[+d.gv],v=parseFloat(t.value);if(g&&isFinite(v)){g.p=r1((g.a==='v'?doc.ax:doc.ay)+v);commit();render();}return;}
    if(d.t==='ratio'){ratio=t.checked;return;}
    if(d.t){
      const B=unionBox(getSels());if(!B)return;const v=parseFloat(t.value);if(!isFinite(v))return;
      if(d.t==='x')applyM(Tr(doc.ax+v-B.x,0));
      else if(d.t==='y')applyM(Tr(0,doc.ay+v-B.y));
      else if(d.t==='w'||d.t==='h'){
        if(v<=0){toast('০-এর বেশি লিখুন',1400);transformSheet();return;}
        let sx=1,sy=1;
        if(d.t==='w'){sx=v/B.w;sy=ratio?sx:1;}else{sy=v/B.h;sx=ratio?sy:1;}
        applyM(scaleAbout(B.x,B.y,sx,sy));
      }
    }
  });
})();

;
/* ==== pro9.js ==== */
/* ===== Step 2: Safe autosave (IndexedDB), save-status dot, History panel, Versions ===== */
(function(){
  const DB='illustra-store';let dbp=null;
  const idb=()=>dbp||(dbp=new Promise((res,rej)=>{
    if(!window.indexedDB)return rej(new Error('no idb'));
    const q=indexedDB.open(DB,2);
    q.onupgradeneeded=()=>{const d=q.result;if(!d.objectStoreNames.contains('kv'))d.createObjectStore('kv');if(!d.objectStoreNames.contains('ver'))d.createObjectStore('ver',{keyPath:'id',autoIncrement:true});if(!d.objectStoreNames.contains('assets'))d.createObjectStore('assets');};
    q.onsuccess=()=>res(q.result);q.onerror=()=>rej(q.error);
  }));
  const tx=(store,mode,fn)=>idb().then(d=>new Promise((res,rej)=>{
    const t=d.transaction(store,mode),s=t.objectStore(store);let out;
    try{out=fn(s);}catch(e){rej(e);return;}
    t.oncomplete=()=>res(out&&out.result!==undefined?out.result:out);t.onerror=()=>rej(t.error);t.onabort=()=>rej(t.error);
  }));
  const kvGet=k=>tx('kv','readonly',s=>s.get(k));
  const kvSet=(k,v)=>tx('kv','readwrite',s=>s.put(v,k));
  const verAll=()=>tx('ver','readonly',s=>s.getAll());
  const verAdd=v=>tx('ver','readwrite',s=>s.add(v));
  const verDel=id=>tx('ver','readwrite',s=>s.delete(id));
  /* ---- ছবি/অ্যাসেট আলাদা স্টোরে (কনটেন্ট-হ্যাশ কি) — প্রতিবার সব ছবি আবার সেভ হয় না ---- */
  const aGet=k=>tx('assets','readonly',s=>s.get(k));
  const aPut=(k,v)=>tx('assets','readwrite',s=>s.put(v,k));
  const aKeys=()=>tx('assets','readonly',s=>s.getAllKeys());
  const aDel=k=>tx('assets','readwrite',s=>s.delete(k));
  async function sha(str){
    try{
      if(window.crypto&&crypto.subtle){const b=await crypto.subtle.digest('SHA-256',new TextEncoder().encode(str));return [...new Uint8Array(b)].map(x=>x.toString(16).padStart(2,'0')).join('');}
    }catch(e){}
    let h1=0x811c9dc5,h2=0x1b873593;
    for(let i=0;i<str.length;i++){const c=str.charCodeAt(i);h1=Math.imul(h1^c,16777619);h2=Math.imul(h2+c,2246822519)^(h2>>>13);}
    return 'f'+str.length+'-'+(h1>>>0).toString(16)+(h2>>>0).toString(16);
  }
  const ac=new Map(),putAt=new Map();let stored=null;
  async function persistAssets(){ // সব অ্যাসেটের কি ফেরত দেয়; নতুনগুলো স্টোরে লিখে
    if(!stored){try{stored=new Set(await aKeys());}catch(e){stored=new Set();}}
    for(let round=0;round<4;round++){
      let again=false;const keys={};
      for(const aid of Object.keys(assets)){
        const val=assets[aid];let c=ac.get(aid);
        if(!c||c.s!==val){c={s:val,k:await sha(val)};ac.set(aid,c);}
        if(!stored.has(c.k)){await aPut(c.k,val);stored.add(c.k);putAt.set(c.k,Date.now());}
        keys[aid]=c.k;
      }
      for(const aid of Object.keys(assets)){const c=ac.get(aid);if(!c||c.s!==assets[aid])again=true;}
      if(!again)return keys;
    }
    const keys={};for(const aid of Object.keys(assets)){const c=ac.get(aid);if(c)keys[aid]=c.k;}return keys;
  }
  async function loadAssets(keys){
    const out={};
    for(const aid of Object.keys(keys||{})){try{const v=await aGet(keys[aid]);if(v!==undefined)out[aid]=v;}catch(e){}}
    return out;
  }
  let flushN=0;
  async function gcAssets(curKeys){
    try{
      const ref=new Set(Object.values(curKeys||{}));
      (await verAll()).forEach(v=>{const k=v.data&&v.data.assetKeys;if(k)Object.values(k).forEach(x=>ref.add(x));});
      for(const k of await aKeys()){if(!ref.has(k)&&Date.now()-(putAt.get(k)||0)>120000){await aDel(k);if(stored)stored.delete(k);}}
    }catch(e){}
  }

  /* ---- status dot ---- */
  const logo=document.querySelector('.logo');
  const dot=document.createElement('span');dot.id='sv';dot.style.cssText='position:absolute;top:3px;right:-8px;width:7px;height:7px;border-radius:50%;background:#2ecc71';
  if(logo){logo.style.position='relative';logo.style.whiteSpace='nowrap';logo.style.marginRight='auto';logo.style.paddingRight='6px';logo.appendChild(dot);}
  const setDot=s=>{dot.style.background=s==='saving'?'#f39c12':s==='err'?'#e74c3c':'#2ecc71';dot.title=s;};

  /* ---- autosave ---- */
  const snapObj=()=>({doc,assets,assetN,fonts,ts:Date.now()});
  let timer=null,lastTs=0,dirty=0,sinceAuto=0;
  let flushing=false,again=false;
  async function flush(){
    timer=null;
    if(flushing){again=true;return;}
    flushing=true;
    try{
      const o=snapObj();lastTs=o.ts;
      try{
        const keys=await persistAssets();
        await kvSet('cur',{doc,assetKeys:keys,assetN,fonts,ts:o.ts});setDot('saved');dirty=0;
        if(++flushN%25===0)await gcAssets(keys);
        // ছোট কাজের জন্য localStorage কপি (পুরনো পদ্ধতি) — বড় ছবি থাকলে বাদ
        try{
          let tot=0;for(const k in assets)tot+=assets[k].length;
          if(tot<1.5e6){const s=JSON.stringify({doc,assets,assetN,fonts,ts:o.ts});if(s.length<3.5e6)localStorage.setItem('illustra-doc2',s);else localStorage.removeItem('illustra-doc2');}
          else localStorage.removeItem('illustra-doc2');
        }catch(e){}
      }catch(e){
        try{localStorage.setItem('illustra-doc2',JSON.stringify(o));setDot('saved');}catch(_){setDot('err');}
      }
    }finally{flushing=false;if(again){again=false;clearTimeout(timer);timer=setTimeout(flush,300);}}
  }
  window.persist=function(){
    setDot('saving');dirty=1;sinceAuto++;
    clearTimeout(timer);timer=setTimeout(flush,500);
  };
  const flushNow=()=>{if(dirty){clearTimeout(timer);flush();}};
  document.addEventListener('visibilitychange',()=>{if(document.hidden)flushNow();});
  window.addEventListener('pagehide',flushNow);
  try{if(navigator.storage&&navigator.storage.persist)navigator.storage.persist();}catch(e){}

  /* ---- load newer copy from IndexedDB on start ---- */
  async function loadState(o){
    doc=Object.assign({w:1080,h:1080,ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:true,gnext:1,next:1,fonts:[]},o.doc);
    assets=o.assetKeys?await loadAssets(o.assetKeys):(o.assets||{});assetN=o.assetN||1;if(o.fonts)fonts=o.fonts;
    if(o.assetKeys){if(!stored)try{stored=new Set(await aKeys());}catch(e){stored=new Set();}for(const aid of Object.keys(assets)){ac.set(aid,{s:assets[aid],k:o.assetKeys[aid]});stored.add(o.assetKeys[aid]);}}
    Object.keys(urlCache).forEach(k=>delete urlCache[k]);
    for(const f of (doc.fonts||[]))try{await registerFont(f.name,f.aid);}catch(e){}
    doc.ax=0;doc.ay=0;selIds=[];hist=[snapshot()];hi=0;
    fitView();fullRender();
  }
  (async()=>{
    try{
      const o=await kvGet('cur');if(!o||!o.doc||!Array.isArray(o.doc.shapes)||!o.doc.shapes.length)return;
      let lsTs=0;try{const l=JSON.parse(localStorage.getItem('illustra-doc2'));lsTs=(l&&l.ts)||0;}catch(e){}
      if(o.ts>lsTs&&hi<=0){await loadState(o);toast('শেষ অটোসেভ করা কাজ ফিরে এসেছে',2200);}
    }catch(e){}
    setDot('saved');
  })();

  /* ---- versions ---- */
  const MAXAUTO=8;
  async function addVersion(name,auto){
    const o=snapObj();
    let keys=null;try{keys=await persistAssets();}catch(e){}
    const data=keys?{doc:JSON.parse(JSON.stringify(doc)),assetKeys:keys,assetN,fonts}:{doc:JSON.parse(JSON.stringify(doc)),assets,assetN,fonts};
    await verAdd({name,auto:!!auto,ts:o.ts,n:doc.shapes.length,data});
    if(auto){
      const all=(await verAll()).filter(v=>v.auto).sort((a,b)=>a.ts-b.ts);
      while(all.length>MAXAUTO){await verDel(all.shift().id);}
    }
  }
  setInterval(()=>{if(sinceAuto>=5){sinceAuto=0;addVersion('অটো সংস্করণ',true).catch(()=>{});}},5*60*1000);

  // safety copy before replacing the whole project
  const wrapAsync=(name,label)=>{
    const old=window[name];if(typeof old!=='function')return;
    window[name]=function(){
      const args=arguments;
      if(doc.shapes.length)addVersion(label,true).catch(()=>{});
      return old.apply(this,args);
    };
  };
  wrapAsync('newProject','অটো (নতুন প্রজেক্টের আগে)');
  wrapAsync('openProject','অটো (ফাইল খোলার আগে)');

  /* ---- history diff ---- */
  const ST={rect:'Rect',ellipse:'Ellipse',line:'Line',poly:'Polygon',path:'Path',text:'Text',image:'Image',sym:'Symbol'};
  function diff(a,b){
    try{
      const A=JSON.parse(a).doc,B=JSON.parse(b).doc;
      const ma=new Map(A.shapes.map(s=>[s.id,s])),mb=new Map(B.shapes.map(s=>[s.id,s]));
      const add=B.shapes.filter(s=>!ma.has(s.id)),rem=A.shapes.filter(s=>!mb.has(s.id));
      const chg=B.shapes.filter(s=>ma.has(s.id)&&JSON.stringify(ma.get(s.id))!==JSON.stringify(s));
      const p=[];
      if(add.length)p.push('＋ '+(add.length===1?(add[0].name||ST[add[0].type]||add[0].type):add.length+' অবজেক্ট'));
      if(rem.length)p.push('− '+(rem.length===1?(rem[0].name||ST[rem[0].type]||rem[0].type):rem.length+' অবজেক্ট')+' মুছেছে');
      if(chg.length)p.push('✎ '+(chg.length===1?(chg[0].name||ST[chg[0].type]||chg[0].type):chg.length+' অবজেক্ট')+' বদল');
      const nz=(o,k)=>JSON.stringify(o[k]===undefined?(k==='guides'?[]:null):o[k]);const meta=['w','h','bg','bgOn','guides'].some(k=>nz(A,k)!==nz(B,k));
      if(meta)p.push('◻ আর্টবোর্ড/গাইড');
      if(!p.length)p.push('পরিবর্তন');
      return p.join(' · ');
    }catch(e){return 'পরিবর্তন';}
  }

  /* ---- panel ---- */
  let tab='hist';
  const ago=ts=>{const m=Math.round((Date.now()-ts)/60000);return m<1?'এইমাত্র':m<60?m+' মি আগে':m<1440?Math.round(m/60)+' ঘ আগে':Math.round(m/1440)+' দিন আগে';};
  const kb=n=>n>1048576?(n/1048576).toFixed(1)+' MB':Math.round(n/1024)+' KB';
  async function panel(){
    if(pen)finishPen();layersOpen=false;
    let h=`<h3>History &amp; Versions <button class="mini" id="m-close">✕</button></h3>
    <div class="row" style="margin-bottom:8px;gap:6px"><button class="btn sm ${tab==='hist'?'pri':''}" data-hv="hist">🕘 ধাপ</button><button class="btn sm ${tab==='ver'?'pri':''}" data-hv="ver">📦 সংস্করণ</button></div>`;
    if(tab==='hist'){
      h+=`<p class="muted" style="margin:0 0 6px">যেকোনো ধাপে চাপ দিলে সেখানে ফিরে যাবে (${hi+1}/${hist.length})। নতুন কাজ করলে পরের ধাপগুলো মুছে যায়।</p>`;
      for(let i=hist.length-1;i>=0;i--){
        const cur=i===hi,fut=i>hi;
        h+=`<div class="row" data-hs="${i}" style="padding:9px 10px;margin:3px 0;border-radius:10px;background:${cur?'#3b3470':'#222233'};opacity:${fut?.5:1};cursor:pointer"><span style="width:26px;color:#8e8eac;font-size:12px">${i+1}</span><span style="flex:1;font-size:13px">${i===0?'শুরু':diff(hist[i-1],hist[i])}</span>${cur?'<span style="font-size:11px;color:#b9b0ff">বর্তমান</span>':''}</div>`;
      }
    }else{
      let list=[];try{list=(await verAll()).sort((a,b)=>b.ts-a.ts);}catch(e){}
      let usage='';try{const e=await navigator.storage.estimate();usage=`<p class="muted" style="margin:6px 0">ব্রাউজার স্টোরেজ ব্যবহৃত: ${kb(e.usage||0)}</p>`;}catch(e){}
      h+=`<div class="row" style="margin-bottom:8px"><input type="text" id="v-name" placeholder="সংস্করণের নাম (যেমন: লোগো v1)" maxlength="30"><button class="btn sm pri" id="v-save">＋ সেভ</button></div>
      <p class="muted" style="margin:0 0 6px">সংস্করণ মানে কাজের একটি কপি, পরে যেকোনো সময় ফিরে আসা যায়। অটো সংস্করণ ৫ মিনিট পরপর (পরিবর্তন থাকলে) এবং নতুন/ফাইল খোলার আগে তৈরি হয়; সর্বোচ্চ ${MAXAUTO}টি রাখা হয়।</p>`;
      h+=list.length?list.map(v=>`<div class="row" style="padding:8px 10px;margin:3px 0;border-radius:10px;background:#222233"><div style="flex:1;min-width:0"><div style="font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">${v.auto?'⏱ ':'⭐ '}${esc(v.name||'')}</div><div class="muted" style="font-size:11px">${ago(v.ts)} · ${v.n} অবজেক্ট</div></div><button class="btn sm" data-vr="${v.id}">ফিরুন</button><button class="btn sm red" data-vd="${v.id}">✕</button></div>`).join(''):'<p class="muted">এখনো কোনো সংস্করণ নেই।</p>';
      h+=usage;
    }
    sheet.innerHTML=h;modal.classList.add('show');
  }
  const hb=document.createElement('button');hb.className='ib';hb.id='b-hist';hb.setAttribute('aria-label','History');hb.textContent='🕘';
  const gb=document.getElementById('b-guides')||document.getElementById('b-snap');
  gb.insertAdjacentElement('afterend',hb);
  hb.onclick=()=>{tab='hist';panel();};

  sheet.addEventListener('click',async e=>{
    const t=e.target,row=t.closest&&t.closest('[data-hs]');
    if(t.dataset&&t.dataset.hv){tab=t.dataset.hv;panel();return;}
    if(row){const i=+row.dataset.hs;if(i!==hi&&hist[i]){hi=i;loadSnap(hist[hi]);fullRender();updateHeader();persist();}panel();return;}
    if(t.id==='v-save'){const n=($('v-name').value||'').trim()||('সংস্করণ '+new Date().toLocaleTimeString('bn-BD',{hour:'2-digit',minute:'2-digit'}));try{await addVersion(n,false);toast('সংস্করণ সেভ হয়েছে',1600);}catch(err){toast('সেভ করা যায়নি (স্টোরেজ)',2600);}panel();return;}
    if(t.dataset&&t.dataset.vd){try{await verDel(+t.dataset.vd);}catch(err){}panel();return;}
    if(t.dataset&&t.dataset.vr){
      try{
        const v=(await verAll()).find(x=>x.id===+t.dataset.vr);if(!v)return;
        await addVersion('অটো (ফেরার আগে)',true);
        await loadState(v.data);commit();closeModal();toast('"'+(v.name||'সংস্করণ')+'" ফিরে এসেছে',2200);
      }catch(err){toast('ফিরতে ব্যর্থ',2600);}
    }
  });
  window.__illustraStep2={addVersion,verAll,flush,kvGet,aKeys,loadAssets};
})();

;
/* ==== pro10.js ==== */
/* ===== Step 3: Appearance panel (extra fills/strokes), Opacity Mask, Graphic styles ===== */
(function(){
  const oldGeom=window.geom,oldAllDefs=window.allDefs,oldRender=window.renderShape,oldX=window.xformS;
  const hex2=c=>/^#[0-9a-f]{6}$/i.test(c||'')?c:'#000000';
  const inv=c=>{c=hex2(c);return '#'+[1,3,5].map(i=>(255-parseInt(c.substr(i,2),16)).toString(16).padStart(2,'0')).join('');};

  /* ---- extra fill / stroke layers ---- */
  const layerAttr=(s,L,i)=>{
    const op=s.op<1?` opacity="${s.op}"`:'';
    if(L.k==='fill')return `fill="${L.g?`url(#l${s.id}_${i})`:hex2(L.c)}" fill-opacity="${L.a==null?1:L.a}" stroke="none"${op}`;
    const sw=Math.max(.1,+L.w||1),da=L.dash==='dash'?` stroke-dasharray="${sw*3} ${sw*2}"`:L.dash==='dot'?` stroke-dasharray="0.01 ${sw*2}"`:'';
    return `fill="none" stroke="${hex2(L.c)}" stroke-opacity="${L.a==null?1:L.a}" stroke-width="${sw}" stroke-linejoin="round" stroke-linecap="round"${da}${op}`;
  };
  window.geom=function(s,a,ex){
    const b=oldGeom(s,a,ex);
    if(!s.ap||!s.ap.length||s.type==='image'||s.type==='sym'||/transparent/.test(a))return b;
    let below='',above='';
    s.ap.forEach((L,i)=>{
      if(L.vis===false||(L.k==='fill'&&s.type==='line'))return;
      const g=oldGeom(s,layerAttr(s,L,i),ex);
      if(L.below)below+=g;else above+=g;
    });
    return below+b+above;
  };
  const apDefs=list=>list.filter(s=>s.ap&&s.ap.length).map(s=>s.ap.map((L,i)=>{
    if(L.k!=='fill'||!L.g)return '';
    const r=(L.ang||0)*Math.PI/180,dx=Math.cos(r)/2,dy=Math.sin(r)/2;
    return `<linearGradient id="l${s.id}_${i}" x1="${.5-dx}" y1="${.5-dy}" x2="${.5+dx}" y2="${.5+dy}"><stop offset="0" stop-color="${hex2(L.c)}"/><stop offset="1" stop-color="${hex2(L.c2||'#ffffff')}"/></linearGradient>`;
  }).join('')).join('');

  /* ---- opacity mask ---- */
  const invShape=m=>{
    const c=clone(m);
    c.fill=inv(c.fill);c.fill2=inv(c.fill2);c.stroke=inv(c.stroke);
    if(c.gs&&c.gs.stops)c.gs.stops.forEach(t=>{t.c=inv(t.c);});
    if(c.pat)c.pat=null;
    return c;
  };
  const omDefs=list=>list.filter(s=>s.om&&s.om.shape).map(s=>{
    const m=s.om.shape;m.id=-s.id;m.vis=true;
    const ms=s.om.inv?invShape(m):m;
    return oldAllDefs([ms])+`<mask id="o${s.id}" maskUnits="userSpaceOnUse" x="-50000" y="-50000" width="100000" height="100000">${s.om.inv?'<rect x="-50000" y="-50000" width="100000" height="100000" fill="#fff"/>':''}${window.renderShape(ms,true)}</mask>`;
  }).join('');
  window.allDefs=function(list){return oldAllDefs(list)+apDefs(list)+omDefs(list);};
  window.renderShape=function(s,ex){
    const h=oldRender(s,ex);
    return s.om&&s.om.shape?`<g mask="url(#o${s.id})">${h}</g>`:h;
  };
  window.xformS=function(s,M){oldX(s,M);if(s.om&&s.om.shape)oldX(s.om.shape,M);};

  function makeOM(){
    const sels=getSels();
    if(sels.length<2){toast('২+ shape সিলেক্ট করুন: সবচেয়ে উপরেরটি mask হবে',2800);return;}
    const order=doc.shapes.filter(s=>sels.includes(s)),mask=order[order.length-1],targets=order.slice(0,-1);
    targets.forEach(t=>{const m=clone(mask);m.id=-t.id;m.vis=true;delete m.om;t.om={shape:m,inv:false};});
    doc.shapes=doc.shapes.filter(s=>s!==mask);
    selIds=targets.map(t=>t.id);commit();fullRender();
    toast('Opacity mask তৈরি: সাদা = দেখা যায়, কালো = লুকানো',3000);
  }
  function releaseOM(){
    const sels=getSels().filter(s=>s.om);if(!sels.length){toast('সিলেক্ট করা shape-এ opacity mask নেই',2200);return;}
    const ns=clone(sels[0].om.shape);ns.id=doc.next++;ns.vis=true;ns.name='Mask shape';
    sels.forEach(s=>delete s.om);
    doc.shapes.push(ns);selIds=sels.map(s=>s.id).concat(ns.id);commit();fullRender();toast('Opacity mask খোলা হয়েছে',2000);
  }

  /* ---- graphic styles ---- */
  const SK=['fillOn','fill','fill2','grad','gs','pat','stroke','sw','dash','cap','join','op','shOn','shx','shy','shb','shc','sho','bl','bm','ap'];
  const LS=()=>{try{return JSON.parse(localStorage.getItem('illustra-gstyles'))||[];}catch(e){return [];}};
  const SV=a=>{try{localStorage.setItem('illustra-gstyles',JSON.stringify(a));}catch(e){}};

  /* ---- panel ---- */
  const one=()=>{const s=getSels();return s.length===1?s[0]:null;};
  function panel(){
    if(pen)finishPen();layersOpen=false;
    const sels=getSels();
    if(!sels.length){toast('আগে কিছু সিলেক্ট করুন',1800);return;}
    const S=one();let h=`<h3>Appearance &amp; Masks <button class="mini" id="m-close">✕</button></h3>`;
    const ro=`style="display:flex;align-items:center;gap:6px;margin:5px 0;padding:8px;border-radius:10px;background:#222233"`;
    if(S&&S.type!=='image'&&S.type!=='sym'){
      h+=`<p class="muted" style="margin:0 0 6px">একই অবজেক্টে একাধিক Fill ও Stroke। পিছনে/সামনে বেছে সাজান।</p>`;
      const L=S.ap||[];
      L.forEach((l,i)=>{
        h+=`<div ${ro}><button class="btn sm" data-ap-eye="${i}">${l.vis===false?'🚫':'👁'}</button><b style="font-size:12px;width:46px">${l.k==='fill'?'▣ Fill':'▭ Line'}</b>
        <input type="color" data-ap="c" data-i="${i}" value="${hex2(l.c)}" style="width:34px;height:30px;border:0;padding:0;background:none">
        ${l.k==='fill'&&l.g?`<input type="color" data-ap="c2" data-i="${i}" value="${hex2(l.c2||'#ffffff')}" style="width:34px;height:30px;border:0;padding:0;background:none">`:''}
        <span class="muted" style="font-size:11px">${l.below?'পিছনে':'সামনে'}</span>
        <span style="flex:1"></span><button class="btn sm" data-ap-up="${i}">↑</button><button class="btn sm" data-ap-dn="${i}">↓</button><button class="btn sm red" data-ap-del="${i}">✕</button></div>
        <div style="display:flex;align-items:center;gap:6px;margin:-2px 0 6px 8px;flex-wrap:wrap">
          <label class="muted" style="font-size:11px">অস্পষ্ট</label><input type="range" min="0" max="1" step="0.05" value="${l.a==null?1:l.a}" data-ap="a" data-i="${i}" style="flex:1;min-width:70px;accent-color:#7c6cff">
          ${l.k==='stroke'?`<label class="muted" style="font-size:11px">মোটা</label><input type="number" min="0.5" step="1" value="${l.w||4}" data-ap="w" data-i="${i}" style="width:58px;background:#262637;color:#fff;border:1px solid #34344c;border-radius:8px;padding:5px">
          <select data-ap="dash" data-i="${i}" style="background:#262637;color:#fff;border:1px solid #34344c;border-radius:8px;padding:5px"><option value="" ${!l.dash?'selected':''}>সলিড</option><option value="dash" ${l.dash==='dash'?'selected':''}>ড্যাশ</option><option value="dot" ${l.dash==='dot'?'selected':''}>ডট</option></select>`:`<label class="muted" style="font-size:11px"><input type="checkbox" data-ap="g" data-i="${i}" ${l.g?'checked':''}> গ্রেডিয়েন্ট</label>${l.g?`<input type="number" value="${l.ang||0}" data-ap="ang" data-i="${i}" style="width:56px;background:#262637;color:#fff;border:1px solid #34344c;border-radius:8px;padding:5px" title="কোণ°">`:''}`}
          <label class="muted" style="font-size:11px"><input type="checkbox" data-ap="below" data-i="${i}" ${l.below?'checked':''}> পিছনে</label>
        </div>`;
      });
      h+=`<div ${ro}><b style="font-size:12px">◼ মূল লুক</b><span class="muted" style="font-size:11px;flex:1">Fill: ${S.fillOn?S.fill:'নেই'} · Line: ${S.sw>0?S.stroke+' '+S.sw:'নেই'} (নিচের Properties-এ বদলান)</span></div>
      <div class="row" style="gap:6px;margin:8px 0 12px;flex-wrap:wrap"><button class="btn sm pri" id="ap-addf">＋ Fill</button><button class="btn sm pri" id="ap-adds">＋ Stroke</button>${L.length?'<button class="btn sm" id="ap-clr">সব Extra মুছুন</button>':''}</div>`;
    }else if(S){h+=`<p class="muted">ছবি/সিম্বলে Extra Fill/Stroke নেই। নিচে Mask ও Style ব্যবহার করুন।</p>`;}
    else h+=`<p class="muted" style="margin:0 0 6px">${sels.length}টি অবজেক্ট সিলেক্ট। Extra Fill/Stroke-এর জন্য ১টি সিলেক্ট করুন।</p>`;

    const hasOM=sels.some(s=>s.om),hasCP=sels.some(s=>s.cp);
    h+=`<h3 style="font-size:14px;margin-top:6px">Masks</h3>
    <p class="muted" style="margin:0 0 6px">২+ shape সিলেক্ট করুন; সবচেয়ে উপরেরটি mask হবে।</p>
    <div class="row" style="gap:6px;flex-wrap:wrap;margin-bottom:6px"><button class="btn sm" id="mk-clip">✂ Clipping mask</button>${hasCP?'<button class="btn sm" id="mk-unclip">খুলুন</button>':''}
    <button class="btn sm" id="mk-om">◐ Opacity mask</button>${hasOM?`<button class="btn sm" id="mk-unom">খুলুন</button><button class="btn sm ${sels.find(s=>s.om).om.inv?'on':''}" id="mk-inv">⇄ Invert</button>`:''}</div>
    <p class="muted" style="margin:0 0 8px">Opacity mask-এ mask shape-এ গ্রেডিয়েন্ট (সাদা→কালো) দিলে নরম ফেড হয়।</p>`;

    const st=LS();
    h+=`<h3 style="font-size:14px;margin-top:6px">Graphic styles</h3>
    <div class="row" style="margin-bottom:6px"><input type="text" id="gs-name" placeholder="স্টাইলের নাম" maxlength="24"><button class="btn sm pri" id="gs-save" ${S?'':'disabled'}>＋ বর্তমান লুক সেভ</button></div>`;
    h+=st.length?st.map((x,i)=>`<div ${ro}><span style="flex:1;font-size:13px">${esc(x.name)}</span><button class="btn sm" data-gs-apply="${i}">প্রয়োগ</button><button class="btn sm red" data-gs-del="${i}">✕</button></div>`).join(''):'<p class="muted">কোনো স্টাইল সেভ নেই। একটি অবজেক্ট সাজিয়ে সেভ করুন, পরে অন্য অবজেক্টে এক চাপে লাগান।</p>';
    sheet.innerHTML=h;modal.classList.add('show');
  }
  const btn=document.createElement('button');btn.className='btn sm';btn.id='sb-ap';btn.textContent='🎨 Appearance';
  document.getElementById('sb-xf').insertAdjacentElement('afterend',btn);
  btn.onclick=panel;

  const upd=(t,live)=>{
    const S=one();if(!S||!S.ap)return;const i=+t.dataset.i,l=S.ap[i];if(!l)return;
    const k=t.dataset.ap,v=t.type==='checkbox'?t.checked:t.value;
    if(k==='a')l.a=+v;else if(k==='w')l.w=Math.max(.5,+v||1);else if(k==='ang')l.ang=+v||0;
    else if(k==='g'||k==='below')l[k]=!!v;else l[k]=v;
    render();
  };
  sheet.addEventListener('input',e=>{const t=e.target;if(t.dataset&&t.dataset.ap&&(t.type==='range'||t.type==='color'))upd(t,true);});
  sheet.addEventListener('change',e=>{
    const t=e.target;if(!t.dataset||!t.dataset.ap)return;
    upd(t);commit();if(t.type==='checkbox'||t.dataset.ap==='dash')panel();
  });
  sheet.addEventListener('click',e=>{
    const t=e.target,d=t.dataset||{},S=one();
    const add=l=>{if(!S)return;(S.ap=S.ap||[]).push(l);commit();render();panel();};
    if(t.id==='ap-addf'){add({k:'fill',c:'#ff7a59',a:1,vis:true,below:false});return;}
    if(t.id==='ap-adds'){add({k:'stroke',c:'#ffffff',a:1,w:Math.max(6,(S&&S.sw||0)+6),vis:true,below:true});return;}
    if(t.id==='ap-clr'&&S){delete S.ap;commit();render();panel();return;}
    if(d.apEye!=null&&S){const l=S.ap[+d.apEye];l.vis=l.vis===false;commit();render();panel();return;}
    if(d.apDel!=null&&S){S.ap.splice(+d.apDel,1);if(!S.ap.length)delete S.ap;commit();render();panel();return;}
    if((d.apUp!=null||d.apDn!=null)&&S){const i=+(d.apUp!=null?d.apUp:d.apDn),j=d.apUp!=null?i-1:i+1;if(j>=0&&j<S.ap.length){[S.ap[i],S.ap[j]]=[S.ap[j],S.ap[i]];commit();render();panel();}return;}
    if(t.id==='mk-clip'){makeClip();panel();return;}
    if(t.id==='mk-unclip'){releaseClip();panel();return;}
    if(t.id==='mk-om'){makeOM();panel();return;}
    if(t.id==='mk-unom'){releaseOM();panel();return;}
    if(t.id==='mk-inv'){getSels().forEach(s=>{if(s.om)s.om.inv=!s.om.inv;});commit();render();panel();return;}
    if(t.id==='gs-save'&&S){
      const n=($('gs-name').value||'').trim()||('স্টাইল '+(LS().length+1)),o={};
      SK.forEach(k=>{if(S[k]!==undefined)o[k]=clone(S[k]);});
      const a=LS();a.push({name:n,o});SV(a);toast('স্টাইল সেভ হয়েছে',1600);panel();return;
    }
    if(d.gsApply!=null){
      const x=LS()[+d.gsApply];if(!x)return;
      getSels().forEach(s=>{if(s.type==='image'||s.type==='sym')return;SK.forEach(k=>{if(x.o[k]!==undefined)s[k]=clone(x.o[k]);else delete s[k];});if(!s.ap)delete s.ap;});
      commit();fullRender();toast('স্টাইল লাগানো হয়েছে',1600);panel();return;
    }
    if(d.gsDel!=null){const a=LS();a.splice(+d.gsDel,1);SV(a);panel();return;}
  });
})();

;
/* ==== pro11.js ==== */
/* ===== Step 4: Width tool, Curvature tool, Pattern/Art brush (Stroke Art), Recolor ===== */
(function(){
  const NS='http://www.w3.org/2000/svg';
  const ADD=(id,label,hint,icon)=>{TOOLINFO[id]=[label,hint];ICONS[id]=icon;};
  ADD('curv','Curvature','ট্যাপ করে পয়েন্ট বসান — বাঁকা লাইন নিজে তৈরি হয়। পয়েন্টে আবার ট্যাপ = কোণা/মসৃণ বদল। প্রথম পয়েন্টে ট্যাপ = বন্ধ','<path d="M3 17C7 5 13 5 15 12s4 6 6 2"/><circle cx="3" cy="17" r="1.6"/><circle cx="15" cy="12" r="1.6"/><circle cx="21" cy="14" r="1.6"/>');
  ADD('width','Width','পাথ সিলেক্ট করে লাইনের কোনো জায়গা ধরে টানুন — সেখানে মোটা/সরু হবে','<path d="M3 12c4-6 6-6 9 0s5 6 9 0"/><path d="M12 5v14" stroke-dasharray="2 2"/>');
  const grp=GROUPS.find(g=>g[0]==='pen');if(!grp[2].includes('curv'))grp[2].push('curv','width');
  NOBOX_TOOLS.push('curv','width');

  /* keep the pen path alive when switching Pen <-> Curvature */
  const oldSetTool=window.setTool;
  window.setTool=function(t){
    if(pen&&(t==='curv'||t==='pen')&&(tool==='curv'||tool==='pen')){
      tool=t;GROUPS.forEach(g=>{if(g[2].includes(t))groupCur[g[0]]=t;});
      renderTools();render();renderProps();updateBars();return;
    }
    return oldSetTool(t);
  };

  /* ---------------- Curvature tool ---------------- */
  function curvCalc(){
    const n=pen.nodes;if(!n.length)return;
    const sm=smoothNodes(n.map(q=>[q.x,q.y]),!!pen.closed,1/6);
    n.forEach((q,i)=>{
      if(q.corner){q.ix=q.ox=q.x;q.iy=q.oy=q.y;q.smooth=false;}
      else{q.ix=sm[i].ix;q.iy=sm[i].iy;q.ox=sm[i].ox;q.oy=sm[i].oy;q.smooth=true;}
    });
  }
  NEWT.curv=(e,p)=>{
    if(!pen)pen={nodes:[],drag:false};
    const n=pen.nodes,R=16/view.z;
    let bi=-1,bd=1e9;n.forEach((q,i)=>{const d=Math.hypot(p.x-q.x,p.y-q.y);if(d<R&&d<bd){bd=d;bi=i;}});
    if(bi===0&&n.length>=3&&!pen.closed){pen.closed=true;curvCalc();finishPen(true);return;}
    if(bi>=0){n[bi].corner=!n[bi].corner;pen.sel=bi;curvCalc();updateBars();renderOverlay();toast(n[bi].corner?'কোণা পয়েন্ট':'মসৃণ পয়েন্ট',900);return;}
    const q={x:snap(p.x),y:snap(p.y)};
    const nd=mkNode(q.x,q.y);nd.smooth=true;n.push(nd);pen.sel=n.length-1;pen.closed=false;
    curvCalc();updateBars();renderOverlay();
  };

  /* ---------------- path sampling ---------------- */
  let hid=null;const cache=new Map();
  const hp=()=>{if(!hid){const sv=document.createElementNS(NS,'svg');sv.style.cssText='position:absolute;left:-9999px;top:0;width:0;height:0';document.body.appendChild(sv);hid=document.createElementNS(NS,'path');sv.appendChild(hid);}return hid;};
  function dOf(s){
    if(s.type==='line')return `M${s.x1} ${s.y1}L${s.x2} ${s.y2}`;
    if(s.type==='path'&&s.nodes&&s.nodes.length>1)return subD(s.nodes,!!s.closed);
    if(['rect','ellipse','poly'].includes(s.type)){try{const c=clone(s);toPath(c);if(c.nodes&&c.nodes.length>1)return subD(c.nodes,!!c.closed);}catch(e){}}
    return null;
  }
  function sample(s,nOverride){
    const d=dOf(s);if(!d)return null;
    const key=d+'|'+(nOverride||0);if(cache.has(key))return cache.get(key);
    const el=hp();el.setAttribute('d',d);
    let L=0;try{L=el.getTotalLength();}catch(e){}
    if(!(L>0))return null;
    const N=nOverride||Math.max(24,Math.min(500,Math.round(L/4)));
    const pts=[];for(let i=0;i<=N;i++){const q=el.getPointAtLength(L*i/N);pts.push([q.x,q.y]);}
    const out={pts,L,N};
    if(cache.size>200)cache.clear();cache.set(key,out);return out;
  }
  const fAt=(vw,t)=>{
    if(!vw||!vw.length)return 1;
    if(t<=vw[0].t)return vw[0].f;
    for(let i=1;i<vw.length;i++){
      if(t<=vw[i].t){const a=vw[i-1],b=vw[i],u=(t-a.t)/Math.max(1e-6,b.t-a.t),k=(1-Math.cos(Math.PI*u))/2;return a.f+(b.f-a.f)*k;}
    }
    return vw[vw.length-1].f;
  };

  /* ---------------- pattern brush motifs ---------------- */
  const star=(()=>{let d='';for(let i=0;i<10;i++){const r=i%2?.2:.5,a=-Math.PI/2+i*Math.PI/5;d+=(i?'L':'M')+(r*Math.cos(a)).toFixed(3)+' '+(r*Math.sin(a)).toFixed(3);}return d+'z';})();
  const MOT={
    dot:'M-.5 0a.5 .5 0 1 0 1 0a.5 .5 0 1 0 -1 0z',square:'M-.5-.5h1v1h-1z',diamond:'M-.5 0L0-.5L.5 0L0 .5z',
    triangle:'M-.5-.5L.5 0L-.5 .5z',arrow:'M-.5-.15H.1V-.4L.5 0L.1 .4V.15H-.5z',star,
    heart:'M0 .45C-.7-.05-.45-.5 0-.2C.45-.5 .7-.05 0 .45z',leaf:'M-.5 0C-.2-.5 .2-.5 .5 0C.2 .5-.2 .5-.5 0z'
  };
  const MNAME={dot:'● বিন্দু',square:'■ বর্গ',diamond:'◆ হীরা',triangle:'▶ ত্রিভুজ',arrow:'➤ তীর',star:'★ তারা',heart:'♥ হার্ট',leaf:'❧ পাতা'};

  /* ---------------- geometry hook ---------------- */
  const oldGeom=window.geom;
  window.geom=function(s,a,ex){
    if(/transparent/.test(a)||(!s.vw&&!s.pb))return oldGeom(s,a,ex);
    const op=(a.match(/ opacity="[^"]*"/)||[''])[0];
    /* pattern brush */
    if(s.pb&&s.pb.m&&dOf(s)){
      const P=s.pb,sm=sample(s,600);
      if(sm){
        const a2=P.keep?a:a.replace(/stroke="[^"]*"/,'stroke="none"');
        const size=Math.max(2,P.size||20),step=Math.max(1,size*(1+(P.gap==null?.2:P.gap)));
        const d=P.m==='custom'?P.d:MOT[P.m]||MOT.dot,col=s.stroke&&s.stroke!=='none'?s.stroke:(s.fill||'#000000');
        const pts=sm.pts;let out='',acc=0,next=step/2,cnt=0;
        for(let i=1;i<pts.length&&cnt<900;i++){
          const [x0,y0]=pts[i-1],[x1,y1]=pts[i],seg=Math.hypot(x1-x0,y1-y0);
          if(seg<1e-6){continue;}
          while(acc+seg>=next&&cnt<900){
            const u=(next-acc)/seg,x=x0+(x1-x0)*u,y=y0+(y1-y0)*u,ang=P.rot===false?0:Math.atan2(y1-y0,x1-x0)*180/Math.PI;
            out+=`<path d="${d}" transform="translate(${x.toFixed(2)} ${y.toFixed(2)}) rotate(${ang.toFixed(1)}) scale(${size})" fill="${col}"/>`;
            next+=step;cnt++;
          }
          acc+=seg;
        }
        return oldGeom(s,a2,ex)+`<g${op}>${out}</g>`;
      }
    }
    /* variable width */
    if(s.vw&&s.vw.length&&s.sw>0&&(s.type==='line'||(s.type==='path'&&!s.closed))){
      const sm=sample(s);
      if(sm){
        const rad=sm.pts.map((_,i)=>Math.max(.15,s.sw*fAt(s.vw,i/sm.N)/2));
        const poly=outlinePoly(sm.pts,rad);
        const a2=a.replace(/stroke="[^"]*"/,'stroke="none"');
        return oldGeom(s,a2,ex)+`<polygon points="${poly.map(q=>q[0].toFixed(2)+','+q[1].toFixed(2)).join(' ')}" fill="${s.stroke}"${op}/>`;
      }
    }
    return oldGeom(s,a,ex);
  };

  /* ---------------- Width tool ---------------- */
  const hitId=t=>{const g=t.closest&&t.closest('[data-id]');return g?+g.dataset.id:null;};
  const okW=s=>s&&(s.type==='line'||(s.type==='path'&&!s.closed));
  NEWT.width=(e,p,t)=>{
    const id=hitId(t);let S=getSel();
    if(id!=null&&(!S||S.id!==id)){setSel([id]);S=getSel();if(!okW(S)){toast('Width শুধু খোলা পাথ/লাইনে চলে',2200);}return;}
    if(!okW(S)){if(id==null)setSel([]);return;}
    const sm=sample(S);if(!sm)return;
    let bi=-1,bd=1e9;sm.pts.forEach((q,i)=>{const d=Math.hypot(q[0]-p.x,q[1]-p.y);if(d<bd){bd=d;bi=i;}});
    if(bd*view.z>44){return;}
    if(!(S.sw>0))S.sw=8;
    const tt=bi/sm.N,q0=sm.pts[bi];
    action={type:'width',t:tt,q0,moved:false,
      cm:(a,q)=>{
        a.moved=true;
        const dist=Math.hypot(q.x-a.q0[0],q.y-a.q0[1]);
        const f=Math.min(8,Math.max(.05,2*dist/Math.max(1,S.sw)));
        let vw=S.vw&&S.vw.length?S.vw.map(x=>({...x})):[{t:0,f:1},{t:1,f:1}];
        const j=vw.findIndex(x=>Math.abs(x.t-a.t)<.03);
        if(j>=0)vw[j]={t:vw[j].t,f};else{vw.push({t:a.t,f});vw.sort((x,y)=>x.t-y.t);}
        S.vw=vw;render();
      },
      cu:a=>{if(a.moved)commit();render();renderProps();updateBars();}};
  };
  const oldOv=window.renderOverlay;
  window.renderOverlay=function(){
    oldOv();
    try{
      if(tool!=='width')return;
      const S=getSel();if(!okW(S))return;
      const sm=sample(S);if(!sm)return;
      const z=view.z;let h=`<path d="${dOf(S)}" fill="none" stroke="#7c6cff" stroke-width="${1.4/z}" pointer-events="none"/>`;
      (S.vw||[]).forEach(v=>{const q=sm.pts[Math.round(v.t*sm.N)];if(q)h+=`<rect x="${q[0]-5/z}" y="${q[1]-5/z}" width="${10/z}" height="${10/z}" transform="rotate(45 ${q[0]} ${q[1]})" fill="#fff" stroke="#7c6cff" stroke-width="${1.4/z}" pointer-events="none"/>`;});
      over.insertAdjacentHTML('beforeend',S.m?`<g transform="matrix(${S.m.map(num4).join(' ')})">${h}</g>`:h);
    }catch(e){}
  };

  /* ---------------- Stroke Art sheet ---------------- */
  const PROF={
    taper2:[{t:0,f:.05},{t:.5,f:1},{t:1,f:.05}],taperEnd:[{t:0,f:1},{t:1,f:.05}],taperStart:[{t:0,f:.05},{t:1,f:1}],
    bulge:[{t:0,f:.3},{t:.5,f:1.6},{t:1,f:.3}],pulse:[{t:0,f:.3},{t:.17,f:1.2},{t:.33,f:.3},{t:.5,f:1.2},{t:.67,f:.3},{t:.83,f:1.2},{t:1,f:.3}],
    brush:[{t:0,f:.2},{t:.12,f:1},{t:.7,f:.8},{t:1,f:.05}]
  };
  const PNAME={taper2:'দুই মাথা সরু',taperEnd:'শেষ সরু',taperStart:'শুরু সরু',bulge:'মাঝে মোটা',pulse:'ঢেউ',brush:'ব্রাশ স্ট্রোক'};
  const prevSvg=d=>`<svg viewBox="-.6 -.6 1.2 1.2" width="26" height="26" fill="currentColor"><path d="${d}"/></svg>`;
  function artSheet(){
    if(pen)finishPen();layersOpen=false;
    const sels=getSels(),S=sels.length===1?sels[0]:null;
    if(!sels.length){toast('আগে একটি পাথ/লাইন সিলেক্ট করুন',2000);return;}
    const ok=S&&dOf(S);
    let h=`<h3>Stroke Art <button class="mini" id="m-close">✕</button></h3>`;
    const inp=`style="background:#262637;color:#fff;border:1px solid #34344c;border-radius:8px;padding:6px"`;
    if(ok){
      h+=`<h3 style="font-size:14px">Width profile ${okW(S)?'':'<span class="muted" style="font-size:11px">(খোলা পাথ/লাইনে)</span>'}</h3>
      <div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:6px">${Object.keys(PROF).map(k=>`<button class="btn sm" data-prof="${k}">${PNAME[k]}</button>`).join('')}<button class="btn sm red" id="prof-clr">সমান মোটা</button></div>
      <div class="row" style="margin-bottom:10px"><label>বেস মোটা</label><input type="number" min="1" step="1" id="art-sw" value="${S.sw||8}" ${inp}></div>
      <p class="muted" style="margin:0 0 10px">নিজের মতো: Width টুল (Pen গ্রুপে) নিয়ে লাইনের কোনো জায়গা ধরে বাইরে টানুন।</p>
      <h3 style="font-size:14px">Pattern brush</h3>
      <div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:6px">${Object.keys(MOT).map(k=>`<button class="btn sm ${S.pb&&S.pb.m===k?'pri':''}" data-motif="${k}" title="${MNAME[k]}">${prevSvg(MOT[k])}</button>`).join('')}</div>`;
      if(S.pb){
        h+=`<div class="row" style="margin:6px 0"><label style="width:64px">সাইজ</label><input type="range" min="4" max="200" value="${S.pb.size||20}" data-pb="size" style="flex:1;accent-color:#7c6cff"><span class="v">${S.pb.size||20}</span></div>
        <div class="row" style="margin:6px 0"><label style="width:64px">ফাঁক %</label><input type="range" min="0" max="300" value="${Math.round((S.pb.gap==null?.2:S.pb.gap)*100)}" data-pb="gap" style="flex:1;accent-color:#7c6cff"><span class="v">${Math.round((S.pb.gap==null?.2:S.pb.gap)*100)}</span></div>
        <div class="row" style="margin:6px 0"><input type="checkbox" data-pb="rot" ${S.pb.rot===false?'':'checked'}><label style="color:#e8e8f4">পাথের দিকে ঘুরবে</label><input type="checkbox" data-pb="keep" ${S.pb.keep?'checked':''} style="margin-left:12px"><label style="color:#e8e8f4">মূল লাইনও থাকবে</label></div>
        <div class="row" style="margin:6px 0"><button class="btn sm red" id="pb-clr">Pattern brush সরান</button></div>
        <p class="muted" style="margin:0 0 6px">রং = পাথের Stroke রং। বদলাতে Properties-এ Stroke রং বদলান।</p>`;
      }
    }else{
      h+=`<p class="muted">Width ও Pattern brush-এর জন্য ১টি পাথ/লাইন/আকার সিলেক্ট করুন।</p>`;
    }
    h+=`<h3 style="font-size:14px;margin-top:8px">নিজের শেপ দিয়ে ব্রাশ</h3><p class="muted" style="margin:0 0 6px">২+ shape সিলেক্ট করুন: সবচেয়ে উপরেরটি টাইল হবে, বাকিগুলোতে বসবে।</p>
    <button class="btn sm" id="pb-custom">⬡ উপরের shape থেকে টাইল</button>`;
    sheet.innerHTML=h;modal.classList.add('show');
  }
  const bar=document.getElementById('selbar'),ref=document.getElementById('sb-ap')||document.getElementById('sb-xf');
  const ab=document.createElement('button');ab.className='btn sm';ab.id='sb-art';ab.textContent='〰 Stroke Art';ref.insertAdjacentElement('afterend',ab);
  const rb=document.createElement('button');/* সদৃশ Recolor বাটন সরানো — pro45 এর 🔄 Recolor রাখা হয়েছে */
  ab.onclick=artSheet;
  {const st=document.createElement('style');st.textContent='#selbar{flex-wrap:nowrap !important;overflow-x:auto;justify-content:flex-start !important;-webkit-overflow-scrolling:touch}#selbar .btn{flex:none;white-space:nowrap}';document.head.appendChild(st);}

  sheet.addEventListener('click',e=>{
    const t=(e.target.closest&&e.target.closest('button'))||e.target,d=t.dataset||{},S=getSels().length===1?getSels()[0]:null;
    if(d.prof&&S){if(!okW(S)){toast('খোলা পাথ/লাইন লাগবে',1800);return;}if(!(S.sw>0))S.sw=8;S.vw=PROF[d.prof].map(x=>({...x}));commit();render();artSheet();return;}
    if(t.id==='prof-clr'&&S){delete S.vw;commit();render();artSheet();return;}
    if(d.motif&&S){S.pb=Object.assign({size:Math.max(10,(S.sw||4)*3),gap:.2,rot:true,keep:false},S.pb||{},{m:d.motif});delete S.pb.d;if(S.type==='line'&&S.sw<1)S.sw=2;commit();render();artSheet();return;}
    if(t.id==='pb-clr'&&S){delete S.pb;commit();render();artSheet();return;}
    if(t.id==='pb-custom'){
      const sels=getSels();if(sels.length<2){toast('২+ shape সিলেক্ট করুন',2000);return;}
      const order=doc.shapes.filter(s=>sels.includes(s)),tile=order[order.length-1],tg=order.slice(0,-1);
      const c=clone(tile);try{toPath(c);}catch(err){}
      if(!c.nodes||c.nodes.length<2){toast('টাইল হিসেবে আকার/পাথ লাগবে',2400);return;}
      const xs=c.nodes.map(n=>n.x).concat(c.nodes.map(n=>n.ix),c.nodes.map(n=>n.ox)),ys=c.nodes.map(n=>n.y).concat(c.nodes.map(n=>n.iy),c.nodes.map(n=>n.oy));
      const x0=Math.min(...xs),x1=Math.max(...xs),y0=Math.min(...ys),y1=Math.max(...ys),k=1/Math.max(x1-x0,y1-y0,1e-6),cx=(x0+x1)/2,cy=(y0+y1)/2;
      c.nodes.forEach(n=>{['','i','o'].forEach(pf=>{n[pf+'x']=(n[pf+'x']-cx)*k;n[pf+'y']=(n[pf+'y']-cy)*k;});});
      const dd=subD(c.nodes,!!c.closed);
      tg.forEach(s=>{s.pb={m:'custom',d:dd,size:Math.max(10,(s.sw||4)*3),gap:.2,rot:true,keep:false};});
      doc.shapes=doc.shapes.filter(s=>s!==tile);selIds=tg.map(s=>s.id);commit();fullRender();closeModal();toast('কাস্টম Pattern brush বসেছে',2200);return;
    }
  });
  sheet.addEventListener('input',e=>{
    const t=e.target,S=getSels().length===1?getSels()[0]:null;if(!S||!t.dataset)return;
    if(t.dataset.pb==='size'||t.dataset.pb==='gap'){
      const v=+t.value;if(t.dataset.pb==='size')S.pb.size=v;else S.pb.gap=v/100;
      if(t.nextElementSibling)t.nextElementSibling.textContent=v;render();
    }
  });
  sheet.addEventListener('change',e=>{
    const t=e.target,S=getSels().length===1?getSels()[0]:null;if(!S||!t.dataset)return;
    if(t.id==='art-sw'){S.sw=Math.max(1,+t.value||1);commit();render();return;}
    if(t.dataset.pb){
      if(t.type==='checkbox'){S.pb[t.dataset.pb]=t.checked;}
      commit();render();
    }
  });

  /* ---------------- Recolor ---------------- */
  const H2=c=>{c=(c||'').toLowerCase();if(/^#[0-9a-f]{3}$/.test(c))c='#'+c[1]+c[1]+c[2]+c[2]+c[3]+c[3];return /^#[0-9a-f]{6}$/.test(c)?c:null;};
  const rgb=c=>[1,3,5].map(i=>parseInt(c.substr(i,2),16)/255);
  const toHex=a=>'#'+a.map(v=>Math.round(Math.min(1,Math.max(0,v))*255).toString(16).padStart(2,'0')).join('');
  function rgb2hsl([r,g,b]){const mx=Math.max(r,g,b),mn=Math.min(r,g,b),l=(mx+mn)/2;let h=0,s=0;if(mx!==mn){const d=mx-mn;s=l>.5?d/(2-mx-mn):d/(mx+mn);h=mx===r?(g-b)/d+(g<b?6:0):mx===g?(b-r)/d+2:(r-g)/d+4;h*=60;}return [h,s,l];}
  function hsl2rgb([h,s,l]){h=((h%360)+360)%360/360;if(!s)return [l,l,l];const q=l<.5?l*(1+s):l+s-l*s,p=2*l-q,f=t=>{t=(t+1)%1;return t<1/6?p+(q-p)*6*t:t<.5?q:t<2/3?p+(q-p)*(2/3-t)*6:p;};return [f(h+1/3),f(h),f(h-1/3)];}
  const slots=(s,f)=>{
    if(s.type==='image'||s.type==='sym')return;
    if(s.fillOn!==false&&s.fill)f(s,'fill');
    if(s.grad&&s.fill2)f(s,'fill2');
    if(s.sw>0||s.type==='line')f(s,'stroke');
    if(s.gs&&s.gs.stops)s.gs.stops.forEach(x=>f(x,'c'));
    if(s.shOn)f(s,'shc');
    if(s.pat&&s.pat.t&&s.pat.c)f(s.pat,'c');
    (s.ap||[]).forEach(l=>{f(l,'c');if(l.g)f(l,'c2');});
  };
  let R=null;
  const adj=c=>{
    let x=H2(c);if(!x)return c;
    if(R.map[x])x=R.map[x];
    let a=rgb(x);
    if(R.inv)a=a.map(v=>1-v);
    if(R.h||R.s||R.l){let [h,s,l]=rgb2hsl(a);h+=R.h;s=Math.min(1,Math.max(0,s+R.s/100));l=Math.min(1,Math.max(0,l+R.l/100));a=hsl2rgb([h,s,l]);}
    return toHex(a);
  };
  const applyR=()=>{R.orig.forEach(o=>{const i=doc.shapes.findIndex(s=>s.id===o.id);if(i<0)return;const c=clone(o);slots(c,(obj,k)=>{obj[k]=adj(obj[k]);});doc.shapes[i]=c;});render();};
  function recolorSheet(keep){
    if(pen)finishPen();layersOpen=false;
    if(!keep){
      const sels=getSels(),tg=(sels.length?sels:doc.shapes.filter(s=>s.vis)).filter(s=>s.type!=='image'&&s.type!=='sym');
      if(!tg.length){toast('রঙ বদলানোর মতো কিছু নেই',1800);return;}
      R={scope:sels.length?'সিলেক্ট করা':'পুরো কাজ',orig:tg.map(clone),map:{},h:0,s:0,l:0,inv:false};
    }
    const cnt={};R.orig.forEach(o=>slots(o,(obj,k)=>{const x=H2(obj[k]);if(x)cnt[x]=(cnt[x]||0)+1;}));
    const cols=Object.keys(cnt).sort((a,b)=>cnt[b]-cnt[a]).slice(0,24);
    const sl=(k,l,mn,mx)=>`<div class="row" style="margin:6px 0"><label style="width:58px">${l}</label><input type="range" min="${mn}" max="${mx}" value="${R[k]}" data-rc="${k}" style="flex:1;accent-color:#7c6cff"><span class="v" style="width:40px">${R[k]}</span></div>`;
    sheet.innerHTML=`<h3>Recolor <button class="mini" id="m-close">✕</button></h3>
    <p class="muted" style="margin:0 0 8px">${R.scope} অংশের ${cols.length}টি রঙ। যেকোনো রঙে চেপে বদলান, অথবা নিচের স্লাইডারে সবগুলো একসাথে।</p>
    <div class="row" style="flex-wrap:wrap;gap:8px;margin-bottom:10px">${cols.map(c=>`<div style="text-align:center"><input type="color" data-rcc="${c}" value="${R.map[c]||c}" style="width:44px;height:44px;border:0;padding:0;background:none;border-radius:8px"></div>`).join('')}</div>
    ${sl('h','Hue',-180,180)}${sl('s','Saturation',-100,100)}${sl('l','Brightness',-60,60)}
    <div class="row" style="flex-wrap:wrap;gap:6px;margin:8px 0"><button class="btn sm" id="rc-gray">⚪ গ্রেস্কেল</button><button class="btn sm ${R.inv?'on':''}" id="rc-inv">⇄ উল্টান</button><button class="btn sm" id="rc-comp">🔄 কমপ্লিমেন্ট</button><button class="btn sm" id="rc-shuf">🎲 রঙ অদলবদল</button></div>
    <div class="row" style="gap:8px;margin-top:6px"><button class="btn pri" id="rc-ok">✓ ঠিক আছে</button><button class="btn" id="rc-reset">↺ রিসেট</button></div>`;
    modal.classList.add('show');
  }
  rb.onclick=()=>recolorSheet(false);
  sheet.addEventListener('input',e=>{
    const t=e.target;if(!R||!t.dataset)return;
    if(t.dataset.rc){R[t.dataset.rc]=+t.value;if(t.nextElementSibling)t.nextElementSibling.textContent=t.value;applyR();}
    else if(t.dataset.rcc){R.map[t.dataset.rcc]=t.value;applyR();}
  });
  sheet.addEventListener('change',e=>{const t=e.target;if(R&&t.dataset&&(t.dataset.rc||t.dataset.rcc)){commit();}});
  sheet.addEventListener('click',e=>{
    const t=e.target;if(!R)return;
    if(t.id==='rc-ok'){commit();closeModal();fullRender();R=null;return;}
    if(t.id==='rc-reset'){R.map={};R.h=R.s=R.l=0;R.inv=false;applyR();commit();recolorSheet(true);return;}
    if(t.id==='rc-gray'){R.s=-100;applyR();commit();recolorSheet(true);return;}
    if(t.id==='rc-inv'){R.inv=!R.inv;applyR();commit();recolorSheet(true);return;}
    if(t.id==='rc-comp'){R.h=(R.h+180>180)?R.h-180:R.h+180;applyR();commit();recolorSheet(true);return;}
    if(t.id==='rc-shuf'){
      const cnt={};R.orig.forEach(o=>slots(o,(obj,k)=>{const x=H2(obj[k]);if(x)cnt[x]=1;}));
      const cs=Object.keys(cnt);const sh=cs.slice();
      for(let i=sh.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[sh[i],sh[j]]=[sh[j],sh[i]];}
      R.map={};cs.forEach((c,i)=>{R.map[c]=sh[i];});applyR();commit();recolorSheet(true);return;
    }
  });
  modal.addEventListener('click',e=>{if(e.target===modal||e.target.id==='m-close')R=null;});
})();

;
/* ==== pro12.js ==== */
/* ===== Step 5: Start screen + templates, theme/accent polish, motion & haptics, settings ===== */
(function(){
  /* ---------- preferences ---------- */
  const PK='illustra-pref';
  const P=Object.assign({theme:'dark',ac:'#6c5ce7',hap:true,home:true},(()=>{try{return JSON.parse(localStorage.getItem(PK))||{};}catch(e){return {};}})());
  const saveP=()=>{try{localStorage.setItem(PK,JSON.stringify(P));}catch(e){}};

  /* ---------- theme CSS ---------- */
  const st=document.createElement('style');st.id='thm';
  st.textContent=`
  :root{--ac:#6c5ce7}
  #modal{z-index:75!important}
  .btn.pri,.btn.on,.ib.on,.tb.on{background:var(--ac)!important}
  .layer.sel{outline-color:var(--ac)!important}
  input[type=range],input[type=checkbox]{accent-color:var(--ac)!important}
  .logo{background:linear-gradient(90deg,var(--ac),#38e1d3)!important;-webkit-background-clip:text!important;background-clip:text!important;color:transparent!important}
  .tb.on{box-shadow:0 4px 14px -2px var(--ac)}
  header{background:linear-gradient(180deg,#20202f,#1b1b27)}
  .btn,.ib,.tb,.hm-card,.hm-chip{transition:transform .09s ease,background .15s ease,box-shadow .15s ease}
  .btn:active,.ib:active,.tb:active,.hm-card:active,.hm-chip:active{transform:scale(.95)}
  @keyframes sheetUp{from{transform:translateY(34px);opacity:0}to{transform:none;opacity:1}}
  @keyframes fadeIn{from{opacity:0}to{opacity:1}}
  @keyframes popIn{from{opacity:0;transform:translate(-50%,-8px)}to{opacity:1;transform:translate(-50%,0)}}
  #modal.show .sheet{animation:sheetUp .22s cubic-bezier(.2,.8,.2,1)}
  #modal.show{animation:fadeIn .15s ease}
  #toast{animation:popIn .18s ease}
  html[data-th=amoled] body,html[data-th=amoled] main{background:#000!important}
  html[data-th=amoled] header,html[data-th=amoled] nav,html[data-th=amoled] #bars,html[data-th=amoled] #props,html[data-th=amoled] .ph,html[data-th=amoled] .sheet,html[data-th=amoled] #flyout{background:#06060a!important;border-color:#1a1a26!important}
  html[data-th=amoled] .tb,html[data-th=amoled] .ib,html[data-th=amoled] .btn{background:#13131d}
  html[data-th=amoled] .layer,html[data-th=amoled] .mvb{background:#11111a}
  @media (prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important}}
  #home{position:fixed;inset:0;z-index:70;background:radial-gradient(120% 60% at 50% 0%,#2a2250 0%,#12121a 60%);overflow:auto;animation:fadeIn .2s ease;padding:14px 14px 40px}
  html[data-th=amoled] #home{background:radial-gradient(120% 60% at 50% 0%,#1c1638 0%,#000 60%)}
  #home .hm-in{max-width:560px;margin:0 auto}
  .hm-top{display:flex;align-items:center;justify-content:space-between;margin:6px 0 16px}
  .hm-logo{font-size:30px;font-weight:800;letter-spacing:.4px;background:linear-gradient(90deg,var(--ac),#38e1d3);-webkit-background-clip:text;background-clip:text;color:transparent}
  .hm-sub{color:#9a9ab8;font-size:12px;margin-top:-2px}
  .hm-h{font-size:12px;letter-spacing:.8px;text-transform:uppercase;color:#8e8eac;margin:18px 2px 8px}
  .hm-cont{display:flex;gap:12px;align-items:center;background:#1d1d2c;border:1px solid #2e2e44;border-radius:18px;padding:10px;cursor:pointer}
  .hm-cont img{width:84px;height:84px;object-fit:contain;border-radius:12px;background:repeating-conic-gradient(#2a2a3a 0 25%,#222233 0 50%) 0 0/14px 14px}
  .hm-chips{display:flex;flex-wrap:wrap;gap:8px}
  .hm-chip{border:1px solid #34344c;background:#1d1d2c;color:#e8e8f0;border-radius:12px;padding:9px 12px;font:inherit;font-size:13px;cursor:pointer;text-align:left;line-height:1.25}
  .hm-chip small{display:block;color:#8e8eac;font-size:11px}
  .hm-grid{display:grid;grid-template-columns:repeat(3,1fr);gap:10px}
  .hm-card{background:#1d1d2c;border:1px solid #2e2e44;border-radius:14px;padding:6px;cursor:pointer;text-align:center;font-size:11px;color:#c9c9de}
  .hm-card img{width:100%;aspect-ratio:1;object-fit:contain;border-radius:9px;background:#0d0d13;display:block;margin-bottom:5px}
  .hm-row{display:flex;gap:8px;align-items:center;margin-top:10px}
  .hm-row input[type=number]{width:90px;background:#262637;color:#fff;border:1px solid #34344c;border-radius:10px;padding:9px;font:inherit}
  .hm-tip{background:#1a1a28;border-radius:14px;padding:10px 12px;color:#b4b4cf;font-size:12.5px;margin-top:6px;line-height:1.5}
  `;
  document.head.appendChild(st);
  const applyTheme=()=>{document.documentElement.dataset.th=P.theme;document.documentElement.style.setProperty('--ac',P.ac);const m=document.querySelector('meta[name=theme-color]');if(m)m.content=P.theme==='amoled'?'#000000':'#1b1b27';};
  applyTheme();

  /* ---------- haptics ---------- */
  const buzz=ms=>{if(P.hap&&navigator.vibrate)try{navigator.vibrate(ms);}catch(e){}};
  document.addEventListener('pointerdown',e=>{const t=e.target.closest&&e.target.closest('.btn,.ib,.tb,.hm-card,.hm-chip');if(t)buzz(7);},true);
  window.__buzz=buzz;

  /* ---------- templates ---------- */
  const DEF={ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:true,next:1,gnext:1,fonts:[]};
  function make(w,h,fn,bg){
    const keep=doc;
    try{
      doc=Object.assign({},DEF,{w,h,bg:bg||'#ffffff',shapes:[]});
      if(fn)fn(w,h);
      return doc;
    }finally{doc=keep;}
  }
  const R=(x,y,w,h,o)=>{const s=base('rect',{x,y,w,h,r:o.r||0});Object.assign(s,{fillOn:true,sw:0,grad:!!o.g,fill:o.c,fill2:o.g||o.c,op:o.op==null?1:o.op});doc.shapes.push(s);return s;};
  const E=(cx,cy,rx,ry,o)=>{const s=base('ellipse',{cx,cy,rx,ry});Object.assign(s,{fillOn:true,sw:o.sw||0,stroke:o.stroke||'#ffffff',grad:!!o.g,fill:o.c,fill2:o.g||o.c,op:o.op==null?1:o.op});if(o.ring)s.fillOn=false;doc.shapes.push(s);return s;};
  const T=(x,y,text,size,col,o)=>{const s=base('text',Object.assign({x,y,text,size,font:'sans-serif'},o||{}));Object.assign(s,{fill:col,fillOn:true,grad:false,sw:0});doc.shapes.push(s);return s;};
  const TPL=[
    {n:'সোশ্যাল পোস্ট',w:1080,h:1080,f:(w,h)=>{R(0,0,w,h,{c:'#6c5ce7',g:'#00cec9'});E(820,260,330,330,{c:'#ffffff',op:.16});E(180,900,230,230,{c:'#ffffff',op:.12});T(90,520,'Your Title',150,'#ffffff');T(94,640,'এখানে সাবটাইটেল লিখুন',54,'#ffffff');R(94,720,220,12,{c:'#ffffff',r:6});}},
    {n:'স্টোরি',w:1080,h:1920,bg:'#14141f',f:(w,h)=>{R(0,0,w,h,{c:'#14141f'});E(540,620,420,420,{c:'#ff6b9d',g:'#ffb86b',op:.95});E(540,620,300,300,{c:'#14141f',op:.18});T(120,1250,'বড় ঘোষণা',150,'#ffffff');T(124,1370,'তারিখ • সময় • স্থান',58,'#c9c9de');R(124,1460,360,86,{c:'#ffffff',r:43});T(172,1520,'Learn more',46,'#14141f');}},
    {n:'লোগো ব্যাজ',w:1080,h:1080,f:(w,h)=>{R(0,0,w,h,{c:'#101018'});E(540,500,330,330,{c:'#6c5ce7',g:'#38e1d3'});E(540,500,285,285,{c:'#ffffff',ring:1,sw:10,op:.9});E(540,500,120,120,{c:'#ffffff'});T(260,930,'BRAND NAME',100,'#ffffff');}},
    {n:'ভিজিটিং কার্ড',w:1050,h:600,f:(w,h)=>{R(0,0,w,h,{c:'#ffffff'});R(0,0,34,h,{c:'#6c5ce7',g:'#00cec9'});T(100,200,'আপনার নাম',78,'#1b1b27');T(102,270,'পদবি / কোম্পানি',40,'#6c6c88');R(102,330,120,6,{c:'#6c5ce7',r:3});T(102,430,'+880 1XXX-XXXXXX',38,'#1b1b27');T(102,490,'you@example.com',38,'#1b1b27');}},
    {n:'কোট কার্ড',w:1080,h:1350,f:(w,h)=>{R(0,0,w,h,{c:'#ff9a56',g:'#ff4d8d'});T(90,360,'“',420,'#ffffff',{});T(110,640,'একটি দারুণ উক্তি',92,'#ffffff');T(110,760,'এখানে লিখুন',92,'#ffffff');R(110,880,160,10,{c:'#ffffff',r:5});T(110,980,'— লেখকের নাম',48,'#ffffff');}},
    {n:'অ্যাপ আইকন',w:512,h:512,f:(w,h)=>{R(0,0,w,h,{c:'#101018'});R(40,40,432,432,{c:'#6c5ce7',g:'#38e1d3',r:104});E(256,256,110,110,{c:'#ffffff'});E(256,256,56,56,{c:'#6c5ce7',g:'#38e1d3'});}}
  ];
  const SIZES=[['স্কোয়ার',1080,1080],['পোস্ট',1080,1350],['স্টোরি',1080,1920],['ওয়াইড',1920,1080],['A4',2480,3508],['আইকন',512,512]];

  /* ---------- helpers ---------- */
  const svgUrl=d=>{const keep=doc;try{doc=d;return 'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(buildSVG());}catch(e){return '';}finally{doc=keep;}};
  async function startDoc(d){
    try{if(doc.shapes.length&&window.__illustraStep2)await window.__illustraStep2.addVersion('অটো (নতুন কাজের আগে)',true);}catch(e){}
    doc=d;doc.ax=0;doc.ay=0;assets={};assetN=1;Object.keys(urlCache).forEach(k=>delete urlCache[k]);selIds=[];hist=[];hi=-1;
    commit();closeModal();fitView();fullRender();hide();
    toast('নতুন কাজ তৈরি। আগের কাজ History › সংস্করণে সেভ আছে',2800);
  }

  /* ---------- start screen ---------- */
  let el=null;
  function hide(){if(el){el.remove();el=null;}}
  function show(){
    hide();if(pen)finishPen();
    el=document.createElement('div');el.id='home';
    const has=doc.shapes&&doc.shapes.length;
    const cont=has?`<div class="hm-h">চালিয়ে যান</div><div class="hm-cont" id="hm-cont"><img src="${svgUrl(doc)}" alt=""><div style="flex:1;min-width:0"><div style="font-weight:700;font-size:15px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">${esc(doc.name||'শেষ কাজ')}</div><div class="muted">${doc.w}×${doc.h} · ${doc.shapes.length} অবজেক্ট</div><div style="margin-top:8px"><span class="btn pri sm">▶ খুলুন</span></div></div></div>`:'';
    el.innerHTML=`<div class="hm-in">
      <div class="hm-top"><div><div class="hm-logo">Illustra</div><div class="hm-sub">মোবাইলের ভেক্টর স্টুডিও</div></div><button class="ib" id="hm-set" aria-label="Settings">⚙</button></div>
      ${cont}
      <div class="hm-h">নতুন কাজ</div>
      <div class="hm-chips">${SIZES.map((s,i)=>`<button class="hm-chip" data-hs="${i}">${s[0]}<small>${s[1]}×${s[2]}</small></button>`).join('')}</div>
      <div class="hm-row"><input type="number" id="hm-w" value="1080" min="16" max="8000"><span>×</span><input type="number" id="hm-h" value="1080" min="16" max="8000"><button class="btn pri" id="hm-cust">তৈরি করুন</button></div>
      <div class="hm-h">টেমপ্লেট</div>
      <div class="hm-grid" id="hm-tpl"></div>
      <div class="hm-h">ফাইল</div>
      <label class="btn filebtn" style="display:inline-block">📂 .illustra ফাইল খুলুন<input type="file" id="hm-open" accept=".illustra,.json,application/json"></label>
      <div class="hm-tip">টিপস: দুই আঙুলে জুম/প্যান • 📐 দিয়ে গাইড • 🕘 দিয়ে পুরনো ধাপ বা সংস্করণে ফেরা। লোগোতে ট্যাপ করলে এই স্ক্রিনে ফেরা যায়।</div>
    </div>`;
    document.body.appendChild(el);
    const g=el.querySelector('#hm-tpl');
    TPL.forEach((t,i)=>{
      const d=make(t.w,t.h,t.f,t.bg);
      const c=document.createElement('div');c.className='hm-card';c.dataset.ti=i;c.innerHTML=`<img src="${svgUrl(d)}" alt=""><div>${t.n}</div>`;g.appendChild(c);
    });
  }
  document.addEventListener('click',e=>{
    if(!el||!el.isConnected)return;
    const t=e.target;
    const chip=t.closest('.hm-chip'),card=t.closest('.hm-card');
    if(t.closest('#hm-cont')){hide();return;}
    if(chip){const s=SIZES[+chip.dataset.hs];startDoc(make(s[1],s[2]));return;}
    if(card){const x=TPL[+card.dataset.ti];startDoc(make(x.w,x.h,x.f,x.bg));return;}
    if(t.id==='hm-cust'){const w=Math.min(8000,Math.max(16,+el.querySelector('#hm-w').value||1080)),h=Math.min(8000,Math.max(16,+el.querySelector('#hm-h').value||1080));startDoc(make(w,h));return;}
    if(t.closest('#hm-set')){settings();return;}
  });
  document.addEventListener('change',e=>{
    if(el&&e.target.id==='hm-open'&&e.target.files&&e.target.files[0]){const f=e.target.files[0];e.target.value='';hide();openProject(f);}
  });
  const logo=document.querySelector('.logo');
  if(logo)logo.addEventListener('click',show);

  /* ---------- settings sheet ---------- */
  const ACS=[['#6c5ce7','ভায়োলেট'],['#00b8a9','টিল'],['#e84393','পিঙ্ক'],['#f08a24','কমলা'],['#2f80ed','নীল']];
  function settings(){
    sheet.innerHTML=`<h3>সেটিংস <button class="mini" id="m-close">✕</button></h3>
    <div class="muted" style="margin:0 0 6px">থিম</div>
    <div class="row" style="gap:8px;margin-bottom:12px"><button class="btn ${P.theme==='dark'?'pri':''}" data-th="dark">গাঢ় (ডিফল্ট)</button><button class="btn ${P.theme==='amoled'?'pri':''}" data-th="amoled">AMOLED কালো</button></div>
    <div class="muted" style="margin:0 0 6px">অ্যাকসেন্ট রং</div>
    <div class="row" style="gap:10px;margin-bottom:12px">${ACS.map(a=>`<button data-ac="${a[0]}" aria-label="${a[1]}" style="width:38px;height:38px;border-radius:50%;border:${P.ac===a[0]?'3px solid #fff':'2px solid #ffffff33'};background:${a[0]}"></button>`).join('')}</div>
    <div class="row" style="margin:8px 0"><input type="checkbox" data-pf="hap" ${P.hap?'checked':''}><label style="font-size:13px;color:#e8e8f4">কম্পন (বাটনে হালকা হ্যাপটিক)</label></div>
    <div class="row" style="margin:8px 0"><input type="checkbox" data-pf="home" ${P.home?'checked':''}><label style="font-size:13px;color:#e8e8f4">অ্যাপ খুললে স্টার্ট স্ক্রিন দেখান</label></div>
    <p class="muted">কম্পন শুধু ফোনে (Android Chrome) কাজ করে।</p>`;
    modal.classList.add('show');
  }
  sheet.addEventListener('click',e=>{
    const t=(e.target.closest&&e.target.closest('button'))||e.target,d=t.dataset||{};
    if(d.th){P.theme=d.th;saveP();applyTheme();settings();return;}
    if(d.ac){P.ac=d.ac;saveP();applyTheme();settings();return;}
  });
  sheet.addEventListener('change',e=>{
    const t=e.target;if(!t.dataset||!t.dataset.pf)return;
    P[t.dataset.pf]=t.checked;saveP();if(t.dataset.pf==='hap'&&t.checked)buzz(30);
  });
  /* settings also from the header: long-press free — use the ⚙ on the start screen only */

  /* ---------- launch ---------- */
  if(P.home)setTimeout(()=>{if(!el)show();},650);
  window.__illustraHome={show,hide,make,TPL,startDoc};
})();

;
/* ==== pro13.js ==== */
/* ===== Step 6: Artboards overview (pages) + Export for Screens (ZIP) + Android/Web/iOS icon packs ===== */
(function(){
  /* ---------- tiny ZIP writer (store, no compression) ---------- */
  const crcT=(()=>{const t=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=c&1?0xEDB88320^(c>>>1):c>>>1;t[n]=c>>>0;}return t;})();
  const crc32=u=>{let c=~0;for(let i=0;i<u.length;i++)c=crcT[(c^u[i])&255]^(c>>>8);return (~c)>>>0;};
  function zip(files){
    const enc=new TextEncoder(),parts=[],cd=[];let off=0;
    const n=new Date(),dt=((n.getFullYear()-1980)<<9)|((n.getMonth()+1)<<5)|n.getDate(),tm=(n.getHours()<<11)|(n.getMinutes()<<5)|(n.getSeconds()>>1);
    files.forEach(f=>{
      const nb=enc.encode(f.name),crc=crc32(f.data),sz=f.data.length;
      const lh=new DataView(new ArrayBuffer(30));
      lh.setUint32(0,0x04034b50,true);lh.setUint16(4,20,true);lh.setUint16(6,0x0800,true);lh.setUint16(8,0,true);lh.setUint16(10,tm,true);lh.setUint16(12,dt,true);
      lh.setUint32(14,crc,true);lh.setUint32(18,sz,true);lh.setUint32(22,sz,true);lh.setUint16(26,nb.length,true);lh.setUint16(28,0,true);
      parts.push(new Uint8Array(lh.buffer),nb,f.data);
      const ch=new DataView(new ArrayBuffer(46));
      ch.setUint32(0,0x02014b50,true);ch.setUint16(4,20,true);ch.setUint16(6,20,true);ch.setUint16(8,0x0800,true);ch.setUint16(10,0,true);ch.setUint16(12,tm,true);ch.setUint16(14,dt,true);
      ch.setUint32(16,crc,true);ch.setUint32(20,sz,true);ch.setUint32(24,sz,true);ch.setUint16(28,nb.length,true);ch.setUint32(42,off,true);
      cd.push(new Uint8Array(ch.buffer),nb);off+=30+nb.length+sz;
    });
    const cdSize=cd.reduce((a,b)=>a+b.length,0),end=new DataView(new ArrayBuffer(22));
    end.setUint32(0,0x06054b50,true);end.setUint16(8,files.length,true);end.setUint16(10,files.length,true);end.setUint32(12,cdSize,true);end.setUint32(16,off,true);
    return new Blob([...parts,...cd,new Uint8Array(end.buffer)],{type:'application/zip'});
  }

  /* ---------- render any page ---------- */
  async function withPage(i,fn){
    pgInit();pgSave();
    try{
      if(i===doc.pg)return await fn();
      const keep={w:doc.w,h:doc.h,bg:doc.bg,bgOn:doc.bgOn,shapes:doc.shapes},p=doc.pages[i];
      Object.assign(doc,{w:p.w,h:p.h,bg:p.bg,bgOn:p.bgOn,shapes:p.shapes});
      try{return await fn();}finally{Object.assign(doc,keep);}
    }finally{pgLoad(doc.pg);}
  }
  const svgThumb=i=>withPage(i,()=>'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(buildSVG({solid:true})));
  const blobBytes=async b=>new Uint8Array(await b.arrayBuffer());
  const toBlob=(c,mime,q)=>new Promise(r=>c.toBlob(r,mime,q));
  const roundOf=c=>{const o=document.createElement('canvas');o.width=c.width;o.height=c.height;const x=o.getContext('2d');x.beginPath();x.arc(o.width/2,o.height/2,o.width/2,0,Math.PI*2);x.clip();x.drawImage(c,0,0);return o;};
  const safe=s=>String(s||'').replace(/[\\/:*?"<>|]+/g,'_').trim()||'artboard';

  /* ---------- presets ---------- */
  const ANDROID=[['mdpi',48],['hdpi',72],['xhdpi',96],['xxhdpi',144],['xxxhdpi',192]];
  const WEB=[['favicon-16',16],['favicon-32',32],['favicon-48',48],['apple-touch-icon-180',180],['icon-192',192],['icon-512',512]];
  const IOS=[['AppIcon-1024',1024],['AppIcon-180',180],['AppIcon-167',167],['AppIcon-152',152],['AppIcon-120',120],['AppIcon-76',76]];
  const SCALES=[.5,1,1.5,2,3,4];
  const ES={mode:'scale',pages:null,fmt:{png:true,jpg:false,webp:false,svg:false},sc:{1:true},transp:true,busy:false};

  function plan(){
    pgInit();
    const out=[];
    if(ES.mode==='scale'){
      const idx=(ES.pages||doc.pages.map((_,i)=>i)).filter(i=>doc.pages[i]);
      const scs=SCALES.filter(s=>ES.sc[s]);
      const seen={};
      idx.forEach(i=>{
        let nm=safe(doc.pages[i].name||('Page '+(i+1)));seen[nm]=(seen[nm]||0)+1;if(seen[nm]>1)nm+='-'+seen[nm];
        ['png','jpg','webp'].forEach(f=>{if(ES.fmt[f])scs.forEach(s=>out.push({page:i,fmt:f,scale:s,name:nm+(s===1?'':'@'+s+'x')+'.'+f}));});
        if(ES.fmt.svg)out.push({page:i,fmt:'svg',name:nm+'.svg'});
      });
    }else{
      const i=doc.pg||0,list=ES.mode==='android'?ANDROID:ES.mode==='web'?WEB:IOS;
      if(ES.mode==='android'){
        list.forEach(([d,w])=>{out.push({page:i,fmt:'png',w,name:`res/mipmap-${d}/ic_launcher.png`});out.push({page:i,fmt:'png',w,round:1,name:`res/mipmap-${d}/ic_launcher_round.png`});});
        out.push({page:i,fmt:'png',w:512,name:'playstore/ic_launcher-512.png'});
      }else list.forEach(([n,w])=>out.push({page:i,fmt:'png',w,solid:ES.mode==='ios',name:`${n}.png`}));
    }
    return out;
  }
  const dimOf=(pg,it)=>{const p=doc.pages[pg],w=p.w||doc.w,h=p.h||doc.h;
    if(it.w)return [it.w,Math.round(it.w*h/w)];
    const sc=Math.min(it.scale||1,8000/Math.max(w,h));return [Math.round(w*sc),Math.round(h*sc)];};

  async function run(){
    if(ES.busy)return;
    const items=plan();if(!items.length){toast('কিছু সিলেক্ট করুন',1800);return;}
    ES.busy=true;const prog=document.getElementById('es-prog'),btn=document.getElementById('es-go');if(btn)btn.disabled=true;
    const files=[];
    try{
      for(let k=0;k<items.length;k++){
        const it=items[k];if(prog)prog.textContent=`তৈরি হচ্ছে ${k+1}/${items.length}…`;
        await new Promise(r=>setTimeout(r,0));
        let data;
        if(it.fmt==='svg'){
          data=await withPage(it.page,async()=>new TextEncoder().encode(buildSVG({transparent:ES.transp})));
        }else{
          const jpg=it.fmt==='jpg',solid=jpg||it.solid||(it.fmt==='png'&&!ES.transp&&!it.w)||it.fmt==='webp'&&!ES.transp;
          let c=await withPage(it.page,async()=>{
            const sc=it.w?it.w/doc.w:Math.min(it.scale||1,8000/Math.max(doc.w,doc.h));
            return svgToCanvas(sc,!!solid,!solid&&(ES.transp||!!it.w));
          });
          if(it.w&&c.width!==it.w){const o=document.createElement('canvas');o.width=it.w;o.height=Math.max(1,Math.round(c.height*it.w/c.width));o.getContext('2d').drawImage(c,0,0,o.width,o.height);c=o;}
          if(it.round)c=roundOf(c);
          const b=await toBlob(c,jpg?'image/jpeg':it.fmt==='webp'?'image/webp':'image/png',jpg?.93:.95);
          if(!b)throw new Error('encode');
          data=await blobBytes(b);
        }
        files.push({name:it.name,data});
      }
      const pn=safe(projName());
      if(files.length===1){downloadBlob(new Blob([files[0].data]),files[0].name.split('/').pop());}
      else downloadBlob(zip(files.map(f=>({name:pn+'/'+f.name,data:f.data}))),pn+'-export.zip');
      toast(files.length+' ফাইল তৈরি হয়েছে',2600);
      if(prog)prog.textContent='হয়ে গেছে ✓ '+files.length+' ফাইল';
    }catch(e){toast('এক্সপোর্ট ব্যর্থ: '+(e&&e.message||''),3200);if(prog)prog.textContent='ব্যর্থ';}
    ES.busy=false;if(btn)btn.disabled=false;
  }

  /* ---------- Export for Screens sheet ---------- */
  function screensSheet(){
    if(pen)finishPen();layersOpen=false;pgInit();
    if(!ES.pages)ES.pages=doc.pages.map((_,i)=>i);
    const items=plan(),M=ES.mode;
    const chip=(on,attr,label)=>`<button class="btn sm ${on?'pri':''}" ${attr}>${label}</button>`;
    let h=`<h3>Export for Screens <button class="mini" id="m-close">✕</button></h3>
    <div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:10px">${[['scale','📐 স্কেল'],['android','🤖 Android আইকন'],['web','🌐 Web আইকন'],['ios','🍎 iOS আইকন']].map(([k,l])=>chip(M===k,`data-esm="${k}"`,l)).join('')}</div>`;
    if(M==='scale'){
      h+=`<div class="muted" style="margin:0 0 4px">আর্টবোর্ড (Pages)</div><div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:10px">${doc.pages.map((p,i)=>chip(ES.pages.includes(i),`data-espg="${i}"`,esc(p.name||('Page '+(i+1)))+` <small>${p.w||doc.w}×${p.h||doc.h}</small>`)).join('')}</div>
      <div class="muted" style="margin:0 0 4px">ফরম্যাট</div><div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:10px">${['png','jpg','webp','svg'].map(f=>chip(ES.fmt[f],`data-esf="${f}"`,f.toUpperCase())).join('')}</div>
      <div class="muted" style="margin:0 0 4px">স্কেল</div><div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:10px">${SCALES.map(s=>chip(ES.sc[s],`data-ess="${s}"`,s+'×')).join('')}</div>
      <div class="row" style="margin-bottom:8px"><input type="checkbox" id="es-tr" ${ES.transp?'checked':''}><label style="color:#e8e8f4;font-size:13px">PNG/SVG-তে স্বচ্ছ ব্যাকগ্রাউন্ড (JPG সবসময় সলিড)</label></div>`;
    }else{
      const p=doc.pages[doc.pg||0],sq=Math.abs((p.w||doc.w)-(p.h||doc.h))<2;
      h+=`<p class="muted" style="margin:0 0 8px">${M==='android'?'প্রতিটি ডেনসিটির ic_launcher ও ic_launcher_round (গোল) এবং Play Store ৫১২px, Android প্রজেক্টের res/ ফোল্ডারের নামে সাজানো।':M==='web'?'favicon ও PWA/Apple Touch আইকন।':'App Store ১০২৪ ও অন্যান্য সাইজ; iOS-এ স্বচ্ছতা চলে না, তাই সলিড ব্যাকগ্রাউন্ড হবে।'}</p>
      <p class="muted" style="margin:0 0 8px">উৎস: বর্তমান পেজ “${esc(p.name||'Page')}” (${p.w||doc.w}×${p.h||doc.h}) ${sq?'✓ স্কোয়ার':'<b style="color:#ffb86b">⚠ স্কোয়ার নয়, আইকন বেঁকে যেতে পারে</b>'}</p>`;
    }
    const files=items.map(it=>{const [w,hh]=dimOf(it.page,it);return `<div style="display:flex;justify-content:space-between;gap:8px;font-size:12px;color:#b9b9d0;padding:2px 0"><span style="overflow:hidden;text-overflow:ellipsis;white-space:nowrap">${esc(it.name)}</span><span style="flex:none">${w}×${hh}</span></div>`;}).join('');
    h+=`<div style="background:#1a1a28;border-radius:12px;padding:8px 10px;max-height:150px;overflow:auto;margin-bottom:10px">${files||'<span class="muted">কিছু সিলেক্ট নেই</span>'}</div>
    <div class="row" style="gap:8px"><button class="btn pri" id="es-go" style="flex:1">⬇ ${items.length>1?'ZIP বানান ('+items.length+' ফাইল)':'ডাউনলোড'}</button></div>
    <div class="muted" id="es-prog" style="margin-top:8px"></div>
    <p class="muted" style="margin-top:6px">ডাউনলোড Chrome-এ কাজ করে। Claude অ্যাপের ভেতরের ব্রাউজারে ফাইল সেভ নাও হতে পারে।</p>`;
    sheet.innerHTML=h;modal.classList.add('show');
  }

  /* ---------- Artboards overview ---------- */
  async function overview(){
    if(pen)finishPen();layersOpen=false;pgInit();
    const N=doc.pages.length;
    sheet.innerHTML=`<h3>Artboards (${N}) <button class="mini" id="m-close">✕</button></h3><div class="muted">লোড হচ্ছে…</div>`;modal.classList.add('show');
    const th=[];for(let i=0;i<N;i++)th.push(await svgThumb(i));
    if(!modal.classList.contains('show'))return;
    const card=(p,i)=>`<div class="ab-card" style="background:#1d1d2c;border:${i===doc.pg?'2px solid var(--ac,#6c5ce7)':'1px solid #2e2e44'};border-radius:14px;padding:6px;text-align:center">
      <img data-pgo="${i}" src="${th[i]}" alt="" style="width:100%;aspect-ratio:1;object-fit:contain;border-radius:9px;background:repeating-conic-gradient(#2a2a3a 0 25%,#222233 0 50%) 0 0/12px 12px;display:block;cursor:pointer">
      <input type="text" data-pgn="${i}" value="${esc(p.name||('Page '+(i+1)))}" maxlength="24" style="width:100%;margin:5px 0 2px;background:#262637;color:#fff;border:1px solid #34344c;border-radius:8px;padding:5px;font:inherit;font-size:12px;text-align:center">
      <div class="muted" style="font-size:11px">${p.w||doc.w}×${p.h||doc.h}</div>
      <div style="display:flex;gap:4px;justify-content:center;margin-top:5px"><button class="btn sm" data-pgm="${i}:-1" ${i?'':'disabled'}>◀</button><button class="btn sm" data-pgd="${i}">⧉</button><button class="btn sm red" data-pgx="${i}">🗑</button><button class="btn sm" data-pgm="${i}:1" ${i<N-1?'':'disabled'}>▶</button></div></div>`;
    sheet.innerHTML=`<h3>Artboards (${N}) <button class="mini" id="m-close">✕</button></h3>
    <p class="muted" style="margin:0 0 8px">ছবিতে ট্যাপ = খুলুন। ◀ ▶ ক্রম বদল, ⧉ কপি, 🗑 মুছুন। PDF/ZIP এক্সপোর্ট এই ক্রমেই হবে।</p>
    <div style="display:grid;grid-template-columns:repeat(2,1fr);gap:10px">${doc.pages.map(card).join('')}</div>
    <div class="row" style="gap:8px;margin-top:12px"><button class="btn" id="pg-new">＋ নতুন আর্টবোর্ড</button><button class="btn pri" id="pg-exp">📦 Export for Screens</button></div>`;
  }
  const mv=(i,d)=>{pgInit();const A=doc.pages,j=i+d;if(j<0||j>=A.length)return;const cur=A[doc.pg];[A[i],A[j]]=[A[j],A[i]];doc.pg=A.indexOf(cur);commit();overview();};
  const dup=i=>{pgInit();pgSave();const A=doc.pages,p=A[i],cur=A[doc.pg];const np=Object.assign({},p,{name:(p.name||'Page')+' copy',shapes:clone(p.shapes||[]).map(s=>{s.id=doc.next++;return s;})});A.splice(i+1,0,np);doc.pg=A.indexOf(cur);pgLoad(doc.pg);commit();overview();};
  const del=i=>{pgInit();if(doc.pages.length<2){toast('কমপক্ষে ১টি আর্টবোর্ড থাকতে হবে',2000);return;}
    if(i===doc.pg){pgDel();}else{const cur=doc.pages[doc.pg];doc.pages.splice(i,1);doc.pg=doc.pages.indexOf(cur);commit();}overview();};

  sheet.addEventListener('click',e=>{
    const t=(e.target.closest&&e.target.closest('button,img'))||e.target,d=t.dataset||{};
    if(d.esm){ES.mode=d.esm;screensSheet();return;}
    if(d.espg!=null){const i=+d.espg,a=ES.pages;ES.pages=a.includes(i)?a.filter(x=>x!==i):a.concat(i).sort((x,y)=>x-y);screensSheet();return;}
    if(d.esf){ES.fmt[d.esf]=!ES.fmt[d.esf];screensSheet();return;}
    if(d.ess){ES.sc[d.ess]=!ES.sc[d.ess];screensSheet();return;}
    if(t.id==='es-go'){run();return;}
    if(t.id==='pg-exp'){screensSheet();return;}
    if(t.id==='pg-new'){pgAdd(false);overview();return;}
    if(d.pgo!=null){pgGo(+d.pgo);closeModal();return;}
    if(d.pgm){const [i,dd]=d.pgm.split(':').map(Number);mv(i,dd);return;}
    if(d.pgd!=null){dup(+d.pgd);return;}
    if(d.pgx!=null){if(!t.dataset.armed){t.dataset.armed='1';t.textContent='নিশ্চিত?';setTimeout(()=>{if(t.isConnected){delete t.dataset.armed;t.textContent='🗑';}},2500);return;}del(+d.pgx);return;}
    if(t.id==='ov-open'){overview();return;}
    if(t.id==='es-open'){screensSheet();return;}
  });
  sheet.addEventListener('change',e=>{
    const t=e.target;
    if(t.id==='es-tr'){ES.transp=t.checked;return;}
    if(t.dataset&&t.dataset.pgn!=null){pgInit();doc.pages[+t.dataset.pgn].name=t.value.trim()||('Page '+(+t.dataset.pgn+1));commit();}
  });

  /* ---------- entry points ---------- */
  const oldPagesUI=window.pagesUI;
  window.pagesUI=function(){return oldPagesUI()+`<div class="row" style="margin:-4px 0 10px;gap:6px"><button class="btn sm" id="ov-open">▦ সব আর্টবোর্ড দেখুন</button></div>`;};
  new MutationObserver(()=>{
    if(sheet.querySelector('#x-dl')&&!sheet.querySelector('#es-open')){
      const a=sheet.querySelector('.acts');
      if(a)a.insertAdjacentHTML('beforebegin','<button class="btn xbig" id="es-open" style="width:100%;margin-bottom:8px">📦 Export for Screens (ZIP, Android আইকন…)</button>');
    }
  }).observe(sheet,{childList:true});
  window.__illustraStep6={zip,plan,screensSheet,overview,ES};
})();

;
/* ==== pro14.js ==== */
/* pro14.js — Touch Type 2: প্রতিটি অক্ষর আলাদাভাবে এডিট (Illustrator-style) */
(function(){
const NS='http://www.w3.org/2000/svg';
let ttSet=new Set(),ttMode='one',ttAnchor=null;
const cache=new Map();
function clearCache(){cache.clear();}
try{if(document.fonts){document.fonts.ready.then(clearCache);document.fonts.addEventListener&&document.fonts.addEventListener('loadingdone',clearCache);}}catch(e){}

const isGeo=c=>!!(c&&(c.dx||c.dy||c.rot||(c.sc&&c.sc!==1)||(c.sx&&c.sx!==1)||(c.sy&&c.sy!==1)));
const isOv=c=>isGeo(c)||!!(c&&c.op!=null&&c.op<1);
const hasStyle=c=>!!(c&&(c.fill||c.fw||c.fi||c.font));
const BNRE=/[\u0980-\u09FF\ud800-\udfff]/;
const hasKn=s=>!!(s&&s.cs&&Object.keys(s.cs).some(k=>s.cs[k]&&s.cs[k].kn));
const nm=x=>Math.round(x*1000)/1000;


const VIR=/[\u09CD\u094D\u0A4D\u0ACD\u0B4D\u0BCD\u0C4D\u0CCD\u0D4D]$/;
let SEG=null;try{SEG=new Intl.Segmenter(undefined,{granularity:'grapheme'});}catch(e){}
function clusters(ln){
  const raw=[];
  if(SEG){for(const g of SEG.segment(ln))raw.push([g.index,g.segment.length]);}
  else{const re=/\P{M}\p{M}*/gu;let m;while((m=re.exec(ln)))raw.push([m.index,m[0].length]);}
  const out=[];
  raw.forEach(r=>{const last=out[out.length-1];
    if(last&&VIR.test(ln.slice(last[0],last[0]+last[1]))&&ln[r[0]]!==' ')last[1]+=r[1];else out.push(r.slice());});
  return out;
}

/* ---- measure natural layout (no per-char changes) ---- */
function measure(s){
  const key=[s.text,s.size,s.font,s.ls,s.ta,s.fw,s.fi,s.lh,s.x,s.y,s.ind,s.bs,s.sc,JSON.stringify(Object.keys(s.cs||{}).filter(k=>s.cs[k]&&s.cs[k].kn).map(k=>[k,s.cs[k].kn]))].join('|');
  if(cache.has(key))return cache.get(key);
  const res={};
  try{
    const sv=document.createElementNS(NS,'svg');sv.setAttribute('style','position:absolute;left:-9999px;top:0;width:10px;height:10px;visibility:hidden');
    document.body.appendChild(sv);
    const lines=String(s.text).split('\n'),lh=s.size*(s.lh||1.2),ax=s.ta==='middle'?textW(s)/2:s.ta==='end'?textW(s):0;
    let idx=0;
    lines.forEach((ln,i)=>{
      const t=document.createElementNS(NS,'text');
      t.setAttribute('x',s.x+ax+(i===0?(s.ind||0):0));t.setAttribute('y',s.y+i*lh-(s.bs||0));
      t.setAttribute('font-size',s.size);t.setAttribute('font-family',ffam(s.font));
      if(s.ls)t.setAttribute('letter-spacing',s.ls);
      if(s.ta&&s.ta!=='start')t.setAttribute('text-anchor',s.ta);
      if(s.fw&&s.fw!=='normal')t.setAttribute('font-weight',s.fw);
      if(s.fi)t.setAttribute('font-style','italic');
      if(s.sc)t.setAttribute('font-variant','small-caps');
      t.textContent=ln||' ';sv.appendChild(t);
      clusters(ln).forEach(([j,L])=>{
        try{let a=1e9,b=1e9,c2=-1e9,d2=-1e9;
          for(let q=0;q<L;q++){const e=t.getExtentOfChar(j+q);a=Math.min(a,e.x);b=Math.min(b,e.y);c2=Math.max(c2,e.x+e.width);d2=Math.max(d2,e.y+e.height);}
          const p=t.getStartPositionOfChar(j);
          res[idx+j]={px:p.x,py:p.y,cx:(a+c2)/2,cy:(b+d2)/2,w:c2-a,h:d2-b,ch:ln.substr(j,L),len:L};}catch(err){}
      });
      if(s.cs&&!BNRE.test(ln)){let cum=0;clusters(ln).forEach(([j])=>{const c0=s.cs[idx+j];if(c0&&c0.kn)cum+=c0.kn*s.size/1000;const r0=res[idx+j];if(r0&&cum){r0.px+=cum;r0.cx+=cum;}});}
      idx+=ln.length+1;
    });
    sv.remove();
  }catch(e){}
  cache.set(key,res);if(cache.size>40)cache.delete(cache.keys().next().value);
  return res;
}

/* ---- render ---- */
const _te0=window.textEl;
window.textEl=function(s,a){
  if(s.tp||!s.cs||!Object.keys(s.cs).length)return _te0(s,a);
  const lines=String(s.text).split('\n'),lh=s.size*(s.lh||1.2);
  const ex=(s.ls?` letter-spacing="${num(s.ls)}"`:'')+(s.ta&&s.ta!=='start'?` text-anchor="${s.ta}"`:'')+(s.fw&&s.fw!=='normal'?` font-weight="${s.fw}"`:'')+(s.fi?' font-style="italic"':'')+((s.ul||s.st)?` text-decoration="${[s.ul&&'underline',s.st&&'line-through'].filter(Boolean).join(' ')}"`:'')+(s.sc?' font-variant="small-caps"':'');
  const ax=s.ta==='middle'?textW(s)/2:s.ta==='end'?textW(s):0;
  const anyOv=Object.keys(s.cs).some(k=>isOv(s.cs[k]));
  const M=(anyOv||hasKn(s))?measure(s):null;
  let idx=0,out='',ov='';
  lines.forEach((ln,i)=>{
    let inner='';
    clusters(ln).forEach(([j,L])=>{
      const c=s.cs[idx+j],ch=esc(ln.substr(j,L));
      if(isOv(c)){inner+=`<tspan fill="none" stroke="none">${ch}</tspan>`;
        const m=M&&M[idx+j];
        if(m&&ch.trim()){
          const sc=c.sc||1,sx=sc*(c.sx||1),sy=sc*(c.sy||1);
          const tf=`translate(${nm(c.dx||0)} ${nm(c.dy||0)}) translate(${nm(m.cx)} ${nm(m.cy)}) rotate(${nm(c.rot||0)}) scale(${nm(sx)} ${nm(sy)}) translate(${nm(-m.cx)} ${nm(-m.cy)})`;
          const a2=c.fill?a.replace(/fill="[^"]*"/,`fill="${esc(c.fill)}"`):a;
          const fw=c.fw||s.fw,fi=c.fi||s.fi;
          const t=`<text x="${nm(m.px)}" y="${nm(m.py)}" font-size="${num(s.size)}" font-family="${esc(ffam(c.font||s.font))}"${fw&&fw!=='normal'?` font-weight="${fw}"`:''}${fi?' font-style="italic"':''}${(s.ul||s.st)?` text-decoration="${[s.ul&&'underline',s.st&&'line-through'].filter(Boolean).join(' ')}"`:''} transform="${tf}" ${a2}>${ch}</text>`;
          ov+=(c.op!=null&&c.op<1)?`<g opacity="${c.op}">${t}</g>`:t;
        }
      }else if(hasStyle(c)){
        inner+=`<tspan${c.fill?` fill="${esc(c.fill)}"`:''}${c.fw?` font-weight="${c.fw}"`:''}${c.fi?' font-style="italic"':''}${c.font?` font-family="${esc(ffam(c.font))}"`:''}>${ch}</tspan>`;
      }else inner+=ch;
    });
    let xa=num(s.x+ax+(i===0?(s.ind||0):0)),ex2=ex;
    if(M&&!BNRE.test(ln)&&[...Array(ln.length).keys()].some(j=>s.cs[idx+j]&&s.cs[idx+j].kn)){
      const xs=[];let okx=true;for(let j=0;j<ln.length;j++){const m=M[idx+j];if(!m){okx=false;break;}xs.push(num(m.px));}
      if(okx){xa=xs.join(' ');ex2=ex.replace(/ text-anchor="[^"]*"/,'');}
    }
    out+=`<text x="${xa}" y="${num(s.y+i*lh-(s.bs||0))}" font-size="${num(s.size)}" font-family="${esc(ffam(s.font))}"${ex2} ${a}>${inner}</text>`;
    idx+=ln.length+1;
  });
  return out+ov;
};

/* ---- geometry helpers ---- */
function inv(m){const[a,b,c,d,e,f]=m,D=a*d-b*c||1e-9;return[d/D,-b/D,-c/D,a/D,(c*f-d*e)/D,(b*e-a*f)/D];}
function toLocal(s,p){if(!s.m)return p;const i=inv(s.m);return{x:i[0]*p.x+i[2]*p.y+i[4],y:i[1]*p.x+i[3]*p.y+i[5]};}
function mscale(s){return s.m?Math.hypot(s.m[0],s.m[1])||1:1;}
function infos(s){
  const M=measure(s),out=[];
  Object.keys(M).forEach(k=>{
    const m=M[k];if(!m||!m.ch.trim())return;
    const idx=+k,c=(s.cs&&s.cs[idx])||{};
    const sc=c.sc||1,sx=sc*(c.sx||1),sy=sc*(c.sy||1),th=(c.rot||0)*Math.PI/180;
    const C={x:m.cx+(c.dx||0),y:m.cy+(c.dy||0)},hw=m.w/2*sx,hh=m.h/2*sy;
    const u={x:Math.cos(th),y:Math.sin(th)},v={x:-Math.sin(th),y:Math.cos(th)};
    const q=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>({x:C.x+u.x*hw*a+v.x*hh*b,y:C.y+u.y*hw*a+v.y*hh*b}));
    out.push({idx,m,c,C,hw,hh,u,v,th,q});
  });
  return out;
}
function selSet(){if(ttIdx===null)ttSet.clear();return ttSet;}
window.__ttSelSet=()=>selSet();
function setSelection(set){ttSet=set;ttIdx=set.size?[...set][0]:null;}
function selGeom(s){
  const S=selSet();if(!S.size)return null;
  const inf=infos(s).filter(i=>S.has(i.idx));if(!inf.length)return null;
  if(inf.length===1){const i=inf[0];return{single:i,inf,C:i.C,hw:i.hw,hh:i.hh,u:i.u,v:i.v};}
  const xs=[],ys=[];inf.forEach(i=>i.q.forEach(p=>{xs.push(p.x);ys.push(p.y);}));
  const x0=Math.min(...xs),x1=Math.max(...xs),y0=Math.min(...ys),y1=Math.max(...ys);
  return{single:null,inf,C:{x:(x0+x1)/2,y:(y0+y1)/2},hw:(x1-x0)/2,hh:(y1-y0)/2,u:{x:1,y:0},v:{x:0,y:1}};
}
function corners(g){
  const{C,hw,hh,u,v}=g,P=(a,b)=>({x:C.x+u.x*hw*a+v.x*hh*b,y:C.y+u.y*hw*a+v.y*hh*b});
  return{c:[P(-1,-1),P(1,-1),P(1,1),P(-1,1)],e:[P(0,-1),P(1,0),P(0,1),P(-1,0)],P};
}

/* ---- overlay ---- */
window.ttOverlay=function(s){
  if(s.tp)return '';
  const z=view.z,ms=mscale(s),k=1/(z*ms);let h='';
  const S=selSet();
  infos(s).forEach(i=>{
    const sel=S.has(i.idx);
    h+=`<polygon points="${i.q.map(p=>nm(p.x)+','+nm(p.y)).join(' ')}" fill="${sel?'#7c6cff33':'none'}" stroke="#7c6cff" stroke-opacity="${sel?1:.45}" stroke-width="${(sel?2:1)*k}" pointer-events="none"/>`;
  });
  const g=selGeom(s);
  if(g){
    const q=corners(g),single=!!g.single;
    if(!single)h+=`<polygon points="${q.c.map(p=>p.x+','+p.y).join(' ')}" fill="none" stroke="#7c6cff" stroke-width="${1.5*k}" stroke-dasharray="${5*k} ${4*k}" pointer-events="none"/>`;
    const top=q.P(0,-1),kn={x:top.x-g.v.x*28*k,y:top.y-g.v.y*28*k};
    h+=`<line x1="${top.x}" y1="${top.y}" x2="${kn.x}" y2="${kn.y}" stroke="#7c6cff" stroke-width="${1.5*k}" pointer-events="none"/>`;
    const hr=Math.max(9*k,Math.min(20*k,0.3*Math.min(g.hw,g.hh)));
    const dot=(id,p,sh)=>{const r=(sh==='sq'?8:10)*k;return `<circle data-t2h="${id}" cx="${p.x}" cy="${p.y}" r="${hr}" fill="transparent"/>`+(sh==='sq'?`<rect x="${p.x-r}" y="${p.y-r}" width="${2*r}" height="${2*r}" fill="#fff" stroke="#7c6cff" stroke-width="${2*k}" pointer-events="none"/>`:`<circle cx="${p.x}" cy="${p.y}" r="${r}" fill="${sh==='rot'?'#7c6cff':'#fff'}" stroke="${sh==='rot'?'#fff':'#7c6cff'}" stroke-width="${2*k}" pointer-events="none"/>`);};
    q.c.forEach((p,i)=>{h+=dot('c'+i,p,'c');});
    if(single)q.e.forEach((p,i)=>{h+=dot('e'+i,p,'sq');});
    h+=dot('rot',kn,'rot');
  }
  return s.m?`<g transform="matrix(${s.m.join(' ')})">${h}</g>`:h;
};

/* ---- pointer ---- */
const _td0=window.touchDown;
function clamp(x,a,b){return Math.max(a,Math.min(b,x));}
function startAction(s,mode,pl,g){
  const S=selSet(),orig={};
  S.forEach(i=>{orig[i]={...((s.cs&&s.cs[i])||{})};});
  const nat={};infos(s).forEach(i=>{nat[i.idx]=i.m;});
  const a0=Math.atan2(pl.y-g.C.y,pl.x-g.C.x);
  action={type:'tt2',id:s.id,mode,s0:pl,g,orig,nat,a0,d0:Math.hypot(pl.x-g.C.x,pl.y-g.C.y)||1,moved:false,
    cm(a,p){
      const sh=byId(a.id);if(!sh)return;const q=toLocal(sh,p);sh.cs=sh.cs||{};
      const dx=q.x-a.s0.x,dy=q.y-a.s0.y;
      if(!a.moved&&Math.hypot(dx,dy)*view.z*mscale(sh)<4)return;
      a.moved=true;
      const G=a.g.C;
      const put=(i,patch)=>{sh.cs[i]=Object.assign({},a.orig[i],patch);};
      if(a.mode==='move'){Object.keys(a.orig).forEach(i=>put(i,{dx:(a.orig[i].dx||0)+dx,dy:(a.orig[i].dy||0)+dy}));}
      else if(a.mode==='rot'||(a.mode[0]==='c')){
        let ang=0,f=1;
        if(a.mode==='rot'){ang=Math.atan2(q.y-G.y,q.x-G.x)-a.a0;
          if(a.g.single){const cur=(((a.orig[Object.keys(a.orig)[0]].rot||0)+ang*180/Math.PI));const r15=Math.round(cur/15)*15;if(Math.abs(cur-r15)<3)ang=(r15-(a.orig[Object.keys(a.orig)[0]].rot||0))*Math.PI/180;}}
        else f=clamp(Math.hypot(q.x-G.x,q.y-G.y)/a.d0,.05,50);
        const cs=Math.cos(ang),sn=Math.sin(ang);
        Object.keys(a.orig).forEach(i=>{
          const o=a.orig[i],m=a.nat[i];if(!m)return;
          const cc={x:m.cx+(o.dx||0),y:m.cy+(o.dy||0)},rx=cc.x-G.x,ry=cc.y-G.y;
          const nx=G.x+f*(rx*cs-ry*sn),ny=G.y+f*(rx*sn+ry*cs);
          put(i,{dx:nx-m.cx,dy:ny-m.cy,rot:(o.rot||0)+ang*180/Math.PI,sc:clamp((o.sc||1)*f,.05,50)});
        });
      }else if(a.mode[0]==='e'){
        const e=+a.mode[1],u=a.g.u,v=a.g.v,ax=(e===1||e===3)?u:v;
        const d=(q.x-G.x)*ax.x+(q.y-G.y)*ax.y,d0=(a.s0.x-G.x)*ax.x+(a.s0.y-G.y)*ax.y;
        if(Math.abs(d0)<1e-3)return;
        const f=clamp(Math.abs(d/d0),.05,50);
        Object.keys(a.orig).forEach(i=>{const o=a.orig[i];put(i,(e===1||e===3)?{sx:clamp((o.sx||1)*f,.05,50)}:{sy:clamp((o.sy||1)*f,.05,50)});});
      }
      render();
    },
    cu(a){if(a.moved){commit();}render();renderProps();}
  };
}
window.touchDown=function(e,p,t){
  const s=getSel();
  if(s&&s.type==='text'&&!s.tp){
    const pl=toLocal(s,p),S=selSet();
    const th=t&&t.closest&&t.closest('[data-t2h]');
    if(th&&S.size){const g=selGeom(s);if(g){startAction(s,th.dataset.t2h,pl,g);return;}}
    const pad=3/(view.z*mscale(s));
    const hits=infos(s).filter(i=>{const dx=pl.x-i.C.x,dy=pl.y-i.C.y;return Math.abs(dx*i.u.x+dy*i.u.y)<=i.hw+pad&&Math.abs(dx*i.v.x+dy*i.v.y)<=i.hh+pad;});
    if(hits.length){
      hits.sort((a,b)=>Math.hypot(pl.x-a.C.x,pl.y-a.C.y)-Math.hypot(pl.x-b.C.x,pl.y-b.C.y));
      const hit=hits[0].idx;
      if(!S.has(hit)||ttMode!=='one'){
        const n=new Set(ttMode==='one'?[]:S);
        if(ttMode==='multi'){if(S.has(hit))n.delete(hit);else n.add(hit);}
        else if(ttMode==='range'&&S.size&&ttAnchor!=null){const lo=Math.min(ttAnchor,hit),hi=Math.max(ttAnchor,hit);n.clear();infos(s).forEach(i=>{if(i.idx>=lo&&i.idx<=hi)n.add(i.idx);});}
        else n.add(hit);
        if(!(ttMode==='range'&&S.size&&ttAnchor!=null))ttAnchor=hit;
        setSelection(n);
      }
      renderOverlay();renderProps();
      if(selSet().has(hit)&&ttMode==='one'){const g=selGeom(s);if(g)startAction(s,'move',pl,g);}
      return;
    }
    if(S.size){setSelection(new Set());renderOverlay();renderProps();}
  }
  return _td0(e,p,t);
};

/* ---- panel ---- */
const SL=[['rot','Rotate °',-180,180,1,0,1],['sc','Scale %',20,400,1,100,100],['sx','Width %',20,400,1,100,100],['sy','Height %',20,400,1,100,100],['dx','Shift X',-300,300,1,0,1],['dy','Baseline',-300,300,1,0,1],['op','Opacity %',0,100,1,100,100]];
window.bodyTouch=function(){
  const s=getSel();
  if(!s||s.type!=='text')return `<div class="muted full">আগে একটি টেক্সট সিলেক্ট করুন।</div>`;
  if(s.tp)return `<div class="muted full">পাথের উপর থাকা টেক্সটে অক্ষর-এডিট এখনো নেই।</div>`;
  const S=selSet(),chip=(k,l)=>`<button class="btn sm${ttMode===k?' on':''}" data-t2="mode" data-v="${k}"${ttMode===k?' style="background:#7c6cff;color:#fff"':''}>${l}</button>`;
  let h=`<div class="acts full">${chip('one','একটি')}${chip('multi','একাধিক')}${chip('range','রেঞ্জ')}<button class="btn sm" data-t2="all">সব</button><button class="btn sm" data-t2="outline">⬡ Outline</button></div>`;
  if(!S.size)return h+`<div class="muted full">অক্ষরে ট্যাপ করুন। বক্সের কোণা টেনে বড়-ছোট, উপরের গোল নব টেনে ঘোরান, ভেতরে টেনে সরান।</div>`+`<div class="acts full"><button class="btn sm" data-t2="resetall">সব রিসেট</button></div>`;
  const c=(s.cs&&s.cs[[...S][0]])||{};
  const val=(k,def)=>c[k]==null?def:c[k];
  SL.forEach(([k,l,mn,mx,st,def,mul])=>{const v=Math.round(val(k,def/mul)*mul);h+=`<div class="row"><label>${l}</label><input type="range" data-t2="${k}" data-mul="${mul}" min="${mn}" max="${mx}" step="${st}" value="${v}"><span class="v">${v}</span></div>`;});
  const fonts=GENERIC.concat((doc.fonts||[]).map(f=>f.name));
  h+=`<div class="row"><label>রঙ</label><input type="color" data-t2="fill" value="${/^#[0-9a-f]{6}$/i.test(c.fill||'')?c.fill:(/^#[0-9a-f]{6}$/i.test(s.fill||'')?s.fill:'#000000')}"><button class="btn sm" data-t2="nofill">মূল রঙ</button></div>`;
  h+=`<div class="row"><label>ফন্ট</label><select data-t2="font"><option value="">(মূল)</option>${fonts.map(f=>`<option${c.font===f?' selected':''}>${esc(f)}</option>`).join('')}</select></div>`;
  h+=`<div class="acts full"><button class="btn sm" data-t2="bold"${c.fw==='bold'?' style="background:#7c6cff;color:#fff"':''}><b>B</b></button><button class="btn sm" data-t2="ital"${c.fi?' style="background:#7c6cff;color:#fff"':''}><i>I</i></button><button class="btn sm" data-t2="reset">এই অক্ষর রিসেট</button><button class="btn sm" data-t2="resetall">সব রিসেট</button></div>`;
  return h;
};
function applySel(patch,del){
  const s=getSel();if(!s)return;const S=selSet();s.cs=s.cs||{};
  S.forEach(i=>{const o=Object.assign({},s.cs[i]||{},patch);(del||[]).forEach(k=>delete o[k]);
    if(!Object.keys(o).length)delete s.cs[i];else s.cs[i]=o;});
}
document.addEventListener('input',e=>{
  const t=e.target,k=t&&t.dataset&&t.dataset.t2;if(!k)return;
  if(t.type==='range'){const mul=+t.dataset.mul||1,v=parseFloat(t.value)/mul;applySel({[k]:v});const sp=t.parentNode.querySelector('.v');if(sp)sp.textContent=t.value;render();}
  else if(k==='fill'){applySel({fill:t.value});render();}
},true);
document.addEventListener('change',e=>{
  const t=e.target,k=t&&t.dataset&&t.dataset.t2;if(!k)return;
  if(t.type==='range'||k==='fill'){commit();}
  else if(k==='font'){if(t.value)applySel({font:t.value});else applySel({},['font']);commit();render();}
},true);
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-t2]');if(!t||t.type==='range'||t.type==='color'||t.tagName==='SELECT')return;
  const k=t.dataset.t2,s=getSel();if(!s||s.type!=='text')return;
  e.stopPropagation();
  if(k==='mode'){ttMode=t.dataset.v;renderProps();return;}
  if(k==='outline'){createOutlines();return;}
  if(k==='all'){const n=new Set();infos(s).forEach(i=>n.add(i.idx));setSelection(n);renderOverlay();renderProps();return;}
  if(k==='resetall'){delete s.cs;setSelection(new Set());commit();render();renderProps();return;}
  const S=selSet();if(!S.size)return;
  const c0=(s.cs&&s.cs[[...S][0]])||{};
  if(k==='reset'){S.forEach(i=>{if(s.cs)delete s.cs[i];});}
  else if(k==='nofill')applySel({},['fill']);
  else if(k==='bold'){c0.fw==='bold'?applySel({},['fw']):applySel({fw:'bold'});}
  else if(k==='ital'){c0.fi?applySel({},['fi']):applySel({fi:true});}
  commit();render();renderProps();
},true);



/* ---- Schneider Bézier fitting: মসৃণ আউটলাইন, কম নোড, স্পাইক নেই ---- */
const vA=(a,b)=>[a[0]+b[0],a[1]+b[1]],vS=(a,b)=>[a[0]-b[0],a[1]-b[1]],vM=(a,k)=>[a[0]*k,a[1]*k],vD=(a,b)=>a[0]*b[0]+a[1]*b[1],vL=a=>Math.hypot(a[0],a[1]);
const vN=a=>{const l=vL(a)||1;return[a[0]/l,a[1]/l];};
function bzAt(b,t){const u=1-t;return[u*u*u*b[0][0]+3*u*u*t*b[1][0]+3*u*t*t*b[2][0]+t*t*t*b[3][0],u*u*u*b[0][1]+3*u*u*t*b[1][1]+3*u*t*t*b[2][1]+t*t*t*b[3][1]];}
function bzD1(b,t){const u=1-t;return[3*u*u*(b[1][0]-b[0][0])+6*u*t*(b[2][0]-b[1][0])+3*t*t*(b[3][0]-b[2][0]),3*u*u*(b[1][1]-b[0][1])+6*u*t*(b[2][1]-b[1][1])+3*t*t*(b[3][1]-b[2][1])];}
function bzD2(b,t){const u=1-t;return[6*u*(b[2][0]-2*b[1][0]+b[0][0])+6*t*(b[3][0]-2*b[2][0]+b[1][0]),6*u*(b[2][1]-2*b[1][1]+b[0][1])+6*t*(b[3][1]-2*b[2][1]+b[1][1])];}
function chordU(d,a,b){const u=[0];for(let i=a+1;i<=b;i++)u.push(u[u.length-1]+vL(vS(d[i],d[i-1])));const L=u[u.length-1]||1;return u.map(x=>x/L);}
function genBz(d,a,b,u,t1,t2){
  const n=b-a+1,p0=d[a],p3=d[b];let C=[[0,0],[0,0]],X=[0,0];
  for(let i=0;i<n;i++){
    const t=u[i],m=1-t,b0=m*m*m,b1=3*t*m*m,b2=3*t*t*m,b3=t*t*t;
    const A1=vM(t1,b1),A2=vM(t2,b2);
    C[0][0]+=vD(A1,A1);C[0][1]+=vD(A1,A2);C[1][1]+=vD(A2,A2);
    const tmp=vS(d[a+i],vA(vA(vM(p0,b0+b1),vM(p3,b2+b3)),[0,0]));
    X[0]+=vD(A1,tmp);X[1]+=vD(A2,tmp);
  }
  C[1][0]=C[0][1];
  const det=C[0][0]*C[1][1]-C[1][0]*C[0][1];
  let a1=0,a2=0;
  if(Math.abs(det)>1e-12){a1=(X[0]*C[1][1]-X[1]*C[0][1])/det;a2=(C[0][0]*X[1]-C[1][0]*X[0])/det;}
  const seg=vL(vS(p3,p0)),eps=1e-6*seg;
  if(!(a1>eps&&a2>eps)||a1>seg*3||a2>seg*3){a1=a2=seg/3;}
  return[p0,vA(p0,vM(t1,a1)),vA(p3,vM(t2,a2)),p3];
}
function reparam(d,a,bz,u){
  return u.map((t,i)=>{const q=bzAt(bz,t),d1=bzD1(bz,t),d2=bzD2(bz,t),df=vS(q,d[a+i]);
    const num=vD(df,d1),den=vD(d1,d1)+vD(df,d2);return den?clampT(t-num/den):t;});
}
const clampT=t=>t<0?0:t>1?1:t;
function maxErr(d,a,b,bz,u){let m=0,sp=Math.floor((a+b)/2);for(let i=a+1;i<b;i++){const q=bzAt(bz,u[i-a]),e=vD(vS(q,d[i]),vS(q,d[i]));if(e>=m){m=e;sp=i;}}return[m,sp];}
function fitCubic(d,a,b,t1,t2,err,out,depth){
  if(b-a>1){
    const A=d[a],B=d[b],dx=B[0]-A[0],dy=B[1]-A[1],L=Math.hypot(dx,dy);
    if(L>1e-6){let m=0;for(let i=a+1;i<b;i++){const e=Math.abs((d[i][0]-A[0])*dy-(d[i][1]-A[1])*dx)/L;if(e>m)m=e;}
      if(m<err*.35){out.push([A,A,B,B]);return;}}
  }
  if(b-a===1){const k=vL(vS(d[b],d[a]))/3;out.push([d[a],vA(d[a],vM(t1,k)),vA(d[b],vM(t2,k)),d[b]]);return;}
  let u=chordU(d,a,b),bz=genBz(d,a,b,u,t1,t2),[me,sp]=maxErr(d,a,b,bz,u);
  if(me<err*err){out.push(bz);return;}
  if(me<err*err*16){for(let i=0;i<12;i++){u=reparam(d,a,bz,u);bz=genBz(d,a,b,u,t1,t2);[me,sp]=maxErr(d,a,b,bz,u);if(me<err*err){out.push(bz);return;}}}
  if(depth>40){out.push(bz);return;}
  sp=Math.max(a+1,Math.min(b-1,sp));
  let tc=vN(vS(d[sp-1],d[sp+1]));if(!isFinite(tc[0]))tc=vN(vS(d[sp],d[sp-1]));
  fitCubic(d,a,sp,t1,tc,err,out,depth+1);fitCubic(d,sp,b,vM(tc,-1),t2,err,out,depth+1);
}
/* loop: [[x,y],...] বন্ধ কন্টুর → নোড তালিকা (একই স্কেলে) */
function fitLoop(loop,k,em){
  const n=loop.length,W=Math.max(5,Math.round(k*.5)),err=Math.max(.3,k*.4*(em||1));
  const P=i=>loop[((i%n)+n)%n];
  // কোণা শনাক্ত
  const ang=new Array(n).fill(0);
  for(let i=0;i<n;i++){const a=vS(P(i),P(i-W)),b=vS(P(i+W),P(i));const la=vL(a),lb=vL(b);if(la<1e-6||lb<1e-6)continue;
    ang[i]=Math.acos(Math.max(-1,Math.min(1,vD(a,b)/(la*lb))));}
  const corners=[];
  for(let i=0;i<n;i++){
    if(ang[i]<(window.__fitCornerRad||.7))continue;let ok=true;
    for(let j=-W;j<=W;j++){const v=ang[((i+j)%n+n)%n];if(v>ang[i]||(v===ang[i]&&j<0)){ok=false;break;}}
    if(ok)corners.push(i);
  }
  const chain=[],flags=[];
  const run=(a,b,ca,cb)=>{ // a..b (b≥a, সূচক লুপ-র‍্যাপড) সংলগ্ন পয়েন্ট
    const pts=[];for(let i=a;i<=b;i++)pts.push(P(i));
    if(pts.length<2)return;
    const m=pts.length,o=Math.min(3,m-1);
    const t1=ca?vN(vS(pts[o],pts[0])):vN(vS(pts[Math.min(2,m-1)],P(a-2)));
    let T2=cb?vN(vS(pts[m-1-o],pts[m-1])):vN(vS(pts[m-1-Math.min(2,m-1)],P(b+2)));
    const before=chain.length;
    fitCubic(pts,0,m-1,t1,T2,err,chain,0);
    for(let i=before;i<chain.length;i++)flags.push(i===before&&ca);
  };
  if(corners.length>=1){
    for(let j=0;j<corners.length;j++){
      const a=corners[j];let b=corners[(j+1)%corners.length];if(b<=a)b+=n;
      if(corners.length===1)b=a+n;
      run(a,b,true,true);
    }
  }else{
    let f=0,fd=-1;for(let i=1;i<n;i++){const dd=vL(vS(loop[i],loop[0]));if(dd>fd){fd=dd;f=i;}}
    run(0,f,false,false);run(f,n,false,false);
  }
  const M=chain.length;if(!M)return null;
  return chain.map((bz,j)=>{const pv=chain[(j-1+M)%M];
    return{x:bz[0][0],y:bz[0][1],ox:bz[1][0],oy:bz[1][1],ix:pv[2][0],iy:pv[2][1],smooth:!flags[j]};});
}
window.fitLoop=fitLoop;

/* ---- Create Outlines: প্রতিটি অক্ষর আলাদা পাথ, সব একটি গ্রুপে ---- */
function outlineGroup(s){
  if(s.tp)return null;
  const M=measure(s),keys=Object.keys(M).map(Number).sort((a,b)=>a-b),made=[];
  const fam=ffam(s.font).replace(/&apos;/g,"'");
  keys.forEach(idx=>{
    const m=M[idx];if(!m||!m.ch.trim())return;
    const c=(s.cs&&s.cs[idx])||{};
    const pad=s.size*.5,x0=Math.min(m.px,m.cx-m.w/2)-pad,y0=m.py-s.size*1.3,bw=m.w+pad*2+(s.ls||0)*2,bh=s.size*2.1;
    const k=Math.max(2,Math.min(12,2200/Math.max(bw,bh))),cw=Math.ceil(bw*k),ch=Math.ceil(bh*k);
    const cv=document.createElement('canvas');cv.width=cw;cv.height=ch;
    const x=cv.getContext('2d',{willReadFrequently:true});
    const fw=c.fw||s.fw,fi=c.fi||s.fi;
    x.font=`${fi?'italic ':''}${fw&&fw!=='normal'?fw+' ':''}${s.size*k}px ${ffam(c.font||s.font).replace(/&apos;/g,"'")}`;
    try{x.letterSpacing=((s.ls||0)*k)+'px';}catch(e){}
    try{if(s.sc)x.fontVariantCaps='small-caps';}catch(e){}
    x.fillStyle='#000';x.textBaseline='alphabetic';
    x.fillText(m.ch,(m.px-x0)*k,(m.py-y0)*k);
    const d=x.getImageData(0,0,cw,ch).data,F=new Float32Array(cw*ch);
    for(let i=0;i<F.length;i++)F[i]=d[i*4+3]/255;
    const loops=fieldToLoops(F,cw,ch).filter(l=>loopArea(l)>=3*k);
    const area0=F.reduce((q,v)=>q+(v>.5?1:0),0)||1;
    const mk=(em)=>{
      const out=[];
      loops.forEach(loop=>{
        let nd=null;
        if(em>0)nd=fitLoop(loop,k,em);
        else{const pts=simplifyClosed(loop,.45);if(pts.length>=3)nd=pts.map(q=>({x:q[0],y:q[1],ix:q[0],iy:q[1],ox:q[0],oy:q[1],smooth:false}));}
        if(nd&&nd.length>=2)out.push({nodes:nd,closed:true});
      });
      return out;
    };
    const cv2=document.createElement('canvas');cv2.width=cw;cv2.height=ch;const x2=cv2.getContext('2d',{willReadFrequently:true});
    const per=loops.reduce((q,l)=>q+l.length,0);
    const bad=(subs)=>{
      x2.clearRect(0,0,cw,ch);x2.fillStyle='#000';
      x2.fill(new Path2D(subs.map(q=>subD(q.nodes,true)).join(' ')),'evenodd');
      const d2=x2.getImageData(0,0,cw,ch).data;let diff=0;
      for(let i=0;i<F.length;i++){const a2=d2[i*4+3]/255;if(Math.abs(a2-F[i])>.55)diff++;}
      return diff/Math.max(1,per);
    };
    let subs=null,best=null,bq=1e9,tries=[.3,.18,.1,.05,0];
    for(const em of tries){const c=mk(em);if(!c.length)continue;const q=bad(c);(window.__oe=window.__oe||[]).push([m.ch,em,+q.toFixed(4)]);if(q<bq-1e-9){bq=q;best=c;}if(q<.0015)break;}
    subs=best;
    if(!subs||!subs.length)return;
    subs.forEach(sp=>sp.nodes.forEach(q=>{q.x=x0+q.x/k;q.y=y0+q.y/k;q.ix=x0+q.ix/k;q.iy=y0+q.iy/k;q.ox=x0+q.ox/k;q.oy=y0+q.oy/k;}));
    if(!subs.length)return;
    const ns=base('path',{nodes:subs[0].nodes,closed:true,more:subs.slice(1)});
    if(!ns.more.length)delete ns.more;
    ['fill','fill2','fillOn','grad','gs','pat','stroke','sw','op','dash','cap','join','sh','blur','blend'].forEach(q=>{if(s[q]!==undefined)ns[q]=clone(s[q]);});
    if(c.fill){ns.fill=c.fill;ns.grad=false;ns.fillOn=true;}
    if(c.op!=null&&c.op<1)ns.op=(ns.op==null?1:ns.op)*c.op;
    if(isGeo(c)){
      const sc=c.sc||1,sx=sc*(c.sx||1),sy=sc*(c.sy||1),th=(c.rot||0)*Math.PI/180,co=Math.cos(th),si=Math.sin(th);
      const a=co*sx,b=si*sx,cc=-si*sy,dd=co*sy;
      const Mx=[a,b,cc,dd,(c.dx||0)+m.cx-(a*m.cx+cc*m.cy),(c.dy||0)+m.cy-(b*m.cx+dd*m.cy)];
      xfNodes(ns.nodes,Mx);(ns.more||[]).forEach(mm=>xfNodes(mm.nodes,Mx));
    }
    if(s.m)ns.m=clone(s.m);
    ns.name=m.ch;
    made.push(ns);
  });
  return made.length?made:null;
}
function createOutlines(){
  const texts=getSels().filter(t=>t.type==='text');
  if(!texts.length){toast('আগে টেক্সট সিলেক্ট করুন',2000);return;}
  const ids=[];let bad=0;
  texts.forEach(t=>{
    let paths=null;try{paths=window.__outlineHook?window.__outlineHook(t):null;}catch(e){paths=null;}
    window.__outlineMode=paths?'true':'raster';
    if(!paths)paths=outlineGroup(t);if(!paths){bad++;return;}
    const gid=doc.gnext++,i=doc.shapes.indexOf(t);
    paths.forEach(p=>{p.gid=gid;});
    doc.gnames=doc.gnames||{};doc.gnames[gid]='Text: '+String(t.text).replace(/\s+/g,' ').slice(0,14);
    doc.shapes.splice(i,1,...paths);paths.forEach(p=>ids.push(p.id));
  });
  if(!ids.length){toast('Outline বানানো যায়নি'+(bad?' (পাথের টেক্সটে নয়)':''),2500);return;}
  setSelection(new Set());selIds=ids;tool==='touch'&&setTool('select');
  commit();fullRender();renderProps();updateBars();
  toast(window.__outlineMode==='true'?'Outline হয়েছে (ফন্টের আসল আকার) — প্রতিটি অক্ষর আলাদা পাথ, গ্রুপে আছে':'Outline হয়েছে (ছবি থেকে ট্রেস) — প্রতিটি অক্ষর আলাদা পাথ, গ্রুপে আছে। Ungroup করলে আলাদা করা যাবে',3500);
}
window.createOutlines=createOutlines;
window.addEventListener('click',e=>{const t=e.target.closest&&e.target.closest('[data-tout]');if(!t)return;e.stopImmediatePropagation();e.preventDefault();createOutlines();},true);

/* ---- selbar button ---- */
const bar=document.getElementById('selbar'),ref=document.getElementById('sb-rc')||document.getElementById('sb-art')||document.getElementById('sb-xf');
if(bar&&ref){
  const b=document.createElement('button');b.className='btn sm';b.id='sb-tt';b.textContent='🔤 অক্ষর এডিট';b.style.display='none';
  ref.insertAdjacentElement('afterend',b);
  b.onclick=()=>{setSelection(new Set());setTool('touch');};
  const ob=document.createElement('button');ob.className='btn sm';ob.id='sb-ol';ob.textContent='⬡ Create Outline';ob.style.display='none';b.insertAdjacentElement('afterend',ob);ob.onclick=createOutlines;
  const f=window.updateBars;
  window.updateBars=function(){f.apply(this,arguments);const s=getSel();b.style.display=(s&&s.type==='text'&&!s.tp&&getSels().length===1)?'':'none';ob.style.display=getSels().some(x=>x.type==='text')?'':'none';};
  window.updateBars();
}
window.__illustraTT={infos,measure,selSet,setSelection,get mode(){return ttMode;}};
})();

;
/* ==== pro15.js ==== */
/* pro15.js — Live-Corners স্টাইল: যেকোনো কোণা আলাদা করে রাউন্ড / ইনভার্টেড / চ্যামফার */
(function(){
const clampN=(x,a,b)=>Math.max(a,Math.min(b,x));
const same=(ax,ay,bx,by)=>Math.abs(ax-bx)<1e-6&&Math.abs(ay-by)<1e-6;

/* ---- কার্ভ-সচেতন কোণা রাউন্ড (বাঁকা সেগমেন্টেও মাথা বের হয় না) ---- */
const lerp2=(a,b,t)=>[a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t];
function bzPts(P,Q){return[[P.x,P.y],[P.ox,P.oy],[Q.ix,Q.iy],[Q.x,Q.y]];}
function bzAtT(b,t){const u=1-t;return[u*u*u*b[0][0]+3*u*u*t*b[1][0]+3*u*t*t*b[2][0]+t*t*t*b[3][0],u*u*u*b[0][1]+3*u*u*t*b[1][1]+3*u*t*t*b[2][1]+t*t*t*b[3][1]];}
function bzTan(b,t){
  const u=1-t;let dx=3*u*u*(b[1][0]-b[0][0])+6*u*t*(b[2][0]-b[1][0])+3*t*t*(b[3][0]-b[2][0]),dy=3*u*u*(b[1][1]-b[0][1])+6*u*t*(b[2][1]-b[1][1])+3*t*t*(b[3][1]-b[2][1]);
  let l=Math.hypot(dx,dy);
  if(l<1e-9){dx=b[3][0]-b[0][0];dy=b[3][1]-b[0][1];l=Math.hypot(dx,dy)||1;}
  return[dx/l,dy/l];
}
function bzLen(b){let L=0,p=b[0];for(let i=1;i<=40;i++){const q=bzAtT(b,i/40);L+=Math.hypot(q[0]-p[0],q[1]-p[1]);p=q;}return L;}
const isStraight=b=>Math.hypot(b[1][0]-b[0][0],b[1][1]-b[0][1])<1e-6&&Math.hypot(b[2][0]-b[3][0],b[2][1]-b[3][1])<1e-6;
/* t থেকে শুরু করে দৈর্ঘ্য d পর্যন্ত গিয়ে প্যারামিটার বের করা (dir=+1: 0→, -1: 1→) */
function walkT(b,d,dir){
  let L=0,t=dir>0?0:1,p=b[dir>0?0:3];
  for(let i=1;i<=200;i++){
    const tt=dir>0?i/200:1-i/200,q=bzAtT(b,tt),seg=Math.hypot(q[0]-p[0],q[1]-p[1]);
    if(L+seg>=d){const f=(d-L)/(seg||1);return dir>0?t+(tt-t)*f:t+(tt-t)*f;}
    L+=seg;p=q;t=tt;
  }
  return dir>0?1:0;
}
function splitAt(b,t){
  const a=lerp2(b[0],b[1],t),c=lerp2(b[1],b[2],t),e=lerp2(b[2],b[3],t),f=lerp2(a,c,t),g=lerp2(c,e,t),h=lerp2(f,g,t);
  return{left:[b[0],a,f,h],right:[h,g,e,b[3]]};
}
/* cur: বর্তমান অ্যারে, n0: কোণার নোড, orig: মূল দৈর্ঘ্যের সীমা */
function roundOne(cur,n0,closed,r,type,lim){
  const L=cur.length,i=cur.indexOf(n0);if(i<0||n0.smooth)return false;
  const pi=i-1>=0?i-1:(closed?L-1:-1),ni=i+1<L?i+1:(closed?0:-1);
  if(pi<0||ni<0||pi===ni)return false;
  const P=cur[pi],Q=cur[ni];
  const bP=bzPts(P,n0),bQ=bzPts(n0,Q);
  const u0=bzTan(bP,1),v0=bzTan(bQ,0);          // u0: n এ ঢোকার দিক, v0: n থেকে বেরোনোর দিক
  const cosT=-(u0[0]*v0[0]+u0[1]*v0[1]);          // কোণ θ (দুই বাহুর মাঝে)
  const th=Math.acos(clampN(cosT,-1,1));
  if(th>Math.PI-.06||th<.06)return false;
  const lenP=bzLen(bP),lenQ=bzLen(bQ);
  let d=r/Math.tan(th/2);
  const dmax=Math.min(lim.p,lim.q,lenP,lenQ)*.5;
  if(d>dmax)d=dmax;if(d<.01)return false;
  // বাম অংশ (P→A), ডান অংশ (B→Q)
  const tA=walkT(bP,d,-1),tB=walkT(bQ,d,1);
  const spA=splitAt(bP,tA),spB=splitAt(bQ,tB);
  const A=spA.left[3],B=spB.right[0];
  const uA=bzTan(bP,tA),vB=bzTan(bQ,tB);          // A তে ঢোকার, B থেকে বেরোনোর দিক
  const sP=isStraight(bP),sQ=isStraight(bQ);
  // P এর আউট-হ্যান্ডেল ও A এর ইন-হ্যান্ডেল
  let pOut=spA.left[1],aIn=spA.left[2];
  if(sP){pOut=[P.ox,P.oy];aIn=A;}
  let bOut=spB.right[1],qIn=spB.right[2];
  if(sQ){bOut=B;qIn=[Q.ix,Q.iy];}
  const phi=Math.acos(clampN(uA[0]*vB[0]+uA[1]*vB[1],-1,1)),ch=Math.hypot(B[0]-A[0],B[1]-A[1]);
  let k=phi<1e-4?ch/3:4/3*Math.tan(phi/4)*ch/(2*Math.sin(phi/2));
  let c1=[A[0]+uA[0]*k,A[1]+uA[1]*k],c2=[B[0]-vB[0]*k,B[1]-vB[1]*k];
  if(type==='inv'){
    const dx=B[0]-A[0],dy=B[1]-A[1],dd=dx*dx+dy*dy||1;
    const rf=c=>{const t=((c[0]-A[0])*dx+(c[1]-A[1])*dy)/dd,fx=A[0]+t*dx,fy=A[1]+t*dy;return[2*fx-c[0],2*fy-c[1]];};
    c1=rf(c1);c2=rf(c2);
  }
  if(type==='cut'){c1=A;c2=B;}
  P.ox=pOut[0];P.oy=pOut[1];Q.ix=qIn[0];Q.iy=qIn[1];
  const mk=(pt,ix,iy,ox,oy)=>Object.assign({},n0,{x:pt[0],y:pt[1],ix,iy,ox,oy,smooth:false});
  const nA=mk(A,aIn[0],aIn[1],c1[0],c1[1]),nB=mk(B,c2[0],c2[1],bOut[0],bOut[1]);
  cur.splice(i,1,nA,nB);
  return nA;
}
/* idxSet = null → সব কোণা */
function roundNodes(N,closed,idxSet,r,type){
  const cur=N.slice(),L=N.length,lim={};
  const origs=N.map((n,i)=>{
    const pi=i-1>=0?i-1:(closed?L-1:-1),ni=i+1<L?i+1:(closed?0:-1);
    return{n,p:pi>=0?bzLen(bzPts(N[pi],n)):0,q:ni>=0?bzLen(bzPts(n,N[ni])):0};
  });
  const made=new Map();let changed=0;
  origs.forEach((o,i)=>{
    if(idxSet&&!idxSet.has(i))return;
    const nA=roundOne(cur,o.n,closed,r,type,{p:o.p,q:o.q});
    if(nA){made.set(o.n,nA);changed++;}
  });
  const map={};N.forEach((n,i)=>{map[i]=cur.indexOf(made.get(n)||n);});
  return{nodes:cur,map,changed};
}
window.roundNodes=roundNodes;

/* ---- sheet ---- */
let st=null;
function prepTargets(){
  let sels=getSels();
  if(sels.some(s=>s.type==='text')&&typeof createOutlines==='function'){createOutlines();sels=getSels();}
  const out=[];
  sels.forEach(s=>{if(['rect','poly','line'].includes(s.type))toPath(s);if(s.type==='path')out.push(s);});
  return out;
}
function applyRound(){
  if(!st)return;
  let total=0;
  st.items.forEach(it=>{
    const s=byId(it.id);if(!s)return;
    const main=roundNodes(clone(it.nodes),it.closed,st.node!=null?new Set([st.node]):null,st.r,st.type);
    s.nodes=main.nodes;total+=main.changed;
    if(st.node!=null){if(main.changed)nodeSel=main.map[st.node];}
    else if(it.more){s.more=it.more.map(m=>{const rr=roundNodes(clone(m.nodes),m.closed!==false,null,st.r,st.type);total+=rr.changed;return Object.assign({},m,{nodes:rr.nodes});});}
  });
  st.changed=total;
  const msg=document.getElementById('rd-msg');if(msg)msg.textContent=total?`${total}টি কোণা পরিবর্তিত`:'কোনো সোজা কোণা পাওয়া যায়নি (Smooth নোডে কাজ করে না — আগে Sharp করুন)';
  render();
}
function sheetHTML(){
  const chip=(k,l)=>`<button class="btn sm" data-rd="type" data-v="${k}"${st.type===k?' style="background:#7c6cff;color:#fff"':''}>${l}</button>`;
  return `<h3>◜ কোণা রাউন্ড${st.node!=null?' (এই কোণা)':' (সব কোণা)'}</h3>
  <div class="acts">${chip('round','◜ Round')}${chip('inv','◞ Inverted')}${chip('cut','◣ Chamfer')}</div>
  <div class="row" style="margin-top:10px"><label>Radius</label><input type="range" data-rd="r" min="0" max="${st.max}" step="1" value="${st.r}" style="flex:1"><span class="v" id="rd-v">${Math.round(st.r)}</span></div>
  <div class="muted" id="rd-msg" style="margin:6px 0"></div>
  <div class="acts"><button class="btn sm" data-rd="reset">↺ আগের অবস্থা</button><button class="btn pri" data-rd="ok">✓ ঠিক আছে</button></div>`;
}
function openRound(nodeMode){
  const items=prepTargets();
  if(!items.length){toast('আকার বা পাথ সিলেক্ট করুন (টেক্সট হলে নিজেই Outline হবে)',2600);return;}
  let node=null;
  if(nodeMode){const s=items[0];if(nodeSel===null||!s){toast('আগে একটি অ্যাঙ্কর ট্যাপ করুন',2000);return;}node=nodeSel;if(s.nodes[node]&&s.nodes[node].smooth){toast('এটি Smooth পয়েন্ট — আগে Sharp বাটন চাপুন',2600);return;}}
  const B=unionBox(items);
  st={items:items.map(s=>({id:s.id,nodes:clone(s.nodes),closed:s.closed!==false,more:s.more?clone(s.more):null})),node,type:'round',
      r:Math.round(clampN(Math.min(B.w,B.h)*.12,4,60)),max:Math.max(20,Math.round(Math.min(B.w,B.h)/2)),changed:0};
  if(node!=null){const hs=getSel();st.node=node;}
  sheet.innerHTML=sheetHTML();modal.classList.add('show');
  applyRound();
}
sheet.addEventListener('input',e=>{
  const t=e.target;if(!st||!t.dataset||t.dataset.rd!=='r')return;
  st.r=+t.value;const v=document.getElementById('rd-v');if(v)v.textContent=t.value;applyRound();
});
sheet.addEventListener('change',e=>{const t=e.target;if(st&&t.dataset&&t.dataset.rd==='r')commit();});
sheet.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-rd]');if(!t||!st||t.tagName==='INPUT')return;
  const k=t.dataset.rd;
  if(k==='type'){st.type=t.dataset.v;sheet.innerHTML=sheetHTML();applyRound();commit();}
  else if(k==='reset'){st.r=0;st.items.forEach(it=>{const s=byId(it.id);if(s){s.nodes=clone(it.nodes);if(it.more)s.more=clone(it.more);}});nodeSel=st.node;render();sheet.innerHTML=sheetHTML();commit();}
  else if(k==='ok'){commit();closeModal();fullRender();updateBars();st=null;}
});
modal.addEventListener('click',e=>{if(e.target===modal&&st){commit();st=null;}});

/* ---- বোতাম ---- */
const nb=document.getElementById('nodebar'),sh=document.getElementById('n-sharp');
if(nb&&sh){
  const b=document.createElement('button');b.className='btn';b.id='n-round';b.textContent='◜ Round';
  sh.insertAdjacentElement('afterend',b);b.onclick=()=>openRound(true);
}
const bar=document.getElementById('selbar'),ref=document.getElementById('sb-ol')||document.getElementById('sb-tt')||document.getElementById('sb-xf');
let rb=null;
if(bar&&ref){
  rb=document.createElement('button');rb.className='btn sm';rb.id='sb-rd';rb.textContent='◜ কোণা রাউন্ড';rb.style.display='none';
  ref.insertAdjacentElement('afterend',rb);rb.onclick=()=>openRound(false);
}
const f=window.updateBars;
window.updateBars=function(){
  f.apply(this,arguments);
  const n=document.getElementById('n-round');if(n)n.disabled=nodeSel===null;
  if(rb)rb.style.display=getSels().some(s=>['rect','poly','path','text'].includes(s.type))?'':'none';
};
window.updateBars();
window.__illustraRound={roundNodes};
})();

;
/* ==== pro16.js ==== */
/* pro16.js — Object > Intertwine > Make / Release / Edit (Illustrator-এর মতো) */
(function(){
const clampN=(x,a,b)=>Math.max(a,Math.min(b,x));
const ID=a=>byId(a);

/* ---- আইটেম (একক শেপ বা গ্রুপ) ---- */
function itemsOf(sels){
  const m=new Map();
  sels.forEach(s=>{const k=s.gid?'g'+s.gid:'s'+s.id;if(!m.has(k))m.set(k,[]);m.get(k).push(s);});
  m.forEach((arr,k)=>{ // গ্রুপের বাকি সদস্যও নিন
    const g=arr[0].gid;if(g)doc.shapes.forEach(s=>{if(s.gid===g&&!arr.includes(s))arr.push(s);});
  });
  return [...m.values()];
}
const zOf=arr=>Math.max(...arr.map(s=>doc.shapes.indexOf(s)));
function holder(){
  for(const s of getSels()){
    if(s.iw)return s;
    if(s.iwo){const h=byId(s.iwo);if(h&&h.iw)return h;}
  }
  return null;
}

/* ---- র‍্যাস্টার ---- */
function drawItem(ctx,k,x0,y0,members){
  members.forEach(s0=>{
    const s=clone(s0);if(['rect','ellipse','poly','line'].includes(s.type))toPath(s);
    if(s.type!=='path')return;
    ctx.save();ctx.setTransform(k,0,0,k,-x0*k,-y0*k);
    if(s.m)ctx.transform(s.m[0],s.m[1],s.m[2],s.m[3],s.m[4],s.m[5]);
    const P=new Path2D(pathD(s));
    if(s.fillOn!==false){ctx.fillStyle='#000';ctx.fill(P,(s.more&&s.more.length)?'evenodd':'nonzero');}
    if(s.sw>0&&s.stroke&&s.stroke!=='none'){ctx.strokeStyle='#000';ctx.lineWidth=s.sw;ctx.lineJoin=s.join||'round';ctx.lineCap=s.cap||'round';ctx.stroke(P);}
    ctx.restore();
  });
}
function regionsOf(A,B){
  const all=A.concat(B),U=unionBox(all);if(!U)return null;
  const pad=6,x0=U.x-pad,y0=U.y-pad,w0=U.w+pad*2,h0=U.h+pad*2;
  const k=clampN(1400/Math.max(w0,h0),.5,6),W=Math.ceil(w0*k),H=Math.ceil(h0*k);
  const mk=(mem)=>{const c=document.createElement('canvas');c.width=W;c.height=H;const x=c.getContext('2d',{willReadFrequently:true});drawItem(x,k,x0,y0,mem);return x.getImageData(0,0,W,H).data;};
  const a=mk(A),b=mk(B),N=W*H,and=new Uint8Array(N);
  for(let i=0;i<N;i++)and[i]=(a[i*4+3]>127&&b[i*4+3]>127)?1:0;
  // সংযুক্ত অংশ
  const lab=new Int32Array(N),comps=[];let cnt=0;
  const stack=[];
  for(let i=0;i<N;i++){
    if(!and[i]||lab[i])continue;
    cnt++;let area=0,sx=0,sy=0;stack.push(i);lab[i]=cnt;
    while(stack.length){
      const p=stack.pop();area++;const px=p%W,py=(p-px)/W;sx+=px;sy+=py;
      if(px>0&&and[p-1]&&!lab[p-1]){lab[p-1]=cnt;stack.push(p-1);}
      if(px<W-1&&and[p+1]&&!lab[p+1]){lab[p+1]=cnt;stack.push(p+1);}
      if(py>0&&and[p-W]&&!lab[p-W]){lab[p-W]=cnt;stack.push(p-W);}
      if(py<H-1&&and[p+W]&&!lab[p+W]){lab[p+W]=cnt;stack.push(p+W);}
    }
    comps.push({id:cnt,area,cx:sx/area,cy:sy/area});
  }
  const min=Math.max(25,N*.0002);
  const keep=comps.filter(c=>c.area>=min).sort((p,q)=>(p.cx-q.cx)||(p.cy-q.cy));
  const out=[];
  keep.forEach(c=>{
    // একটু ফুলিয়ে নিই (ফাঁক এড়াতে)
    let F=new Float32Array(N);for(let i=0;i<N;i++)F[i]=lab[i]===c.id?1:0;
    const r=Math.max(1,Math.round(k*.6)),G=new Float32Array(N);
    for(let y=0;y<H;y++)for(let x=0;x<W;x++){
      let v=0;for(let dy=-r;dy<=r&&!v;dy+=r)for(let dx=-r;dx<=r;dx+=r){const xx=x+dx,yy=y+dy;if(xx>=0&&yy>=0&&xx<W&&yy<H&&F[yy*W+xx]){v=1;break;}}
      G[y*W+x]=v;
    }
    const sm=typeof boxBlur==='function'?boxBlur(G,W,H,1):G;
    const subs=[];
    fieldToLoops(sm,W,H).forEach(loop=>{
      if(loopArea(loop)<12)return;
      const nd=fitLoop(loop,k,.7);if(!nd||nd.length<2)return;
      nd.forEach(q=>{q.x=x0+q.x/k;q.y=y0+q.y/k;q.ix=x0+q.ix/k;q.iy=y0+q.iy/k;q.ox=x0+q.ox/k;q.oy=y0+q.oy/k;});
      subs.push({nodes:nd,closed:true});
    });
    if(subs.length)out.push({nodes:subs[0].nodes,closed:true,more:subs.slice(1),cx:x0+c.cx/k,cy:y0+c.cy/k});
  });
  return out;
}

/* ---- ওভারলে তৈরি/বদল ---- */
function clipShape(reg){
  const c=base('path',{nodes:clone(reg.nodes),closed:true});
  if(reg.more&&reg.more.length)c.more=clone(reg.more);
  return c;
}
function rebuild(h){
  const rec=h.iw;
  doc.shapes=doc.shapes.filter(s=>s.iwo!==h.id);
  const A=rec.aIds.map(ID).filter(Boolean),B=rec.bIds.map(ID).filter(Boolean);
  let at=Math.max(...A.concat(B).map(s=>doc.shapes.indexOf(s)))+1;
  const news=[];
  rec.flips.forEach((f,i)=>{
    if(!f)return;
    A.forEach(a=>{
      const c=clone(a);delete c.iw;c.id=doc.next++;c.name=(a.name||'Shape')+' ⇅'+(i+1);c.cp=clipShape(rec.regions[i]);c.iwo=h.id;c.gid=a.gid;c.vis=true;c.lock=false;
      news.push(c);
    });
  });
  doc.shapes.splice(at,0,...news);
}
async function make(){
  let sels=getSels();
  if(sels.some(s=>s.type==='text')&&typeof createOutlines==='function'){
    const others=sels.filter(s=>s.type!=='text').map(s=>s.id);
    createOutlines();selIds=selIds.concat(others);sels=getSels();
  }
  if(sels.some(s=>s.iw||s.iwo)){toast('এটি আগেই Intertwine করা। Edit বা Release ব্যবহার করুন',2600);return;}
  const its=itemsOf(sels);
  if(its.length!==2){toast('ঠিক ২টি অবজেক্ট (বা গ্রুপ) সিলেক্ট করুন যেগুলো একে অপরকে ছেদ করে',3000);return;}
  if(its.some(a=>a.some(s=>['image','sym'].includes(s.type)))){toast('ছবি/সিম্বলে Intertwine হয় না',2400);return;}
  its.sort((p,q)=>zOf(p)-zOf(q));
  const [A,B]=its;
  const regs=regionsOf(A,B);
  if(!regs||!regs.length){toast('দুটি অবজেক্ট একে অপরকে ছেদ করছে না',2600);return;}
  const g=doc.gnext++,g0={};
  A.concat(B).forEach(s=>{g0[s.id]=s.gid||0;s.gid=g;});
  const h=A[0];
  h.iw={regions:regs,flips:regs.map((_,i)=>i%2===1),aIds:A.map(s=>s.id),bIds:B.map(s=>s.id),g:g,g0};
  rebuild(h);
  selIds=doc.shapes.filter(s=>s.gid===g||s.iwo===h.id).map(s=>s.id);
  commit();fullRender();renderProps();updateBars();
  toast(`Intertwine হয়েছে — ${regs.length}টি ক্রসিং। Edit দিয়ে কোনটি উপরে/নিচে ঠিক করুন`,3600);
}
function release(){
  const h=holder();if(!h){toast('Intertwine করা অবজেক্ট সিলেক্ট করুন',2200);return;}
  const rec=h.iw;
  doc.shapes=doc.shapes.filter(s=>s.iwo!==h.id);
  rec.aIds.concat(rec.bIds).forEach(i=>{const s=byId(i);if(s){if(rec.g0[i])s.gid=rec.g0[i];else delete s.gid;}});
  delete h.iw;
  selIds=rec.aIds.concat(rec.bIds).filter(i=>byId(i));
  commit();fullRender();renderProps();updateBars();toast('Intertwine রিলিজ হয়েছে',2000);
}

/* ---- Edit ---- */
let editId=null;
function editSheet(){
  const h=holder();if(!h){toast('Intertwine করা অবজেক্ট সিলেক্ট করুন',2200);return;}
  editId=h.id;drawSheet();modal.classList.add('show');renderOverlay();
}
function drawSheet(){
  const h=byId(editId);if(!h||!h.iw){return;}
  const rec=h.iw;
  sheet.innerHTML=`<h3>🧶 Intertwine Edit</h3><p class="muted" style="margin:0 0 8px">ক্যানভাসে হলুদ নম্বর = ক্রসিং। বোতাম চেপে ঠিক করুন কোন অবজেক্ট উপরে থাকবে।</p>
  <div class="acts" style="flex-wrap:wrap">${rec.flips.map((f,i)=>`<button class="btn sm" data-iw="t${i}"${f?' style="background:#7c6cff;color:#fff"':''}>${i+1}: ${f?'নিচেরটা উপরে':'উপরেরটা উপরে'}</button>`).join('')}</div>
  <div class="acts" style="margin-top:10px"><button class="btn sm" data-iw="alt">⇄ অদলবদল সব</button><button class="btn pri" data-iw="ok">✓ ঠিক আছে</button></div>`;
}
sheet.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-iw]');if(!t||editId==null)return;
  const h=byId(editId);if(!h||!h.iw){editId=null;return;}
  const k=t.dataset.iw,rec=h.iw;
  if(k[0]==='t'){const i=+k.slice(1);rec.flips[i]=!rec.flips[i];}
  else if(k==='alt'){rec.flips=rec.flips.map(f=>!f);}
  else if(k==='ok'){editId=null;closeModal();renderOverlay();return;}
  rebuild(h);commit();fullRender();drawSheet();
});
modal.addEventListener('click',e=>{if(e.target===modal&&editId!=null){editId=null;renderOverlay();}});
const oldOv=window.renderOverlay;
window.renderOverlay=function(){
  oldOv.apply(this,arguments);
  if(editId==null)return;
  const h=byId(editId);if(!h||!h.iw)return;
  const z=view.z;let s='';
  h.iw.regions.forEach((r,i)=>{
    s+=`<path d="${subD(r.nodes,true)}${(r.more||[]).map(m=>' '+subD(m.nodes,true)).join('')}" fill="#ffd60055" stroke="#ffd600" stroke-width="${2/z}" pointer-events="none"/>`;
    s+=`<circle cx="${r.cx}" cy="${r.cy}" r="${13/z}" fill="#ffd600" stroke="#000" stroke-width="${1.5/z}" pointer-events="none"/><text x="${r.cx}" y="${r.cy+5/z}" text-anchor="middle" font-size="${15/z}" font-weight="bold" fill="#000" pointer-events="none">${i+1}</text>`;
  });
  over.insertAdjacentHTML('beforeend',s);
};

/* ---- মেনু (Object > Intertwine > Make / Release / Edit) ---- */
const bar=document.getElementById('selbar'),ref=document.getElementById('sb-rd')||document.getElementById('sb-xf');
let btn=null,pop=null;
if(bar&&ref){
  btn=document.createElement('button');btn.className='btn sm';btn.id='sb-iw';btn.textContent='🧶 Intertwine ▸';btn.style.display='none';
  ref.insertAdjacentElement('afterend',btn);
  pop=document.createElement('div');pop.id='iw-pop';
  pop.style.cssText='position:fixed;z-index:80;display:none;background:#1c1c2a;border:1px solid #3a3a55;border-radius:14px;padding:6px;box-shadow:0 8px 26px #000a;min-width:150px';
  pop.innerHTML=`<div style="font-size:12px;opacity:.6;padding:4px 10px">Intertwine</div>
  <button class="btn" data-ipop="make" style="display:block;width:100%;text-align:left;margin:2px 0">Make</button>
  <button class="btn" data-ipop="release" style="display:block;width:100%;text-align:left;margin:2px 0">Release</button>
  <button class="btn" data-ipop="edit" style="display:block;width:100%;text-align:left;margin:2px 0">Edit</button>`;
  document.body.appendChild(pop);
  btn.onclick=e=>{
    e.stopPropagation();
    if(pop.style.display==='block'){pop.style.display='none';return;}
    const r=btn.getBoundingClientRect(),h=!!holder();
    pop.querySelector('[data-ipop=make]').disabled=h;
    pop.querySelector('[data-ipop=release]').disabled=!h;
    pop.querySelector('[data-ipop=edit]').disabled=!h;
    pop.style.display='block';
    const ph=pop.offsetHeight,left=clampN(r.left,6,window.innerWidth-pop.offsetWidth-6);
    pop.style.left=left+'px';pop.style.top=Math.max(6,r.top-ph-6)+'px';
  };
  pop.addEventListener('click',e=>{
    const t=e.target.closest('[data-ipop]');if(!t||t.disabled)return;
    pop.style.display='none';const k=t.dataset.ipop;
    if(k==='make')make();else if(k==='release')release();else editSheet();
  });
  document.addEventListener('click',e=>{if(pop.style.display==='block'&&!pop.contains(e.target)&&e.target!==btn)pop.style.display='none';},true);
}
const f=window.updateBars;
window.updateBars=function(){
  f.apply(this,arguments);
  if(btn){const n=getSels().length;btn.style.display=(n>=2||holder())?'':'none';}
};
window.updateBars();
window.__illustraIW={make,release,editSheet,regionsOf};
})();

;
/* ==== pro17.js ==== */
/* pro17.js — Object > Expand (আকার, টেক্সট, স্ট্রোক, Appearance, Intertwine → সাধারণ পাথ) */
(function(){
const OPT={obj:true,stroke:true,app:true,link:true};
const SHAPES=['rect','ellipse','poly','line'];

function members(){
  const m=new Set(getSels());
  getSels().forEach(s=>{if(s.gid)doc.shapes.forEach(x=>{if(x.gid===s.gid)m.add(x);});});
  return doc.shapes.filter(s=>m.has(s));
}
function fAt(vw,t){
  if(!vw||!vw.length)return 1;
  if(t<=vw[0].t)return vw[0].f;
  for(let i=1;i<vw.length;i++)if(t<=vw[i].t){const a=vw[i-1],b=vw[i],u=(t-a.t)/Math.max(1e-6,b.t-a.t);return a.f+(b.f-a.f)*(1-Math.cos(Math.PI*u))/2;}
  return vw[vw.length-1].f;
}
function pathLike(s){const c=clone(s);if(c.type==='line'){c.type='path';c.nodes=[{x:c.x1,y:c.y1,ix:c.x1,iy:c.y1,ox:c.x1,oy:c.y1},{x:c.x2,y:c.y2,ix:c.x2,iy:c.y2,ox:c.x2,oy:c.y2}];c.closed=false;}else toPath(c);return c;}

function expand(){
  let list=members();
  if(!list.length){toast('আগে কিছু সিলেক্ট করুন',2000);return;}
  let n=0;
  /* 1. টেক্সট → আউটলাইন (গ্রুপ) */
  if(OPT.obj&&list.some(s=>s.type==='text')&&typeof createOutlines==='function'){
    const keep=list.filter(s=>s.type!=='text').map(s=>s.id);
    selIds=list.filter(s=>s.type==='text').map(s=>s.id);
    createOutlines();n++;
    selIds=selIds.concat(keep);list=members();
  }
  /* 2. Intertwine / লাইভ লিংক → সাধারণ */
  if(OPT.link){
    list.forEach(s=>{if(s.iw){delete s.iw;n++;}if(s.iwo){delete s.iwo;}});
  }
  /* 3. Appearance + Variable width */
  if(OPT.app){
    list.slice().forEach(s=>{
      if(['image','sym','text'].includes(s.type))return;
      const extras=[];
      if(s.ap&&s.ap.length){
        s.ap.forEach(L=>{
          if(L.vis===false||(L.k==='fill'&&s.type==='line'))return;
          const c=pathLike(s);c.id=doc.next++;c.name=(s.name||'Shape')+(L.k==='fill'?' fill':' stroke');
          delete c.ap;delete c.vw;delete c.pb;delete c.cp;delete c.om;delete c.gid;c.gid=s.gid;
          if(L.k==='fill'){c.fillOn=true;c.fill=L.c;c.sw=0;if(L.g){c.grad=true;c.fill2=L.c2||'#ffffff';}else c.grad=false;c.op=(s.op==null?1:s.op)*(L.a==null?1:L.a);}
          else{c.fillOn=false;c.stroke=L.c;c.sw=Math.max(.1,+L.w||1);c.dash=L.dash||'solid';c.op=(s.op==null?1:s.op)*(L.a==null?1:L.a);}
          extras.push({c,below:!!L.below});
        });
        delete s.ap;n++;
      }
      if(s.vw&&s.vw.length&&s.sw>0&&(s.type==='line'||(s.type==='path'&&!s.closed))){
        const c=pathLike(s),pts=flatNodes(c.nodes,false);
        if(pts.length>=2){
          const rad=pts.map((_,i)=>Math.max(.15,s.sw*fAt(s.vw,i/(pts.length-1))/2));
          const poly=outlinePoly(pts,rad);
          const ns=base('path',{nodes:ptsToNodes(poly),closed:true});
          ns.fill=s.stroke;ns.fillOn=true;ns.grad=false;ns.sw=0;ns.op=s.op;ns.name=(s.name||'Path')+' width';ns.gid=s.gid;
          const i=doc.shapes.indexOf(s);doc.shapes.splice(i+1,0,ns);
          s.sw=0;delete s.vw;n++;
        }
      }
      const i=doc.shapes.indexOf(s);
      const below=extras.filter(e=>e.below).map(e=>e.c),above=extras.filter(e=>!e.below).map(e=>e.c);
      if(below.length)doc.shapes.splice(i,0,...below);
      if(above.length)doc.shapes.splice(doc.shapes.indexOf(s)+1,0,...above);
    });
    list=members();
  }
  /* 4. আকার → পাথ */
  if(OPT.obj){
    list.forEach(s=>{if(SHAPES.includes(s.type)){const nl=s.type==='line';toPath(s);if(!nl)n++;else n++;}});
  }
  /* 5. স্ট্রোক → ফিল করা শেপ */
  if(OPT.stroke){
    const ids=members().filter(s=>s.sw>0&&['line','rect','ellipse','poly','path'].includes(s.type)).map(s=>s.id);
    if(ids.length){
      const keep=members().map(s=>s.id);
      selIds=ids;
      const before=doc.shapes.length;
      outlineStroke();
      n+=ids.length;
    }
  }
  /* ফল: নতুন সদস্যদের একই গ্রুপে */
  const res=doc.shapes.filter(s=>list.includes(s)||(s.gid&&list.some(x=>x.gid===s.gid))).map(s=>s.id);
  selIds=res.length?res:selIds;
  commit();fullRender();renderProps();updateBars();
  toast(n?'Expand হয়েছে — এখন সবকিছু সাধারণ পাথ':'Expand করার মতো কিছু পাওয়া যায়নি',2800);
}

/* ---- শিট ---- */
function sheetHTML(){
  const ck=(k,t,d)=>`<label style="display:flex;gap:10px;align-items:flex-start;padding:8px 2px"><input type="checkbox" data-xp="${k}" ${OPT[k]?'checked':''} style="margin-top:3px"><span><b>${t}</b><br><span class="muted">${d}</span></span></label>`;
  return `<h3>⤢ Expand</h3>
  ${ck('obj','Object','আকার (রেক্ট/ইলিপ্স/পলি/লাইন) → পাথ। টেক্সট → অক্ষরের আলাদা আউটলাইন (গ্রুপ)')}
  ${ck('stroke','Stroke','স্ট্রোক → ফিল করা শেপ (Outline stroke)')}
  ${ck('app','Appearance','Appearance-এর এক্সট্রা ফিল/স্ট্রোক ও Variable width → আলাদা শেপ')}
  ${ck('link','Intertwine / লাইভ লিংক','Intertwine-এর সংযোগ ভেঙে সাধারণ অবজেক্টে রূপান্তর')}
  <div class="acts" style="margin-top:8px"><button class="btn sm" data-xp="cancel">বাতিল</button><button class="btn pri" data-xp="go">⤢ Expand করুন</button></div>`;
}
sheet.addEventListener('change',e=>{const t=e.target;if(t.dataset&&t.dataset.xp&&t.type==='checkbox')OPT[t.dataset.xp]=t.checked;});
sheet.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-xp]');if(!t||t.type==='checkbox')return;
  if(t.dataset.xp==='cancel')closeModal();
  else if(t.dataset.xp==='go'){closeModal();expand();}
});
function openSheet(){
  if(!getSels().length){toast('আগে কিছু সিলেক্ট করুন',2000);return;}
  sheet.innerHTML=sheetHTML();modal.classList.add('show');
}

/* ---- বোতাম ---- */
const bar=document.getElementById('selbar'),ref=document.getElementById('sb-iw')||document.getElementById('sb-rd')||document.getElementById('sb-xf');
let btn=null;
if(bar&&ref){btn=document.createElement('button');btn.className='btn sm';btn.id='sb-expand';btn.textContent='⤢ Expand';btn.style.display='none';ref.insertAdjacentElement('afterend',btn);btn.onclick=openSheet;}
const f=window.updateBars;
window.updateBars=function(){f.apply(this,arguments);if(btn)btn.style.display=getSels().length?'':'none';};
window.updateBars();
window.__illustraExpand={expand,OPT};
})();

;
/* ==== pro18.js ==== */
/* pro18.js — নোড এডিটিং সহজ: ছোট/স্মার্ট ডট, পাতলা পাথ, Simplify (কম নোড, মসৃণ) */
(function(){
const clampN=(x,a,b)=>Math.max(a,Math.min(b,x));

/* ---- ১. ছোট ও ঘনত্ব-অনুযায়ী নোড ওভারলে ---- */
window.nodeOverlay=function(s){
  const z=view.z,N=s.nodes,n=N.length;
  let h=`<path d="${pathD(s)}" fill="none" stroke="#7c6cff" stroke-width="${1/z}" pointer-events="none"/>`;
  const ds=[];
  for(let i=0;i<n;i++){const q=N[(i+1)%n];if(i===n-1&&!s.closed)break;ds.push(Math.hypot(N[i].x-q.x,N[i].y-q.y)*z);}
  ds.sort((a,b)=>a-b);
  const p15=ds.length?ds[Math.floor(ds.length*.15)]:20;
  const r=clampN(p15*.28,2.2,4.6)/z,hit=clampN(p15*.45,6,11)/z;
  const show=new Set();
  if(nodeSel!==null){[nodeSel-1,nodeSel,nodeSel+1].forEach(i=>{if(i>=0&&i<n)show.add(i);if(s.closed){show.add(((i%n)+n)%n);}});}
  show.forEach(i=>{
    const p=N[i];
    [['i',p.ix,p.iy],['o',p.ox,p.oy]].forEach(q=>{
      if(Math.abs(q[1]-p.x)+Math.abs(q[2]-p.y)>.5){
        h+=`<line x1="${p.x}" y1="${p.y}" x2="${q[1]}" y2="${q[2]}" stroke="#7c6cff" stroke-width="${1/z}" pointer-events="none"/>`
          +`<circle cx="${q[1]}" cy="${q[2]}" r="${r*1.05}" fill="#fff" stroke="#7c6cff" stroke-width="${1.2/z}" pointer-events="none"/>`
          +`<circle data-n="${i}" data-k="${q[0]}" cx="${q[1]}" cy="${q[2]}" r="${Math.max(hit,r*2)}" fill="transparent"/>`;
      }
    });
  });
  N.forEach((p,i)=>{
    const sel=i===nodeSel;
    h+=`<rect x="${p.x-r}" y="${p.y-r}" width="${2*r}" height="${2*r}" fill="${sel?'#7c6cff':'#fff'}" stroke="#7c6cff" stroke-width="${1.2/z}" pointer-events="none"${p.smooth?` rx="${r}"`:''}/>`
      +`<circle data-n="${i}" data-k="a" cx="${p.x}" cy="${p.y}" r="${hit}" fill="transparent"/>`;
  });
  return h;
};

/* ---- ২. Simplify ---- */
let st=null;
function sampleSub(nodes,closed,step){
  const pts=[],n=nodes.length,cnt=closed?n:n-1;
  for(let i=0;i<cnt;i++){
    const a=nodes[i],b=nodes[(i+1)%n];
    const len=Math.hypot(a.ox-a.x,a.oy-a.y)+Math.hypot(b.ix-a.ox,b.iy-a.oy)+Math.hypot(b.x-b.ix,b.y-b.iy);
    const m=Math.max(1,Math.ceil(Math.max(len,Math.hypot(b.x-a.x,b.y-a.y))/step));
    for(let k=0;k<m;k++){pts.push(bez([a.x,a.y],[a.ox,a.oy],[b.ix,b.iy],[b.x,b.y],k/m));}
  }
  return pts;
}
function simplifySub(sp,tol,step){
  if(window.__shapeLab&&sp.nodes.length>=3){try{const r=window.__shapeLab.simplifyNodes(sp.nodes,sp.closed!==false,tol*2);if(r&&r.length>=2)return{nodes:r,closed:sp.closed};}catch(e){}}
  if(sp.closed===false)return sp;
  const pts=sampleSub(sp.nodes,true,step);
  if(pts.length<8)return sp;
  const loop=pts.map(q=>[q[0]/step,q[1]/step]);
  const nd=fitLoop(loop,1,Math.max(.1,tol/step/.4));
  if(!nd||nd.length<3)return sp;
  nd.forEach(q=>{q.x*=step;q.y*=step;q.ix*=step;q.iy*=step;q.ox*=step;q.oy*=step;});
  return{nodes:nd,closed:true};
}
function apply(){
  if(!st)return;
  let before=0,after=0;
  st.items.forEach(it=>{
    const s=byId(it.id);if(!s)return;
    const tol=st.level*it.D*.0004,step=clampN(it.D/500,.25,2);
    const main=simplifySub({nodes:clone(it.nodes),closed:it.closed},tol,step);
    s.nodes=main.nodes;before+=it.nodes.length;after+=main.nodes.length;
    if(it.more)s.more=it.more.map(m=>{const r=simplifySub({nodes:clone(m.nodes),closed:m.closed!==false},tol,step);before+=m.nodes.length;after+=r.nodes.length;return Object.assign({},m,{nodes:r.nodes,closed:r.closed!==false});});
  });
  const msg=document.getElementById('sp-msg');if(msg)msg.textContent=`নোড: ${before} → ${after}`;
  nodeSel=null;render();
}
function sheetHTML(){
  return `<h3>✨ Simplify (কম নোড, মসৃণ)</h3>
  <p class="muted" style="margin:0 0 8px">স্লাইডার বাড়ালে নোড কমে ও পাথ আরও মসৃণ হয়। কোণাগুলো তীক্ষ্ণই থাকে। আকার বেশি বদলালে কমিয়ে দিন।</p>
  <div class="row"><label>Smooth</label><input type="range" data-sp="lv" min="0.5" max="12" step="0.5" value="${st.level}" style="flex:1"><span class="v" id="sp-v">${st.level}</span></div>
  <div class="muted" id="sp-msg" style="margin:6px 0"></div>
  <div class="acts"><button class="btn sm" data-sp="reset">↺ আগের অবস্থা</button><button class="btn pri" data-sp="ok">✓ ঠিক আছে</button></div>`;
}
function open(){
  const items=[];
  getSels().forEach(s=>{if(['rect','ellipse','poly'].includes(s.type))toPath(s);if(s.type==='path'){const B=bboxOf(s);items.push({id:s.id,nodes:clone(s.nodes),closed:s.closed!==false,more:s.more?clone(s.more):null,D:Math.max(20,Math.hypot(B.w,B.h))});}});
  if(!items.length){toast('পাথ বা আউটলাইন করা অক্ষর সিলেক্ট করুন',2400);return;}
  st={items,level:3};
  sheet.innerHTML=sheetHTML();modal.classList.add('show');apply();
}
sheet.addEventListener('input',e=>{const t=e.target;if(!st||!t.dataset||t.dataset.sp!=='lv')return;st.level=+t.value;const v=document.getElementById('sp-v');if(v)v.textContent=t.value;apply();});
sheet.addEventListener('change',e=>{const t=e.target;if(st&&t.dataset&&t.dataset.sp==='lv')commit();});
sheet.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-sp]');if(!t||!st||t.tagName==='INPUT')return;
  if(t.dataset.sp==='reset'){st.items.forEach(it=>{const s=byId(it.id);if(s){s.nodes=clone(it.nodes);if(it.more)s.more=clone(it.more);}});st.level=0;sheet.innerHTML=sheetHTML();render();commit();}
  else if(t.dataset.sp==='ok'){commit();closeModal();fullRender();updateBars();st=null;}
});
modal.addEventListener('click',e=>{if(e.target===modal&&st){commit();st=null;}});

/* ---- বোতাম ---- */
const nb=document.getElementById('nodebar'),ref=document.getElementById('n-round')||document.getElementById('n-sharp');
if(nb&&ref){const b=document.createElement('button');b.className='btn';b.id='n-simp';b.textContent='✨ Simplify';ref.insertAdjacentElement('afterend',b);b.onclick=open;}
const bar=document.getElementById('selbar'),r2=document.getElementById('sb-expand')||document.getElementById('sb-rd')||document.getElementById('sb-xf');
let sb=null;
if(bar&&r2){sb=document.createElement('button');sb.className='btn sm';sb.id='sb-simp';sb.textContent='✨ Simplify';sb.style.display='none';r2.insertAdjacentElement('afterend',sb);sb.onclick=open;}
const f=window.updateBars;
window.updateBars=function(){f.apply(this,arguments);if(sb)sb.style.display=getSels().some(s=>['path','rect','ellipse','poly'].includes(s.type))?'':'none';};
window.updateBars();
window.__illustraSimplify={open,simplifySub};
})();

;
/* ==== pro19.js ==== */
/* pro19.js — ফন্ট যোগ ঠিক করা: যেকোনো ফাইল (এক্সটেনশন ছাড়া/বাংলা নামও), Google Fonts নাম দিয়ে যোগ */
(function(){
/* ---- ফাইল যাচাই (ম্যাজিক বাইট) ---- */
function kind(buf){
  const b=new Uint8Array(buf.slice(0,4)),s=String.fromCharCode(...b);
  if(s==='wOFF')return 'woff';if(s==='wOF2')return 'woff2';if(s==='OTTO')return 'otf';if(s==='true'||s==='ttcf')return 'ttf';
  if(b[0]===0&&b[1]===1&&b[2]===0&&b[3]===0)return 'ttf';
  return null;
}
const MIME={ttf:'font/ttf',otf:'font/otf',woff:'font/woff',woff2:'font/woff2'};
function toDataURL(buf,k){
  return new Promise(res=>{const r=new FileReader();r.onload=()=>res(r.result);r.readAsDataURL(new Blob([buf],{type:MIME[k]||'application/octet-stream'}));});
}
function uniqueName(base,aidNew){
  let name=base,i=2;
  const taken=n=>(doc.fonts||[]).some(f=>f.name===n)||(typeof BUILTIN_FONTS!=='undefined'&&BUILTIN_FONTS.includes(n));
  while(taken(name)){
    const ex=(doc.fonts||[]).find(f=>f.name===name);
    if(ex&&assets[ex.aid]===assets[aidNew])return name;
    name=base+' '+i++;
  }
  return name;
}
function cleanName(file,n){
  let nm=String(file.name||'').replace(/\.[^.]+$/,'').replace(/[^\p{L}\p{M}\p{N}\-_ ]/gu,'').trim().slice(0,30);
  if(!nm||/^(\d|primary|document|image)/i.test(nm)&&nm.length<3)nm='';
  return nm||('Font '+n);
}
async function addOne(file){
  const buf=await file.arrayBuffer();
  const k=kind(buf);
  if(!k)return{ok:false,why:'ফন্ট ফাইল নয় ('+(file.name||'?')+')'};
  const url=await toDataURL(buf,k),aid=addAsset(url);
  const name=uniqueName(cleanName(file,(doc.fonts||[]).length+1),aid);
  // ফন্ট লোড হয় কি না যাচাই
  let okLoad=false;
  try{const ff=new FontFace(name,'url('+url+')');await ff.load();document.fonts.add(ff);okLoad=true;}catch(e){}
  if(!okLoad)return{ok:false,why:'ফন্ট খোলা গেল না ('+(file.name||'?')+')'};
  doc.fonts=(doc.fonts||[]).filter(f=>f.name!==name);doc.fonts.push({name,aid});
  return{ok:true,name};
}
async function addFiles(files){
  const ok=[],bad=[];
  for(const f of files){try{const r=await addOne(f);if(r.ok)ok.push(r.name);else bad.push(r.why);}catch(e){bad.push('ব্যর্থ: '+(f.name||'?'));}}
  if(ok.length){
    getSels().forEach(s=>{if(s.type==='text')s.font=ok[ok.length-1];});cur.font=ok[ok.length-1];
    commit();render();renderProps();
    toast('ফন্ট যোগ হয়েছে: '+ok.join(', ')+(bad.length?' · বাদ '+bad.length+'টি':''),3200);
  }else toast(bad[0]||'ফন্ট যোগ হয়নি',3500);
}
window.addFontFile=file=>addFiles([file]);
// পুরনো ফাইল-ইনপুট হ্যান্ডলারের আগেই ধরি
document.addEventListener('change',e=>{
  const t=e.target;
  if(!(t&&t.dataset&&t.dataset.file==='font'))return;
  e.stopImmediatePropagation();
  const fl=[...t.files];t.value='';
  if(!fl.length)return;
  addFiles(fl);
},true);

/* ---- Google Fonts ---- */
const ENC=encodeURIComponent;
async function fetchText(u){const r=await fetch(u);if(!r.ok)throw new Error('http '+r.status);return r.text();}
async function fetchBuf(u){const r=await fetch(u);if(!r.ok)throw new Error('http '+r.status);return r.arrayBuffer();}
async function addGoogle(fam,quiet){
  const T=(m,t)=>{if(!quiet)toast(m,t);};
  fam=fam.trim().replace(/\s+/g,' ');
  if(!fam){T('ফন্টের নাম লিখুন (যেমন Noto Sans Bengali)',2600);return;}
  T('Google Fonts থেকে আনা হচ্ছে…',4000);
  let css=null;
  const base='https://fonts.googleapis.com/css2?family='+ENC(fam).replace(/%20/g,'+');
  for(const q of [':wght@400;700','']){
    try{css=await fetchText(base+q+'&display=swap');break;}catch(e){css=null;}
  }
  if(!css){T('ফন্ট পাওয়া যায়নি। নামের বানান (বড়/ছোট হাতের) ও ইন্টারনেট দেখুন',4200);return false;}
  const blocks=[...css.matchAll(/@font-face\s*\{([^}]*)\}/g)].map(m=>m[1]);
  const faces=[];
  blocks.forEach(b=>{
    const u=/url\(([^)]+)\)/.exec(b),w=/font-weight:\s*(\d+)/.exec(b),ur=/unicode-range:\s*([^;]+);/.exec(b),st=/font-style:\s*(\w+)/.exec(b);
    if(!u)return;if(st&&st[1]!=='normal')return;
    faces.push({url:u[1].replace(/["']/g,''),w:w?w[1]:'400',ur:ur?ur[1].trim():null});
  });
  if(!faces.length){T('এই ফন্টের ফাইল পাওয়া যায়নি',3000);return false;}
  const use=faces.slice(0,16),out=[];
  try{
    for(let i=0;i<use.length;i++){
      const f=use[i];T(`ডাউনলোড ${i+1}/${use.length}…`,1500);
      const buf=await fetchBuf(f.url),k=kind(buf)||'woff2';
      const url=await toDataURL(buf,k),aid=addAsset(url);
      out.push({aid,w:f.w,ur:f.ur});
    }
  }catch(e){T('ডাউনলোড ব্যর্থ — ইন্টারনেট দেখুন',3500);return false;}
  const name=fam;
  doc.fonts=(doc.fonts||[]).filter(f=>f.name!==name);
  const entry={name,aid:out[0].aid,faces:out};
  doc.fonts.push(entry);
  await registerAll(entry);
  if(!quiet){getSels().forEach(s=>{if(s.type==='text')s.font=name;});cur.font=name;
  commit();render();renderProps();
  toast('Google ফন্ট যোগ হয়েছে: '+name,3000);}
  return true;
}
window.__gfont=addGoogle;
const registered=new Set();
async function registerAll(entry){
  for(const f of entry.faces){
    const key=entry.name+'|'+f.aid;if(registered.has(key))continue;
    try{
      const d={weight:f.w};if(f.ur)d.unicodeRange=f.ur;
      const ff=new FontFace(entry.name,'url('+assetURL(f.aid)+')',d);await ff.load();document.fonts.add(ff);registered.add(key);
    }catch(e){}
  }
}
const oldReg=window.registerFont;
window.registerFont=async function(name,aid){
  const e=(doc.fonts||[]).find(x=>x.name===name&&x.faces);
  if(e){await registerAll(e);return true;}
  return oldReg.apply(this,arguments);
};
window.fontFaceCSS=function(f){
  if(f.faces)return f.faces.filter(x=>assets[x.aid]).map(x=>`@font-face{font-family:"${f.name}";font-weight:${x.w};${x.ur?`unicode-range:${x.ur};`:''}src:url(${assets[x.aid]})}`).join('');
  return `@font-face{font-family:"${f.name}";src:url(${assets[f.aid]})}`;
};

/* ---- ফন্ট শিটে Google ইনপুট বসানো ---- */
const mo=new MutationObserver(()=>{
  document.querySelectorAll('.fm-sheet').forEach(sh=>{
    if(sh.querySelector('.fm-g'))return;
    const bar=sh.querySelector('.fm-bar');if(!bar)return;
    const row=document.createElement('div');row.className='fm-g';
    row.style.cssText='display:flex;gap:6px;padding:6px 0';
    row.innerHTML='<input class="fm-gq" type="text" placeholder="Google Font নাম, যেমন: Noto Sans Bengali" style="flex:1;min-width:0;background:#12121a;color:#fff;border:1px solid #3a3a55;border-radius:10px;padding:10px"><button class="btn sm pri fm-gb">⬇ Google থেকে</button>';
    bar.insertAdjacentElement('afterend',row);
    const go=()=>{const v=row.querySelector('.fm-gq').value;addGoogle(v);};
    row.querySelector('.fm-gb').onclick=go;
    row.querySelector('.fm-gq').addEventListener('keydown',e=>{if(e.key==='Enter')go();});
  });
});
mo.observe(document.body,{childList:true,subtree:true});
window.__illustraFonts={addFiles,addGoogle,kind};
})();

;
/* ==== pro20.js ==== */
/* pro20: টেক্সট ট্যাপ হিট-এরিয়া, স্মুথ ড্র্যাগ (rAF), Outline → টেক্সটে ফেরান */
(function(){
const NS='http://www.w3.org/2000/svg';
/* 1) হিট এরিয়া: টেক্সট ও আউটলাইন পাথ */
const r0=window.render;
window.render=function(){
  r0.apply(this,arguments);
  try{shapesG.querySelectorAll('[data-hw]').forEach(n=>n.remove());}catch(e){}
  if(typeof action!=='undefined'&&action&&['move','resize','rotate'].includes(action.type))return; // ড্র্যাগের সময় হিট-এরিয়া বানানো বাদ (দ্রুত)
  try{
    const items=[];
    doc.shapes.forEach(s=>{
      if(!s.vis||s.lock)return;
      const el=document.getElementById('s'+s.id);if(!el)return;
      if(s.type==='text'){let b=null;try{b=el.getBBox();}catch(_){}if(b&&isFinite(b.x)&&b.width>0)items.push([s,el,b]);}
      else if(s.type==='path'&&s.otg!=null&&s.fillOn!==false)items.push([s,el,null]);
      else if(['path','line','rect','ellipse','poly'].includes(s.type)&&(s.fillOn===false||(s.sw||0)*view.z<10)&&(s.nodes?s.nodes.length<400:true))items.push([s,el,null,1]);
    });
    const sw=16/view.z;
    items.forEach(([s,el,b,thin])=>{
      let h;
      if(b){h=document.createElementNS(NS,'rect');h.setAttribute('x',b.x);h.setAttribute('y',b.y);h.setAttribute('width',b.width);h.setAttribute('height',b.height);h.setAttribute('fill','transparent');}
      else{const tmp=document.createElementNS(NS,'g');tmp.innerHTML=geom(s,'fill="none"');h=tmp.firstElementChild;if(!h)return;h.setAttribute('fill','none');if(s.m){const g=document.createElementNS(NS,'g');g.setAttribute('transform','matrix('+s.m.join(' ')+')');g.appendChild(h);h=g;}}
      const tgt=b?h:(h.firstElementChild&&h.tagName==='g'?h.firstElementChild:h);
      tgt.setAttribute('stroke','transparent');tgt.setAttribute('stroke-width',sw);tgt.setAttribute('pointer-events',thin?'stroke':'all');
      tgt.setAttribute('data-hit','1');
      if(b&&s.m){const g=document.createElementNS(NS,'g');g.setAttribute('transform','matrix('+s.m.join(' ')+')');g.appendChild(h);h=g;}
      h.setAttribute('data-hw','1');el.appendChild(h);
    });
  }catch(e){console.warn('hit',e);}
};
/* 2) স্মুথ ড্র্যাগ: pointermove কে প্রতি ফ্রেমে একবার চালানো */
const om=window.onMove;let pend=null,raf=0;
function flush(){if(raf){cancelAnimationFrame(raf);raf=0;}if(pend){const e=pend;pend=null;if(typeof action!=='undefined'&&action)om(e);}}
window.onMove=function(e){
  const a=typeof action!=='undefined'?action:null;
  if(!a||a.type==='pan'){return om(e);}
  pend=e;
  if(!raf)raf=requestAnimationFrame(()=>{raf=0;flush();});
};
const sv=document.getElementById('svg')||document.querySelector('svg');
['pointerup','pointercancel'].forEach(t=>window.addEventListener(t,flush,true));
/* 3) Outline → টেক্সটে ফেরান */
const oc=window.createOutlines;
window.createOutlines=function(){
  const texts=getSels().filter(t=>t.type==='text').map(clone);
  const g0=doc.gnext;
  oc.apply(this,arguments);
  try{
    const done=texts.filter(t=>!doc.shapes.some(s=>s.id===t.id));
    doc.otext=doc.otext||{};
    done.forEach((t,i)=>{const gid=g0+i;doc.otext[gid]=t;doc.shapes.forEach(s=>{if(s.gid===gid)s.otg=gid;});});
    if(done.length){updateBars();toast('Outline হয়েছে। আবার টেক্সট করতে: সিলেক্ট করে "↩ টেক্সটে ফেরান" চাপুন',4000);}
  }catch(e){console.warn(e);}
};
function restore(){
  const keys=new Set();getSels().forEach(s=>{if(s.otg!=null&&doc.otext&&doc.otext[s.otg])keys.add(s.otg);});
  if(!keys.size){toast('এটা Outline করা টেক্সট নয়',2200);return;}
  const ids=[];
  keys.forEach(k=>{
    const i=doc.shapes.findIndex(s=>s.otg===k);if(i<0)return;
    const t=clone(doc.otext[k]);
    doc.shapes.forEach(s=>{if(s.otg===k){s.vis=false;delete s.otg;}});
    doc.shapes.splice(i,0,t);
    ids.push(t.id);delete doc.otext[k];
  });
  selIds=ids;commit();fullRender();
  toast('টেক্সটে ফেরানো হয়েছে। Outline পাথগুলো লুকানো আছে (Layers-এ পাবেন)',3500);
}
const ref=document.getElementById('sb-ol');
if(ref){
  const b=document.createElement('button');b.className='btn sm';b.id='sb-ot';b.textContent='↩ টেক্সটে ফেরান';b.style.display='none';
  const bar=document.getElementById('selbar');bar.insertAdjacentElement('afterbegin',b);b.style.background='#6c5ce7';b.style.color='#fff';b.onclick=restore;
  const f=window.updateBars;
  window.updateBars=function(){f.apply(this,arguments);b.style.display=getSels().some(s=>s.otg!=null&&doc.otext&&doc.otext[s.otg])?'':'none';};
  window.updateBars();
}
window.__illustraRestore={restore};
})();

;
/* ==== pro21.js ==== */
/* pro21: Illustrator/Photopea-র মতো চিকন (১px) পাথ লাইন ও ছোট ডট — সব ওভারলেতে একই */
(function(){
const NS='#7c6cff';
const o=window.renderOverlay;
window.renderOverlay=function(){
  o.apply(this,arguments);
  try{
    const ov=document.getElementById('over')||over;if(!ov)return;
    const z=view.z,thin=1/z;
    const dots=!!pen||['node','addanchor','delanchor','convert','touch'].includes(tool);
    ov.querySelectorAll('path,line,polygon,rect,polyline').forEach(e=>{
      if(e.tagName==='polyline')return;
      const st=(e.getAttribute('stroke')||'').toLowerCase();
      if(st===NS&&e.getAttribute('stroke-width')!=null)e.setAttribute('stroke-width',thin);
    });
    if(dots)ov.querySelectorAll('circle').forEach(c=>{
      const r=parseFloat(c.getAttribute('r'));if(!isFinite(r)||c.dataset.sm)return;
      if(c.getAttribute('stroke')===NS||c.getAttribute('stroke')==='#7c6cff'){
        c.setAttribute('r',Math.max(3.2/z,r*.62));c.setAttribute('stroke-width',thin);
      }
    });
  }catch(e){}
};
})();

;
/* ==== pro22.js ==== */
/* pro22: আঙুলে ধরার মতো বড় বাটন (কমপক্ষে ~40px) */
(function(){
const st=document.createElement('style');
st.textContent=`.btn.sm{min-height:40px;padding:8px 12px;font-size:13px}
.mini{min-width:40px;min-height:40px}
.keyswatch{width:30px!important;height:30px!important}
input[type=checkbox]{width:22px;height:22px}
#selbar{gap:6px;padding-top:6px;padding-bottom:6px}`;
document.head.appendChild(st);
})();

;
/* ==== pro23.js ==== */
/* pro23: সিলেক্ট বারের কম-ব্যবহৃত বাটন "⋯ আরও" মেনুতে */
(function(){
const bar=document.getElementById('selbar');if(!bar)return;
const MOVE=['sb-xf','sb-ap','sb-art','sb-rc','sb-rd','sb-iw','sb-expand','sb-simp'];
const more=document.createElement('button');more.className='btn sm';more.id='sb-more';more.textContent='⋯ আরও';more.style.display='none';
const ug=document.getElementById('sb-ungroup');(ug||bar.lastElementChild).insertAdjacentElement('afterend',more);
const pop=document.createElement('div');pop.id='more-pop';
pop.style.cssText='position:fixed;z-index:70;display:none;background:#1c1c2a;border:1px solid #3a3a55;border-radius:14px;padding:8px;box-shadow:0 8px 26px #000a;max-width:calc(100vw - 12px);flex-wrap:wrap;gap:6px';
document.body.appendChild(pop);
function sync(){
  MOVE.forEach(id=>{const b=document.getElementById(id);if(b&&b.parentElement!==pop)pop.appendChild(b);});
  const any=[...pop.children].some(b=>b.style.display!=='none');
  more.style.display=any?'':'none';if(!any)pop.style.display='none';
}
function openPop(){
  pop.style.display='flex';
  const r=more.getBoundingClientRect(),w=pop.offsetWidth,h=pop.offsetHeight;
  pop.style.left=Math.max(6,Math.min(r.left,innerWidth-w-6))+'px';
  pop.style.top=Math.max(6,r.top-h-8)+'px';
}
more.onclick=e=>{e.stopPropagation();pop.style.display==='flex'?pop.style.display='none':openPop();};
pop.addEventListener('click',e=>{const b=e.target.closest('button');if(b&&b.id!=='sb-iw')setTimeout(()=>{pop.style.display='none';},0);});
document.addEventListener('pointerdown',e=>{if(pop.style.display==='flex'&&!pop.contains(e.target)&&e.target!==more&&!(e.target.closest&&e.target.closest('#iw-pop')))pop.style.display='none';},true);
const f=window.updateBars;
window.updateBars=function(){f.apply(this,arguments);sync();};
window.updateBars();
})();

;
/* ==== pro24.js ==== */
/* pro24: "সব কোণা" রাউন্ড শিটে "শুধু একটা কোণা বাছুন" বাটন */
(function(){
const sheet=document.querySelector('.sheet')||document.getElementById('sheet');if(!sheet)return;
const mo=new MutationObserver(()=>{
  if(!sheet.querySelector('[data-rd=type]')||sheet.querySelector('#rd-one'))return;
  const h=sheet.querySelector('h3');if(!h||h.textContent.indexOf('সব কোণা')<0)return;
  const b=document.createElement('button');b.className='btn pri';b.id='rd-one';b.style.cssText='width:100%;margin:6px 0 10px';
  b.textContent='☝ শুধু একটা কোণা বেছে রাউন্ড করুন';
  b.onclick=()=>{
    const q=s=>sheet.querySelector(s);
    q('[data-rd=reset]')&&q('[data-rd=reset]').click();
    q('[data-rd=ok]')&&q('[data-rd=ok]').click();
    const e=document.getElementById('sb-edit');if(e)e.click();
    toast('যে কোণা রাউন্ড করবেন সেটার ডটে ট্যাপ করুন, তারপর উপরের "◜ Round" চাপুন',4500);
  };
  h.insertAdjacentElement('afterend',b);
});
mo.observe(sheet,{childList:true,subtree:true});
})();

;
/* ==== pro25.js ==== */
/* pro25: Calligraphy টুল — নিব (কোণ/চাপা), চাপ/গতি, টেপার, স্মুথিং, গাইড, প্রিসেট */
(function(){
const KEY='illustra-cal';
const PRESETS={
 bamboo:{n:'🎋 বাঁশের কলম',W:30,ang:40,rnd:.16,dyn:0,minS:.5,sm:5,t0:0,t1:0},
 reed:{n:'✒ রিড/চিসেল',W:36,ang:35,rnd:.1,dyn:.15,minS:.6,sm:6,t0:0,t1:0},
 round:{n:'● গোল নিব',W:16,ang:0,rnd:1,dyn:.5,minS:.35,sm:5,t0:.05,t1:.05},
 brush:{n:'🖌 তুলি',W:34,ang:0,rnd:1,dyn:.8,minS:.15,sm:7,t0:.25,t1:.4},
 marker:{n:'🖍 মার্কার',W:26,ang:45,rnd:.5,dyn:0,minS:.6,sm:4,t0:0,t1:0},
 desi:{n:'🪶 দেশি কলম',W:22,ang:25,rnd:.28,dyn:.55,minS:.25,sm:6,t0:.12,t1:.3}
};
let S=Object.assign({W:30,ang:40,rnd:.16,dyn:0,minS:.5,sm:5,t0:0,t1:0,guide:false,xh:4,asc:3,desc:3,slant:0,y0:null,gs:5,preset:'bamboo'},(()=>{try{return JSON.parse(localStorage.getItem(KEY))||{};}catch(e){return{};}})());
const save=()=>{try{localStorage.setItem(KEY,JSON.stringify(S));}catch(e){}};

/* ---- রেজিস্ট্রেশন ---- */
TOOLINFO.callig=['Calligraphy','নিবের মতো আঁকুন — কোণ অনুযায়ী মোটা-সরু রেখা। নিচের বারে নিব, কোণ ও সেটিংস'];
ICONS.callig='<path d="M12 3l5 7-5 11-5-11z"/><circle cx="12" cy="11" r="1.6"/><path d="M12 12.6V21"/>';
const bg=GROUPS.find(g=>g[0]==='brush');if(bg&&!bg[2].includes('callig'))bg[2].splice(1,0,'callig');
BRUSH_TOOLS.push('callig');NOBOX_TOOLS.push('callig');

/* ---- জ্যামিতি ---- */
const wrap=a=>{while(a>Math.PI)a-=2*Math.PI;while(a<=-Math.PI)a+=2*Math.PI;return a;};
function support(p,s,psi,W,ang,rnd){
  const a=s*W/2,b=Math.max(a*rnd,.01);
  const th=ang*Math.PI/180,c=Math.cos(th),sn=Math.sin(th);
  const nx=Math.cos(psi),ny=Math.sin(psi);
  const mx=nx*c+ny*sn,my=-nx*sn+ny*c;           // নিব ফ্রেমে নর্মাল
  const d=Math.sqrt(a*a*mx*mx+b*b*my*my)||1;
  const qx=a*a*mx/d,qy=b*b*my/d;
  return [p[0]+qx*c-qy*sn,p[1]+qx*sn+qy*c];
}
function resample(pts,pr,tm,smooth,step){
  let P=[pts[0].slice()];const ds=Math.max(.5,step*.35);
  for(let i=1;i<pts.length;i++){const a=pts[i-1],b=pts[i],d=Math.hypot(b[0]-a[0],b[1]-a[1]),m=Math.max(1,Math.ceil(d/ds));for(let q=1;q<=m;q++)P.push([a[0]+(b[0]-a[0])*q/m,a[1]+(b[1]-a[1])*q/m]);}
  const k=Math.round(smooth);
  for(let it=0;it<k*2;it++){ // মুভিং-এভারেজ মসৃণকরণ (প্রান্ত স্থির)
    if(P.length<3)break;
    const Q=[P[0]];
    for(let i=1;i<P.length-1;i++)Q.push([(P[i-1][0]+2*P[i][0]+P[i+1][0])/4,(P[i-1][1]+2*P[i][1]+P[i+1][1])/4]);
    Q.push(P[P.length-1]);P=Q;
  }
  // arc-length ধরে ইউনিফর্ম রিস্যাম্পল
  const cum=[0];for(let i=1;i<P.length;i++)cum.push(cum[i-1]+Math.hypot(P[i][0]-P[i-1][0],P[i][1]-P[i-1][1]));
  const L=cum[cum.length-1];
  const raw=[0];for(let i=1;i<pts.length;i++)raw.push(raw[i-1]+Math.hypot(pts[i][0]-pts[i-1][0],pts[i][1]-pts[i-1][1]));
  const RL=raw[raw.length-1]||1;
  const out=[],f=[];
  const n=Math.max(2,Math.ceil(L/step)+1);
  let j=0;
  for(let i=0;i<n;i++){
    const d=L*i/(n-1);
    while(j<P.length-2&&cum[j+1]<d)j++;
    const seg=cum[j+1]-cum[j]||1,t=Math.max(0,Math.min(1,(d-cum[j])/seg));
    out.push([P[j][0]+(P[j+1][0]-P[j][0])*t,P[j][1]+(P[j+1][1]-P[j][1])*t]);
    // কাঁচা পয়েন্টের সাথে "বল" মান মিলানো
    const rd=RL*i/(n-1);let m=0;while(m<raw.length-2&&raw[m+1]<rd)m++;
    const rs=raw[m+1]-raw[m]||1,rt=Math.max(0,Math.min(1,(rd-raw[m])/rs));
    f.push(pr[m]+(pr[m+1]-pr[m])*rt);
  }
  return {pts:out,f,L};
}
/* pts=[[x,y]..], force=[0..1] (১=পূর্ণ মোটা) */
function buildPoly(pts,force,Sx,z){
  const W=Sx.W,step=Math.max(.6/z,W*.09);
  if(pts.length<2||Math.hypot(pts[pts.length-1][0]-pts[0][0],pts[pts.length-1][1]-pts[0][1])<W*.05&&pts.length<4){
    const o=[],c=pts[0];for(let j=0;j<24;j++)o.push(support(c,1,j*Math.PI/12,W,Sx.ang,Sx.rnd));return o;
  }
  const R=resample(pts,force,null,Sx.sm,step),P=R.pts,n=P.length,L=R.L;
  const s=P.map((_,i)=>{
    let fo=R.f[i];fo=Math.max(0,Math.min(1,fo));
    let v=(1-Sx.dyn)+Sx.dyn*(Sx.minS+(1-Sx.minS)*fo);
    const d=L*i/(n-1);
    if(Sx.t0>0){const t=Math.min(1,d/(Sx.t0*L+1e-6));v*=.06+.94*(t*t*(3-2*t));}
    if(Sx.t1>0){const t=Math.min(1,(L-d)/(Sx.t1*L+1e-6));v*=.06+.94*(t*t*(3-2*t));}
    return Math.max(.03,v);
  });
  // s মসৃণ করা
  for(let it=0;it<2;it++)for(let i=1;i<n-1;i++)s[i]=(s[i-1]+2*s[i]+s[i+1])/4;
  const phi=P.map((_,i)=>{const a=P[Math.max(0,i-1)],b=P[Math.min(n-1,i+1)];return Math.atan2(b[1]-a[1],b[0]-a[0]);});
  const poly=[],LIM=.22;
  for(let i=0;i<n;i++){
    const psi=phi[i]+Math.PI/2;poly.push(support(P[i],s[i],psi,W,Sx.ang,Sx.rnd));
    if(i<n-1){const d=wrap(phi[i+1]-phi[i]),k=Math.ceil(Math.abs(d)/LIM)-1;for(let q=1;q<=k;q++)poly.push(support(P[i],s[i],psi+d*q/(k+1),W,Sx.ang,Sx.rnd));}
  }
  for(let q=1;q<=10;q++)poly.push(support(P[n-1],s[n-1],phi[n-1]+Math.PI/2-Math.PI*q/10,W,Sx.ang,Sx.rnd));
  for(let i=n-1;i>=0;i--){
    const psi=phi[i]-Math.PI/2;poly.push(support(P[i],s[i],psi,W,Sx.ang,Sx.rnd));
    if(i>0){const d=wrap(phi[i-1]-phi[i]),k=Math.ceil(Math.abs(d)/LIM)-1;for(let q=1;q<=k;q++)poly.push(support(P[i],s[i],psi+d*q/(k+1),W,Sx.ang,Sx.rnd));}
  }
  for(let q=1;q<10;q++)poly.push(support(P[0],s[0],phi[0]-Math.PI/2-Math.PI*q/10,W,Sx.ang,Sx.rnd));
  return poly;
}
const forceOf=a=>{ // প্রতিটি পয়েন্টের "বল": স্টাইলাস চাপ বা (আঙুলে) ধীর গতি = বেশি
  if(!a.t)a.t=a.pts.map(()=>performance.now());
  while(a.t.length<a.pts.length)a.t.push(performance.now());
  const n=a.pts.length,f=[];
  for(let i=0;i<n;i++){
    if(a.pr[i]!=null){f.push(a.pr[i]);continue;}
    const j=Math.max(0,i-2),dt=(a.t[i]-a.t[j])||16,d=Math.hypot(a.pts[i][0]-a.pts[j][0],a.pts[i][1]-a.pts[j][1])*view.z;
    const v=d/dt; // px/ms
    f.push(1-Math.max(0,Math.min(1,v/2.2)));
  }
  for(let it=0;it<2;it++)for(let i=1;i<n-1;i++)f[i]=(f[i-1]+2*f[i]+f[i+1])/4;
  return f;
};

/* ---- ড্র হুক ---- */
const sb0=window.startBrush;
window.startBrush=function(e,p){
  sb0.apply(this,arguments);
  if(tool==='callig'&&action&&action.kind==='callig'){action.t=[e.timeStamp||performance.now()];}
};
const bm0=window.brushMove;
window.brushMove=function(e,p){
  const a=action;
  if(!a||a.kind!=='callig')return bm0.apply(this,arguments);
  const last=a.pts[a.pts.length-1];
  if(Math.hypot(p.x-last[0],p.y-last[1])*view.z<1.5)return;
  a.pts.push([p.x,p.y]);a.pr.push(pressureOf(e));a.t.push(e.timeStamp||performance.now());
  renderOverlay();
};
const fb0=window.finishBrush;
window.finishBrush=function(a){
  if(a.kind!=='callig')return fb0.apply(this,arguments);
  const poly=buildPoly(a.pts,forceOf(a),S,view.z);
  const idx=dpIdx(poly,.25/view.z),sp=idx.map(i=>poly[i]);
  if(sp.length<3){render();return;}
  const s=base('path',{nodes:smoothNodes(sp,true,1/6,65),closed:true});
  s.fillOn=true;s.sw=0;s.fill=cur.stroke;s.grad=false;s.name='Calligraphy '+s.id;
  doc.shapes.push(s);selIds=[s.id];commit();render();renderProps();updateBars();
};
/* ---- ওভারলে: লাইভ প্রিভিউ + গাইড ---- */
const ro0=window.renderOverlay;
window.renderOverlay=function(){
  ro0.apply(this,arguments);
  if(tool!=='callig')return;
  const ov=document.getElementById('over');if(!ov)return;
  if(!S.showPath)ov.innerHTML='';
  const z=view.z;let h='';
  if(S.guide){
    if(S.y0==null)S.y0=doc.ay+doc.h*.6;
    const u=S.W,x1=doc.ax,x2=doc.ax+doc.w,ys=[[S.y0-S.xh*u,'মাত্রা'],[S.y0,'বেসলাইন'],[S.y0-(S.xh+S.asc)*u,'ঊর্ধ্ব'],[S.y0+S.desc*u,'নিম্ন']];
    ys.forEach(([y,l],i)=>{h+=`<line x1="${x1}" y1="${y}" x2="${x2}" y2="${y}" stroke="${i<2?'#19d3b0':'#19d3b0'}" stroke-opacity="${i<2?.9:.5}" stroke-width="${1/z}" ${i<2?'':`stroke-dasharray="${6/z} ${5/z}"`} pointer-events="none"/><text x="${x1+4/z}" y="${y-3/z}" font-size="${10/z}" fill="#19d3b0" pointer-events="none">${l}</text>`;});
    const top=S.y0-(S.xh+S.asc)*u,bot=S.y0+S.desc*u,t=Math.tan(S.slant*Math.PI/180),gs=Math.max(1,S.gs)*u;
    for(let x=x1-(bot-top)*Math.abs(t);x<=x2+(bot-top)*Math.abs(t);x+=gs){h+=`<line x1="${x+(S.y0-top)*t}" y1="${top}" x2="${x-(bot-S.y0)*t}" y2="${bot}" stroke="#19d3b0" stroke-opacity=".28" stroke-width="${1/z}" pointer-events="none"/>`;}
  }
  const a=action;
  if(a&&a.type==='brush'&&a.kind==='callig'){
    ov.querySelectorAll('polyline').forEach(e=>{if(e.getAttribute('pointer-events')==='none'&&e.getAttribute('stroke-linecap')==='round')e.remove();});
    const poly=buildPoly(a.pts,forceOf(a),S,z);
    h+=`<polygon points="${poly.map(p=>p[0].toFixed(2)+','+p[1].toFixed(2)).join(' ')}" fill="${cur.stroke}" fill-opacity=".95" pointer-events="none"/>`;
  }
  if(h)ov.insertAdjacentHTML('beforeend',h);
};

/* ---- বার ---- */
const penbar=document.getElementById('penbar');
const bar=document.createElement('div');bar.className='floatbar';bar.id='calbar';
bar.style.cssText='flex-wrap:nowrap;align-items:center;gap:6px;min-width:0;max-width:100%;box-sizing:border-box;padding:4px 6px';
bar.innerHTML=`<div id="cal-pre" style="min-width:0;flex:1;display:flex;gap:6px;overflow-x:auto;white-space:nowrap"></div>
<button class="btn sm" id="cal-pt" title="পাথ দেখান/লুকান" style="flex:none">👁 পাথ</button><button class="btn sm" id="cal-grp" title="ক্যালিগ্রাফি লেখাগুলো এক গ্রুপ করুন" style="flex:none">🔗 গ্রুপ</button><button class="btn sm" id="cal-set" style="flex:none">⚙</button><button class="btn sm" id="cal-gd" style="flex:none">📐</button>`;
document.getElementById('penbar').insertAdjacentElement('afterend',bar);
const pre=bar.querySelector('#cal-pre');
pre.innerHTML=Object.entries(PRESETS).map(([k,v])=>`<button class="btn sm" data-pr="${k}">${v.n}</button>`).join('');
const $c=s=>bar.querySelector(s);
function nibPreview(el,W,ang,rnd){const a=Math.min(14,W/2*(34/ (Math.max(W,30)))),b=Math.max(1.2,a*rnd);el.innerHTML=`<ellipse rx="${a}" ry="${b}" transform="rotate(${ang})" fill="#e8e8f0"/>`;}
function syncBar(){
  $c('#cal-pt').classList.toggle('pri',!!S.showPath);
  pre.querySelectorAll('[data-pr]').forEach(b=>{b.classList.toggle('pri',b.dataset.pr===S.preset);});
  $c('#cal-gd').classList.toggle('pri',!!S.guide);
}
pre.addEventListener('click',e=>{const b=e.target.closest('[data-pr]');if(!b)return;const p=PRESETS[b.dataset.pr];Object.assign(S,p);delete S.n;S.preset=b.dataset.pr;save();syncBar();});
$c('#cal-pt').onclick=()=>{S.showPath=!S.showPath;syncBar();render();renderOverlay();toast(S.showPath?'পাথ দেখাচ্ছে (এডিটের জন্য Select/Edit Path টুল ব্যবহার করুন)':'পাথ লুকানো',2200);};
$c('#cal-gd').onclick=()=>{S.guide=!S.guide;if(S.guide){const r=rectOf();S.y0=Math.round(((r.height*.45)-view.y)/view.z);}save();syncBar();renderOverlay();};
$c('#cal-set').onclick=()=>openSheet();
$c('#cal-grp').onclick=()=>{
  const ids=doc.shapes.filter(x=>x.vis!==false&&!x.gid&&/^Calligraphy /.test(x.name||'')).map(x=>x.id);
  if(ids.length<2){toast('গ্রুপ করার মতো ২+টি আলাদা ক্যালিগ্রাফি স্ট্রোক নেই',2500);return;}
  selIds=ids;groupSel();doc.gnames=doc.gnames||{};const g=byId(ids[0]).gid;doc.gnames[g]='Calligraphy';
  selIds=ids;commit();render();renderProps();updateBars();toast('✓ '+ids.length+'টি স্ট্রোক এক গ্রুপ। এখন Select টুলে ট্যাপ করলে সব একসাথে সরানো যাবে',3500);
};
const st0=window.setTool;
window.setTool=function(t){st0.apply(this,arguments);bar.classList.toggle('show',t==='callig');if(t==='callig')syncBar();};

/* ---- সেটিংস শিট ---- */
function curveDemo(){const o=[],f=[];for(let i=0;i<=40;i++){const t=i/40;o.push([20+t*220,60+Math.sin(t*Math.PI*2)*28-(t>.5?0:0)]);f.push(1-Math.abs(Math.sin(t*Math.PI))*.7);}return {o,f};}
function sheetHTML(){
  const row=(k,l,min,max,step,sfx)=>`<div class="row"><label style="min-width:96px">${l}</label><input type="range" data-cs="${k}" min="${min}" max="${max}" step="${step}" value="${S[k]}" style="flex:1"><span class="v" id="cv-${k}">${S[k]}${sfx||''}</span></div>`;
  const dm=curveDemo(),poly=buildPoly(dm.o,dm.f,S,1);
  return `<h3>⚙ ক্যালিগ্রাফি সেটিংস</h3>
  <svg viewBox="0 0 260 120" style="width:100%;height:100px;background:#1b1b29;border-radius:10px" id="cs-prev"><polygon fill="#e8e8f0" points="${poly.map(p=>p[0].toFixed(1)+','+p[1].toFixed(1)).join(' ')}"/></svg>
  <div class="muted" style="margin:6px 0">নিব</div>
  ${row('W','নিবের মাপ',2,120,1)}${row('ang','নিবের কোণ',0,179,1,'°')}${row('rnd','চ্যাপ্টা ↔ গোল',.05,1,.01)}
  <div class="muted" style="margin:6px 0">রেখার ধরন</div>
  ${row('dyn','চাপ/গতির প্রভাব',0,1,.05)}${row('minS','সর্বনিম্ন সরু',.05,1,.05)}${row('sm','স্থিরতা (স্মুথ)',0,12,1)}
  ${row('t0','শুরুর সরু',0,.6,.02)}${row('t1','শেষের সরু',0,.6,.02)}
  <div class="muted" style="margin:6px 0">গাইড লাইন</div>
  ${row('xh','মাত্রা-উচ্চতা (নিব)',1,12,.5)}${row('asc','ঊর্ধ্ব অংশ (নিব)',0,8,.5)}${row('desc','নিম্ন অংশ (নিব)',0,8,.5)}${row('slant','হেলান কোণ',-30,30,1,'°')}${row('gs','হেলান লাইনের ফাঁক',1,12,.5)}
  <div class="acts" style="margin-top:8px"><button class="btn sm" data-cs-act="up">▲ গাইড উপরে</button><button class="btn sm" data-cs-act="down">▼ গাইড নিচে</button><button class="btn sm" data-cs-act="guide">${S.guide?'গাইড বন্ধ':'গাইড চালু'}</button></div>
  <div class="acts" style="margin-top:8px"><button class="btn pri" data-cs-act="ok">✓ ঠিক আছে</button></div>`;
}
function openSheet(){sheet.innerHTML=sheetHTML();modal.classList.add('show');sheet.dataset.cal='1';}
function refreshPrev(){const dm=curveDemo(),p=buildPoly(dm.o,dm.f,S,1),pg=sheet.querySelector('#cs-prev polygon');if(pg)pg.setAttribute('points',p.map(q=>q[0].toFixed(1)+','+q[1].toFixed(1)).join(' '));}
sheet.addEventListener('input',e=>{
  if(sheet.dataset.cal!=='1')return;const t=e.target;if(!t.dataset||t.dataset.cs==null)return;
  S[t.dataset.cs]=+t.value;S.preset='';const v=sheet.querySelector('#cv-'+t.dataset.cs);if(v)v.textContent=t.value+(t.dataset.cs==='ang'||t.dataset.cs==='slant'?'°':'');
  save();syncBar();refreshPrev();if(S.guide)renderOverlay();
});
sheet.addEventListener('click',e=>{
  if(sheet.dataset.cal!=='1')return;const b=e.target.closest('[data-cs-act]');if(!b)return;const k=b.dataset.csAct;
  if(k==='ok'){closeModal();sheet.dataset.cal='';renderOverlay();}
  else if(k==='guide'){S.guide=!S.guide;if(S.guide&&S.y0==null)S.y0=doc.ay+doc.h*.6;save();syncBar();b.textContent=S.guide?'গাইড বন্ধ':'গাইড চালু';renderOverlay();}
  else{S.guide=true;S.y0=(S.y0==null?doc.ay+doc.h*.6:S.y0)+(k==='up'?-1:1)*S.W;save();syncBar();renderOverlay();}
});
modal.addEventListener('click',e=>{if(e.target===modal)sheet.dataset.cal='';});
window.__illustraCal={buildPoly,S:()=>S,PRESETS};
})();

;
/* ==== pro26.js ==== */
/* pro26: প্রফেশনাল Image Trace — প্রিসেট, বেজিয়ার-ফিট, কোণা/পাথ/নয়েজ কন্ট্রোল, অ্যাডাপ্টিভ লাইন-আর্ট */
(function(){
const TP={
 hi:{n:'📷 ফটো (হাই)',tmode:'color',k:24,detail:1100,tfit:.8,tcorner:55,smooth:.6,speckle:5,tblur:1,tadapt:false},
 lo:{n:'📷 ফটো (লো)',tmode:'color',k:12,detail:760,tfit:1.4,tcorner:55,smooth:.6,speckle:16,tblur:1,tadapt:false},
 c3:{n:'৩ রঙ',tmode:'color',k:3,detail:800,tfit:1,tcorner:50,smooth:.6,speckle:20,tblur:1,tadapt:false},
 c6:{n:'৬ রঙ',tmode:'color',k:6,detail:800,tfit:1,tcorner:50,smooth:.6,speckle:14,tblur:1,tadapt:false},
 c16:{n:'১৬ রঙ',tmode:'color',k:16,detail:900,tfit:.9,tcorner:55,smooth:.6,speckle:8,tblur:1,tadapt:false},
 gray:{n:'গ্রে শেড',tmode:'gray',levels:5,detail:900,tfit:1,tcorner:55,smooth:.6,speckle:10,tblur:1,tadapt:false},
 logo:{n:'⬛ B&W লোগো',tmode:'bw',thr:128,detail:1100,tfit:.55,tcorner:38,smooth:.6,speckle:8,tblur:0,tadapt:false},
 line:{n:'✏ স্কেচ/লাইন',tmode:'bw',detail:1200,tfit:.6,tcorner:45,smooth:.6,speckle:6,tblur:0,tadapt:true,tc:10},
 sil:{n:'🌑 সিলুয়েট',tmode:'bw',thr:95,detail:800,tfit:1.4,tcorner:70,smooth:.8,speckle:30,tblur:2,tadapt:false}
};
Object.assign(opt,{tfit:1,tcorner:55,tblur:1,tadapt:false,tc:10,tpre:''});
const orng2=(l,k,a,b,s)=>orng(l,k,a,b,s);
window.bodyTrace=function(){
  const s=getSel();
  if(!s||s.type!=='image')return `<div class="muted full">আগে একটি ছবি সিলেক্ট করুন (Import → Photo)।</div>`;
  const chips=Object.entries(TP).map(([k,v])=>`<button class="btn sm${opt.tpre===k?' pri':''}" data-a="tp-${k}" style="flex:none">${v.n}</button>`).join('');
  const mode=`<div class="row full"><label>Mode</label><select data-o="tmode"><option value="bw" ${opt.tmode==='bw'?'selected':''}>Black &amp; White</option><option value="gray" ${opt.tmode==='gray'?'selected':''}>Grayscale</option><option value="color" ${opt.tmode==='color'?'selected':''}>Color</option></select></div>`;
  return `<div class="muted full">প্রিসেট বাছুন, দরকার হলে নিচে সূক্ষ্ম সেটিং বদলান</div>
  <div class="full" style="display:flex;gap:6px;overflow-x:auto;padding:2px 0 6px">${chips}</div>`+mode
   +(opt.tmode==='bw'?(opt.tadapt?orng('Line কনট্রাস্ট','tc',2,40,1):orng('Threshold','thr',10,245,1))+ochk('অ্যাডাপ্টিভ (স্কেচ/ছায়ায়)','tadapt'):opt.tmode==='gray'?orng('Levels','levels',2,8,1):orng('Colors','k',2,32,1))
   +orng('Detail (পিক্সেল)','detail',200,1600,50)+orng('Paths (সূক্ষ্মতা)','tfit',0.3,3,0.1)+orng('Corners (কোণা)','tcorner',20,120,1)+orng('Noise (ছোট দাগ)','speckle',0,300,1)+orng('Blur (দানা কমান)','tblur',0,3,1)
   +(opt.tmode==='color'?ochk('সাদা ব্যাকগ্রাউন্ড বাদ দিন','ignBg'):'')+ochk('ট্রেসের পর ছবি মুছুন','delImg')
   +`<div class="acts full">${btn('trace-go','Trace করুন','pri')}</div>`;
};
document.getElementById('props').addEventListener('click',e=>{
  const b=e.target.closest('[data-a]');if(!b||!b.dataset.a.startsWith('tp-'))return;
  const p=TP[b.dataset.a.slice(3)];if(!p)return;e.stopPropagation();
  Object.keys(p).forEach(k=>{if(k!=='n')opt[k]=p[k];});opt.tpre=b.dataset.a.slice(3);renderProps();
},true);

const rowsToXY=(N,w)=>0;
window.traceSelected=async function(prev){
  prev=prev===true;
  const s=selImage();if(!s)return;
  if(!prev){toast('Trace হচ্ছে…',2000);}await tick();
  try{
    const img=await loadImage(assets[s.aid]);
    const sc=Math.min(3,(prev?Math.min(opt.detail,380):opt.detail)/Math.max(img.width,img.height));
    const w=Math.max(2,Math.round(img.width*sc)),h=Math.max(2,Math.round(img.height*sc));
    const c=document.createElement('canvas');c.width=w;c.height=h;
    const cx=c.getContext('2d',{willReadFrequently:true});
    cx.imageSmoothingQuality='high';cx.clearRect(0,0,w,h);cx.drawImage(img,0,0,w,h);
    const d=cx.getImageData(0,0,w,h).data,N=w*h;
    // প্রি-ব্লার (প্রতি চ্যানেল)
    const nb=Math.round(opt.tblur||0);
    if(nb>0){
      const ch=[0,1,2].map(q=>{let f=new Float32Array(N);for(let i=0;i<N;i++)f[i]=d[i*4+q];for(let r=0;r<nb;r++)f=boxBlur(f,w,h,1);return f;});
      for(let i=0;i<N;i++){d[i*4]=ch[0][i];d[i*4+1]=ch[1][i];d[i*4+2]=ch[2][i];}
    }
    const lum=new Float32Array(N),opaque=new Uint8Array(N);
    for(let i=0;i<N;i++){const a=d[i*4+3]/255;opaque[i]=a>.5?1:0;
      const r=d[i*4]*a+255*(1-a),g=d[i*4+1]*a+255*(1-a),b=d[i*4+2]*a+255*(1-a);lum[i]=.299*r+.587*g+.114*b;}
    const layers=[];
    const blur=(f,n)=>{for(let k=0;k<n;k++)f=boxBlur(f,w,h,1);return f;};
    if(opt.tmode==='bw'){
      let f;
      if(opt.tadapt){
        let m=lum;const rad=Math.max(4,Math.round(Math.max(w,h)/25));m=boxBlur(boxBlur(m,w,h,rad),w,h,rad);
        f=new Float32Array(N);for(let i=0;i<N;i++){const v=.5+(m[i]-(opt.tc||10)-lum[i])/12;f[i]=v<0?0:v>1?1:v;}
      }else f=softMask(lum,N,opt.thr);
      layers.push({F:blur(f,1),color:'#000000'});
    }else if(opt.tmode==='gray'){
      const L=Math.round(opt.levels);
      for(let i=L;i>=1;i--){const thr=255*i/(L+1),g=255*(i-.5)/(L+1);layers.push({F:blur(softMask(lum,N,thr),1),color:rgbHex(g,g,g)});}
    }else{
      const idxs=[];for(let i=0;i<N;i++)if(opaque[i])idxs.push(i);
      if(!idxs.length){if(!prev)toast('ছবিতে কিছু নেই');return;}
      const px=new Float32Array(idxs.length*3);
      idxs.forEach((p,j)=>{px[j*3]=d[p*4];px[j*3+1]=d[p*4+1];px[j*3+2]=d[p*4+2];});
      const {centers,labels}=kmeans(px,Math.round(opt.k));
      const lab=new Int16Array(N).fill(-1);idxs.forEach((p,j)=>{lab[p]=labels[j];});
      const order=centers.map((cc,i)=>i).sort((a,b)=>(.299*centers[b][0]+.587*centers[b][1]+.114*centers[b][2])-(.299*centers[a][0]+.587*centers[a][1]+.114*centers[a][2]));
      const rank=new Int16Array(centers.length);order.forEach((ci,r)=>{rank[ci]=r;});
      order.forEach((ci,r)=>{
        const cc=centers[ci];
        if(r===0&&opt.ignBg!==false&&.299*cc[0]+.587*cc[1]+.114*cc[2]>225)return;
        const m=new Float32Array(N);for(let p=0;p<N;p++)m[p]=(lab[p]>=0&&rank[lab[p]]>=r)?1:0;
        layers.push({F:blur(m,2),color:rgbHex(cc[0],cc[1],cc[2])});
      });
    }
    const kx=s.w/w,ky=s.h/h,map=p=>[s.x+p[0]*kx,s.y+p[1]*ky];
    window.__fitCornerRad=(opt.tcorner||55)*Math.PI/180;
    const em=(opt.tfit||1)/.4;
    const news=[];let totalNodes=0;
    layers.forEach((L,li)=>{
      const subs=[];
      fieldToLoops(L.F,w,h).forEach(loop=>{
        if(loopArea(loop)<opt.speckle)return;
        let pts=loop;
        let nodes=null;
        try{nodes=fitLoop(pts,1,em);}catch(e){}
        if(!nodes||nodes.length<2){const sp=simplifyClosed(loop,opt.simp*.6);if(sp.length<3)return;nodes=smoothNodes(sp,true,opt.smooth/6,60);}
        nodes.forEach(n=>{const a=map([n.x,n.y]),i=map([n.ix,n.iy]),o=map([n.ox,n.oy]);n.x=a[0];n.y=a[1];n.ix=i[0];n.iy=i[1];n.ox=o[0];n.oy=o[1];});
        subs.push({nodes,closed:true});
      });
      if(!subs.length)return;
      if(s.m)subs.forEach(sp=>xfNodes(sp.nodes,s.m));
      const ns=base('path',{nodes:subs[0].nodes,closed:true,more:subs.slice(1)});
      if(!ns.more.length)delete ns.more;
      totalNodes+=subs.reduce((a,q)=>a+q.nodes.length,0);
      Object.assign(ns,{fill:L.color,fillOn:true,grad:false,sw:0,name:'Trace '+(li+1)+' #'+ns.id});
      news.push(ns);
    });
    window.__fitCornerRad=null;
    if(prev){return {s,news,totalNodes};}
    if(!news.length){toast('Trace-এ কিছু পাওয়া যায়নি — Threshold/Noise বদলান');return;}
    const g=doc.gnext++;news.forEach(n=>{n.gid=g;});
    const i=doc.shapes.indexOf(s);
    doc.shapes.splice(i+1,0,...news);
    if(opt.delImg)doc.shapes.splice(i,1);
    selIds=news.map(n=>n.id);commit();fullRender();
    toast(news.length+' লেয়ার, '+totalNodes+' পয়েন্ট',2800);
  }catch(err){window.__fitCornerRad=null;toast('Trace ব্যর্থ: '+(err&&err.message||err),3500);}
};
})();

;
/* ==== pro27.js ==== */
/* pro27: Background Remove v2 — AI (RMBG-1.4, অনলাইন) • স্মার্ট GrabCut+Matting (অফলাইন) • রঙ-ভিত্তিক */
(function(){
Object.assign(opt,{bgMode:'ai',bgEdge:0,bgHoles:true});
/* ---------- UI ---------- */
window.bodyBg=function(){
  const s=getSel();
  if(!s||s.type!=='image')return `<div class="muted full">আগে একটি ছবি সিলেক্ট করুন।</div>`;
  const M=(k,l)=>`<button class="btn sm${opt.bgMode===k?' pri':''}" data-a="bgm-${k}" style="flex:1">${l}</button>`;
  const hint={ai:'🤖 AI মডেল (RMBG) ইন্টারনেট থেকে প্রথমবার ~৪০MB নামায়, তারপর নিখুঁত কাটে। ব্যর্থ হলে স্মার্ট মোডে চলে যায়।',
    smart:'✂ অফলাইন স্মার্ট: ছবির কিনারা থেকে ব্যাকগ্রাউন্ডের রঙ শিখে বিষয়বস্তু আলাদা করে ও চুলের মতো কিনারা নরম করে।',
    color:'🎨 সাধারণ রঙ-ভিত্তিক: একরঙা ব্যাকগ্রাউন্ডে সবচেয়ে ভালো।'}[opt.bgMode];
  let h=`<div class="full" style="display:flex;gap:6px">${M('ai','🤖 AI')}${M('smart','✂ স্মার্ট')}${M('color','🎨 রঙ')}</div><div class="muted full">${hint}</div>`;
  if(opt.bgMode==='ai'){
    const O=(v,l)=>`<option value="${v}" ${+opt.aiSize===v?'selected':''}>${l}</option>`;
    h+=`<div class="row full"><label>গতি / মান</label><select data-o="aiSize">${O(384,'⚡⚡ অতি দ্রুত (~২-৪s)')}${O(512,'⚡ দ্রুত (~৪-৮s)')}${O(768,'⚖ ভালো মান (~১০-১৫s)')}${O(1024,'🎯 সেরা (ধীর)')}</select></div>${ochk('GPU চেষ্টা করুন (পরীক্ষামূলক)','aiGpu')}<div class="acts full">${btn('ai-pre','⬇ মডেল আগে নামিয়ে রাখুন')}</div>`;
  }
  if(opt.bgMode==='color'){
    const key=opt.bgKey?`rgb(${opt.bgKey.join(',')})`:'transparent';
    h+=`<div class="row"><span class="keyswatch" style="background:${key}"></span><label>${opt.bgKey?'বাছাই করা রঙ':'Auto (কিনারা)'}</label></div>
     <div class="acts">${btn('bg-pick',opt.bgPick?'ছবিতে ট্যাপ করুন…':'🎯 রঙ বাছুন',opt.bgPick?'on':'')}${btn('bg-auto','Auto')}</div>`+orng('Tolerance','bgTol',1,150,1)+ochk('ভেতরেও একই রঙ মুছুন','bgAll');
  }
  h+=orng('কিনারা নরম (Feather)','bgFeather',0,8,1)+orng('কিনারা ছোট/বড় (−/+)','bgEdge',-6,6,1);
  if(opt.bgMode==='smart')h+=ochk('ভেতরের ফাঁক ভরাট করুন','bgHoles');
  return h+`<div class="acts full">${btn('bg-go','Background সরান','pri')}</div>`;
};
document.getElementById('props').addEventListener('click',async e=>{
  const b0=e.target.closest('[data-a="ai-pre"]');
  if(b0){e.stopPropagation();toast('AI মডেল নামানো শুরু…',2500);try{await startWorker();toast('✓ AI মডেল প্রস্তুত — এখন ছবি কাটুন',3000);}catch(err){toast('মডেল নামেনি: '+String(err&&err.message||err).slice(0,80)+' — Chrome-এ ফাইল খুলে চেষ্টা করুন',6000);}return;}
  const b=e.target.closest('[data-a]');if(!b||!b.dataset.a.startsWith('bgm-'))return;
  e.stopPropagation();opt.bgMode=b.dataset.a.slice(4);renderProps();
},true);

/* ---------- ইউটিলিটি ---------- */
const clamp01=v=>v<0?0:v>1?1:v;
function work(img,maxS){
  const sc=Math.min(1,maxS/Math.max(img.width,img.height));
  const w=Math.max(8,Math.round(img.width*sc)),h=Math.max(8,Math.round(img.height*sc));
  const c=document.createElement('canvas');c.width=w;c.height=h;
  const x=c.getContext('2d',{willReadFrequently:true});x.imageSmoothingQuality='high';x.drawImage(img,0,0,w,h);
  return {w,h,d:x.getImageData(0,0,w,h).data};
}
function km(px,k,iters){ // px: Float32 RGB triplets → কেন্দ্র তালিকা
  const n=px.length/3;if(!n)return [[128,128,128]];
  const C=[];let i0=Math.floor(Math.random()*0)||0;C.push([px[0],px[1],px[2]]);
  for(let c=1;c<k;c++){let best=-1,bd=-1;for(let t=0;t<Math.min(n,400);t++){const i=Math.floor(t*n/Math.min(n,400));let md=1e18;for(const q of C){const dd=(px[i*3]-q[0])**2+(px[i*3+1]-q[1])**2+(px[i*3+2]-q[2])**2;if(dd<md)md=dd;}if(md>bd){bd=md;best=i;}}C.push([px[best*3],px[best*3+1],px[best*3+2]]);}
  for(let it=0;it<(iters||6);it++){
    const S=C.map(()=>[0,0,0,0]);
    for(let i=0;i<n;i++){let b=0,bd=1e18;for(let c=0;c<C.length;c++){const q=C[c],dd=(px[i*3]-q[0])**2+(px[i*3+1]-q[1])**2+(px[i*3+2]-q[2])**2;if(dd<bd){bd=dd;b=c;}}const s=S[b];s[0]+=px[i*3];s[1]+=px[i*3+1];s[2]+=px[i*3+2];s[3]++;}
    S.forEach((s,c)=>{if(s[3])C[c]=[s[0]/s[3],s[1]/s[3],s[2]/s[3]];});
  }
  return C;
}
const dmin=(C,r,g,b)=>{let m=1e18;for(let i=0;i<C.length;i++){const q=C[i],d=(r-q[0])**2+(g-q[1])**2+(b-q[2])**2;if(d<m)m=d;}return m;};


/* ---------- আসল GrabCut: GMM + গ্রাফ-কাট (Dinic max-flow) ---------- */
function gmmFit(px,K){ // px: Float32 RGB triplets
  const C=km(px,K,5),n=px.length/3,S=C.map(()=>({n:0,m:[0,0,0],q:[0,0,0]}));
  const asg=new Int32Array(n);
  for(let i=0;i<n;i++){let b=0,bd=1e18;for(let c=0;c<C.length;c++){const q=C[c],dd=(px[i*3]-q[0])**2+(px[i*3+1]-q[1])**2+(px[i*3+2]-q[2])**2;if(dd<bd){bd=dd;b=c;}}asg[i]=b;}
  return gmmFrom(px,asg,C.length);
}
function gmmFrom(px,asg,K){
  const n=px.length/3,S=[];for(let k=0;k<K;k++)S.push({n:0,m:[0,0,0],q:[0,0,0]});
  for(let i=0;i<n;i++){const s=S[asg[i]];s.n++;for(let c=0;c<3;c++){s.m[c]+=px[i*3+c];}}
  S.forEach(s=>{if(s.n)for(let c=0;c<3;c++)s.m[c]/=s.n;});
  for(let i=0;i<n;i++){const s=S[asg[i]];for(let c=0;c<3;c++){const d=px[i*3+c]-s.m[c];s.q[c]+=d*d;}}
  const tot=n||1,comps=[];
  S.forEach(s=>{if(s.n<2)return;const v=s.q.map(q=>Math.max(30,q/s.n));
    comps.push({m:s.m,iv:v.map(x=>1/x),c:-Math.log(s.n/tot)+.5*Math.log(v[0]*v[1]*v[2])});});
  if(!comps.length)comps.push({m:[128,128,128],iv:[1/2000,1/2000,1/2000],c:10});
  return comps;
}
function gmmD(G,r,g,b){let m=1e18;for(let i=0;i<G.length;i++){const q=G[i],e=q.c+.5*((r-q.m[0])**2*q.iv[0]+(g-q.m[1])**2*q.iv[1]+(b-q.m[2])**2*q.iv[2]);if(e<m)m=e;}return m;}
function gmmAssign(G,r,g,b){let m=1e18,a=0;for(let i=0;i<G.length;i++){const q=G[i],e=q.c+.5*((r-q.m[0])**2*q.iv[0]+(g-q.m[1])**2*q.iv[1]+(b-q.m[2])**2*q.iv[2]);if(e<m){m=e;a=i;}}return a;}
/* Dinic: nodes 0..N-1 পিক্সেল, S=N, T=N+1 */
function maxflow(N,edges,src,snk){
  // edges: arrays eu,ev,ec,er (ফরওয়ার্ড ও রিভার্স ক্যাপাসিটি)
  const M=edges.u.length,head=new Int32Array(N+2).fill(-1),nxt=new Int32Array(M*2),to=new Int32Array(M*2),cap=new Float32Array(M*2);
  for(let i=0;i<M;i++){const u=edges.u[i],v=edges.v[i];
    to[2*i]=v;cap[2*i]=edges.c[i];nxt[2*i]=head[u];head[u]=2*i;
    to[2*i+1]=u;cap[2*i+1]=edges.r[i];nxt[2*i+1]=head[v];head[v]=2*i+1;}
  const level=new Int32Array(N+2),it=new Int32Array(N+2),q=new Int32Array(N+2);
  const bfs=()=>{level.fill(-1);let qh=0,qt=0;q[qt++]=src;level[src]=0;
    while(qh<qt){const u=q[qh++];for(let e=head[u];e>=0;e=nxt[e]){if(cap[e]>1e-6&&level[to[e]]<0){level[to[e]]=level[u]+1;q[qt++]=to[e];}}}
    return level[snk]>=0;};
  const stackN=new Int32Array(N+3),stackE=new Int32Array(N+3);
  while(bfs()){
    for(let i=0;i<N+2;i++)it[i]=head[i];
    for(;;){ // ইটারেটিভ DFS পাথ খোঁজা
      let sp=0;stackN[0]=src;let found=false;
      while(true){
        const u=stackN[sp];if(u===snk){found=true;break;}
        let adv=false;
        for(;it[u]>=0;it[u]=nxt[it[u]]){const e=it[u],v=to[e];
          if(cap[e]>1e-6&&level[v]===level[u]+1){stackE[sp]=e;stackN[++sp]=v;adv=true;break;}}
        if(!adv){if(sp===0)break;level[u]=-1;sp--;it[stackN[sp]]=nxt[it[stackN[sp]]];}
      }
      if(!found)break;
      let f=1e18;for(let i=0;i<sp;i++)f=Math.min(f,cap[stackE[i]]);
      for(let i=0;i<sp;i++){cap[stackE[i]]-=f;cap[stackE[i]^1]+=f;}
    }
  }
  // S-পাশে পৌঁছানো নোড
  const vis=new Uint8Array(N+2);let qh=0,qt=0;q[qt++]=src;vis[src]=1;
  while(qh<qt){const u=q[qh++];for(let e=head[u];e>=0;e=nxt[e]){if(cap[e]>1e-6&&!vis[to[e]]){vis[to[e]]=1;q[qt++]=to[e];}}}
  return vis;
}
function grabcutGC(W,seeds){
  const {w,h,d}=W,N=w*h;
  const mb=Math.max(2,Math.round(Math.min(w,h)*.03));
  const hardBg=new Uint8Array(N),hardFg=new Uint8Array(N);
  const hasSeeds=!!(seeds&&seeds.w===w&&seeds.h===h&&seeds.a.some(v=>v===1));
  if(hasSeeds){for(let p=0;p<N;p++){if(seeds.a[p]===2)hardBg[p]=1;else if(seeds.a[p]===1)hardFg[p]=1;}}
  else for(let y=0;y<h;y++)for(let x=0;x<w;x++)if(x<mb||y<mb||x>=w-mb||y>=h-mb)hardBg[y*w+x]=1;
  const mk=ps=>{const a=new Float32Array(ps.length*3);ps.forEach((p,j)=>{a[j*3]=d[p*4];a[j*3+1]=d[p*4+1];a[j*3+2]=d[p*4+2];});return a;};
  const sub=(a,m)=>{if(a.length<=m)return a;const s=[],st=a.length/m;for(let i=0;i<m;i++)s.push(a[Math.floor(i*st)]);return s;};
  const unknown=[],bgs=[],fgsd=[];for(let p=0;p<N;p++){if(hardBg[p])bgs.push(p);else{unknown.push(p);if(hardFg[p])fgsd.push(p);}}
  if(hasSeeds&&bgs.length<30){ // ব্যাকগ্রাউন্ড হিন্ট কম: কিনারা ধরে নিই
    for(let y=0;y<h;y++)for(let x=0;x<w;x++){const p=y*w+x;if((x<mb||y<mb||x>=w-mb||y>=h-mb)&&!hardFg[p]&&!hardBg[p]){hardBg[p]=1;bgs.push(p);}}
  }
  let GB=gmmFit(mk(sub(bgs,8000)),Math.min(5,Math.max(1,bgs.length>>3))),GF;
  { // শুরুর আন্দাজ: কিনারার রঙ থেকে দূরের পিক্সেল + কেন্দ্র-ভর
    const db=new Float32Array(N);let s0=0,c0=0;
    for(let p=0;p<N;p++){db[p]=gmmD(GB,d[p*4],d[p*4+1],d[p*4+2]);if(hardBg[p]){s0+=db[p];c0++;}}
    const avg=s0/c0,fgs=[];
    for(let y=0;y<h;y++)for(let x=0;x<w;x++){const p=y*w+x;if(hardBg[p])continue;
      const cd=Math.hypot((x-w/2)/(w/2),(y-h/2)/(h/2));if(db[p]>avg*2.2+6&&cd<.95)fgs.push(p);}
    if(fgs.length<N*.04){fgs.length=0;for(let y=Math.round(h*.25);y<Math.round(h*.75);y++)for(let x=Math.round(w*.25);x<Math.round(w*.75);x++)fgs.push(y*w+x);}
    GF=gmmFit(mk(sub(fgs,8000)),5);
  }
  if(fgsd.length>=20)GF=gmmFit(mk(sub(fgsd,8000)),Math.min(5,Math.max(1,fgsd.length>>3)));
  // n-link ওজন
  const dirs=[[1,0],[0,1],[1,1],[-1,1]];let sd=0,cn=0;
  for(let y=0;y<h-1;y++)for(let x=1;x<w-1;x++){const p=y*w+x;for(const [dx,dy] of dirs){const q=p+dy*w+dx,e=(d[p*4]-d[q*4])**2+(d[p*4+1]-d[q*4+1])**2+(d[p*4+2]-d[q*4+2])**2;sd+=e;cn++;}}
  const beta=1/(2*(sd/cn)+1e-6),gamma=30;
  const nu=[],nv=[],nc=[];
  for(let y=0;y<h;y++)for(let x=0;x<w;x++){const p=y*w+x;
    for(const [dx,dy] of dirs){const xx=x+dx,yy=y+dy;if(xx<0||yy<0||xx>=w||yy>=h)continue;const q=yy*w+xx;
      const e=(d[p*4]-d[q*4])**2+(d[p*4+1]-d[q*4+1])**2+(d[p*4+2]-d[q*4+2])**2;
      const wt=gamma*Math.exp(-beta*e)/(dx&&dy?1.414:1);nu.push(p);nv.push(q);nc.push(wt);}}
  const nN=nu.length,INF=1e6;
  const cxm=w/2,cym=h/2;
  let lab=new Uint8Array(N);
  for(let it=0;it<5;it++){
    const U=nN+N*2,eu=new Int32Array(U),ev=new Int32Array(U),ec=new Float32Array(U),er=new Float32Array(U);
    for(let i=0;i<nN;i++){eu[i]=nu[i];ev[i]=nv[i];ec[i]=nc[i];er[i]=nc[i];}
    for(let p=0;p<N;p++){
      const r=d[p*4],g=d[p*4+1],b=d[p*4+2];
      let dbg,dfg;
      if(hardBg[p]){dbg=0;dfg=INF;}
      else if(hardFg[p]){dbg=INF;dfg=0;}
      else{dbg=gmmD(GB,r,g,b);dfg=gmmD(GF,r,g,b);
        // হালকা কেন্দ্র-পক্ষপাত: কেন্দ্র থেকে দূরে গেলে ব্যাকগ্রাউন্ডের দিকে
        if(!hasSeeds){const x=p%w,y=(p/w)|0,cd=Math.hypot((x-cxm)/cxm,(y-cym)/cym);dbg-=.8*(1-Math.min(1,cd));dfg+=.8*Math.min(1,cd)*.6;}}
      eu[nN+p*2]=N;ev[nN+p*2]=p;ec[nN+p*2]=Math.max(0,dbg);er[nN+p*2]=0;   // S→p : bg হলে কাটা
      eu[nN+p*2+1]=p;ev[nN+p*2+1]=N+1;ec[nN+p*2+1]=Math.max(0,dfg);er[nN+p*2+1]=0; // p→T : fg হলে কাটা
    }
    let cF=0;for(let p=0;p<N;p++)if(ec[nN+p*2+1]<ec[nN+p*2])cF++;
    const vis=maxflow(N,{u:eu,v:ev,c:ec,r:er},N,N+1);
    if(window.__gcdbg)console.log('it',it,'prefFG',cF,'vis',vis.reduce((a,b)=>a+b,0));
    for(let p=0;p<N;p++)lab[p]=(vis[p]&&!hardBg[p])||hardFg[p]?1:0;
    // GMM আপডেট
    const fp=[],bp=[];for(let p=0;p<N;p++)(lab[p]?fp:bp).push(p);
    if(fp.length<40||bp.length<40)break;
    const fs=sub(fp,9000),bs=sub(bp,9000),fa=new Int32Array(fs.length),ba=new Int32Array(bs.length);
    fs.forEach((p,j)=>{fa[j]=gmmAssign(GF,d[p*4],d[p*4+1],d[p*4+2]);});bs.forEach((p,j)=>{ba[j]=gmmAssign(GB,d[p*4],d[p*4+1],d[p*4+2]);});
    GF=gmmFrom(mk(fs),fa,GF.length);GB=gmmFrom(mk(bs),ba,GB.length);
  }
  return {lab,sureBg:hardBg,hasSeeds};
}

/* ---------- GrabCut-লাইট (পুরনো, ফলব্যাক) ---------- */
function grabcut(W){
  const {w,h,d}=W,N=w*h;
  const mb=Math.max(2,Math.round(Math.min(w,h)*.03));
  const sureBg=new Uint8Array(N),inner=new Uint8Array(N);
  const x0=Math.round(w*.18),x1=Math.round(w*.82),y0=Math.round(h*.18),y1=Math.round(h*.82);
  for(let y=0;y<h;y++)for(let x=0;x<w;x++){const p=y*w+x;
    if(x<mb||y<mb||x>=w-mb||y>=h-mb)sureBg[p]=1;
    if(x>=x0&&x<x1&&y>=y0&&y<y1)inner[p]=1;}
  // প্রাথমিক বিগ্রাউন্ড মডেল = কিনারা (বড় ব্যান্ড)
  const bandPx=[];for(let p=0;p<N;p++)if(sureBg[p])bandPx.push(p);
  const mk=(ps)=>{const a=new Float32Array(ps.length*3);ps.forEach((p,j)=>{a[j*3]=d[p*4];a[j*3+1]=d[p*4+1];a[j*3+2]=d[p*4+2];});return a;};
  let BG=km(mk(bandPx),6),FG=null;
  // প্রাথমিক: যে ইনার পিক্সেল ব্যাকগ্রাউন্ড মডেল থেকে অনেক দূরে = সম্ভাব্য FG
  let lab=new Uint8Array(N);
  const dbg0=new Float32Array(N);let sum=0,cnt=0;
  for(let p=0;p<N;p++){dbg0[p]=dmin(BG,d[p*4],d[p*4+1],d[p*4+2]);if(sureBg[p]){sum+=dbg0[p];cnt++;}}
  const thr0=Math.max(300,(sum/cnt)*5+200);
  for(let p=0;p<N;p++)lab[p]=(!sureBg[p]&&dbg0[p]>thr0)?1:0;
  // কেন্দ্রের কাছাকাছি সংযুক্ত অংশ রাখি
  lab=keepCenter(lab,w,h);
  const ITER=5;
  for(let it=0;it<ITER;it++){
    const fgPx=[],bgPx=[];for(let p=0;p<N;p++){if(lab[p]&&!sureBg[p])fgPx.push(p);else if(!lab[p])bgPx.push(p);}
    if(fgPx.length<30){break;}
    const sub=(a,m)=>{if(a.length<=m)return a;const s=[];const st=a.length/m;for(let i=0;i<m;i++)s.push(a[Math.floor(i*st)]);return s;};
    FG=km(mk(sub(fgPx,6000)),6);BG=km(mk(sub(bgPx,8000)),6);
    // ইউনারি এনার্জি
    const E=new Float32Array(N);
    for(let p=0;p<N;p++){const r=d[p*4],g=d[p*4+1],b=d[p*4+2];E[p]=Math.sqrt(dmin(BG,r,g,b))-Math.sqrt(dmin(FG,r,g,b));} // >0 ⇒ FG
    // এজ-সচেতন মসৃণকরণ (ICM): রঙ-সদৃশ প্রতিবেশীর ভোট
    let S=E;
    for(let k=0;k<4;k++){
      const T=new Float32Array(N);
      for(let y=1;y<h-1;y++)for(let x=1;x<w-1;x++){const p=y*w+x;let s=S[p]*1.5,wt=1.5;
        for(let dy=-1;dy<=1;dy++)for(let dx=-1;dx<=1;dx++){if(!dx&&!dy)continue;const q=p+dy*w+dx;
          const dr=d[p*4]-d[q*4],dg=d[p*4+1]-d[q*4+1],db=d[p*4+2]-d[q*4+2];const ww=Math.exp(-(dr*dr+dg*dg+db*db)/1800);s+=S[q]*ww;wt+=ww;}
        T[p]=s/wt;}
      S=T;
    }
    const nl=new Uint8Array(N);for(let p=0;p<N;p++)nl[p]=(!sureBg[p]&&S[p]>0)?1:0;
    lab=keepCenter(nl,w,h);
  }
  return {lab,sureBg,FG,BG};
}
function keepCenter(lab,w,h,frac){ // বড় সংযুক্ত FG অংশ(গুলো) রাখে — যেগুলো কেন্দ্রের বা সবচেয়ে বড়
  const N=w*h,comp=new Int32Array(N).fill(-1),sizes=[],touch=[];
  let c=0;const st=[];
  for(let s=0;s<N;s++){if(!lab[s]||comp[s]>=0)continue;
    let size=0,cen=0;st.push(s);comp[s]=c;
    while(st.length){const p=st.pop();size++;const x=p%w,y=(p/w)|0;
      if(Math.abs(x-w/2)<w*.25&&Math.abs(y-h/2)<h*.25)cen++;
      if(x>0&&lab[p-1]&&comp[p-1]<0){comp[p-1]=c;st.push(p-1);}
      if(x<w-1&&lab[p+1]&&comp[p+1]<0){comp[p+1]=c;st.push(p+1);}
      if(y>0&&lab[p-w]&&comp[p-w]<0){comp[p-w]=c;st.push(p-w);}
      if(y<h-1&&lab[p+w]&&comp[p+w]<0){comp[p+w]=c;st.push(p+w);}}
    sizes.push(size);touch.push(cen);c++;}
  if(!c)return lab;
  const maxS=Math.max(...sizes);const keep=sizes.map((s,i)=>s>=maxS*(frac||.15));
  const out=new Uint8Array(N);for(let p=0;p<N;p++)if(comp[p]>=0&&keep[comp[p]])out[p]=1;return out;
}
function fillHoles(lab,w,h){
  const N=w*h,bg=new Uint8Array(N),st=[];
  const push=(x,y)=>{const p=y*w+x;if(!lab[p]&&!bg[p]){bg[p]=1;st.push(p);}};
  for(let x=0;x<w;x++){push(x,0);push(x,h-1);}for(let y=0;y<h;y++){push(0,y);push(w-1,y);}
  while(st.length){const p=st.pop(),x=p%w,y=(p/w)|0;if(x>0)push(x-1,y);if(x<w-1)push(x+1,y);if(y>0)push(x,y-1);if(y<h-1)push(x,y+1);}
  const o=lab.slice();for(let p=0;p<N;p++)if(!lab[p]&&!bg[p])o[p]=1;return o;
}
/* মোর্ফোলজি ±r (বর্গ, ব্লার দিয়ে) */
function grow(lab,w,h,r){
  if(!r)return lab;let f=new Float32Array(lab.length);for(let i=0;i<lab.length;i++)f[i]=lab[i];
  const a=Math.abs(r);for(let k=0;k<a;k++){f=boxBlur(f,w,h,1);for(let i=0;i<f.length;i++)f[i]=r>0?(f[i]>0.01?1:0):(f[i]>.99?1:0);}
  const o=new Uint8Array(lab.length);for(let i=0;i<o.length;i++)o[i]=f[i]>.5?1:0;return o;
}
/* ম্যাটিং: ব্যান্ডে আলফা = রঙের অনুপাত (F̄,B̄ স্থানীয় গড় থেকে) */
function matte(W,lab,band,sureBg){
  const {w,h,d}=W,N=w*h;
  const fg=new Uint8Array(N),bg=new Uint8Array(N);
  const inner=grow(lab,w,h,-band),outer=grow(lab,w,h,band);
  for(let p=0;p<N;p++){fg[p]=inner[p];bg[p]=outer[p]?0:1;}
  const R=Math.max(3,band*2+2);
  const ch=q=>{const a=new Float32Array(N);for(let p=0;p<N;p++)a[p]=d[p*4+q]*fg[p];return boxBlur(boxBlur(a,w,h,R),w,h,R);};
  const chB=q=>{const a=new Float32Array(N);for(let p=0;p<N;p++)a[p]=d[p*4+q]*bg[p];return boxBlur(boxBlur(a,w,h,R),w,h,R);};
  const fw=new Float32Array(N),bw=new Float32Array(N);for(let p=0;p<N;p++){fw[p]=fg[p];bw[p]=bg[p];}
  const FW=boxBlur(boxBlur(fw,w,h,R),w,h,R),BW=boxBlur(boxBlur(bw,w,h,R),w,h,R);
  const F=[ch(0),ch(1),ch(2)],B=[chB(0),chB(1),chB(2)];
  const A=new Float32Array(N);
  for(let p=0;p<N;p++){
    if(fg[p]){A[p]=1;continue;}if(bg[p]){A[p]=0;continue;}
    if(FW[p]<1e-3||BW[p]<1e-3){A[p]=lab[p]?1:0;continue;}
    const f=[F[0][p]/FW[p],F[1][p]/FW[p],F[2][p]/FW[p]],b=[B[0][p]/BW[p],B[1][p]/BW[p],B[2][p]/BW[p]];
    const vx=f[0]-b[0],vy=f[1]-b[1],vz=f[2]-b[2],vv=vx*vx+vy*vy+vz*vz;
    if(vv<150){A[p]=lab[p]?1:0;continue;}
    const a=clamp01(((d[p*4]-b[0])*vx+(d[p*4+1]-b[1])*vy+(d[p*4+2]-b[2])*vz)/vv);
    A[p]=a<.06?0:a>.94?1:a;
  }
  return A;
}
async function smartAlpha(img,seeds){
  let W=work(img,seeds?Math.max(seeds.w,seeds.h):Math.round(opt.bgWork||190));
  let gc;try{gc=grabcutGC(W,seeds);}catch(e){console.warn('gc',e);W=work(img,560);gc=grabcut(W);}
  let lab=gc.hasSeeds?gc.lab:keepCenter(gc.lab,W.w,W.h);
  if(opt.bgHoles!==false)lab=fillHoles(lab,W.w,W.h);
  if(lab.reduce((a,b)=>a+b,0)<W.w*W.h*.005)throw new Error('বিষয়বস্তু শনাক্ত হয়নি');
  // উচ্চ রেজোলিউশনে কিনারা মার্জিত করা: লেবেল বাইলিনিয়ার আপস্কেল + ম্যাটিং
  const H=work(img,Math.max(W.w,Math.min(640,Math.max(img.width,img.height))));
  const hl=new Uint8Array(H.w*H.h),sx=(W.w-1)/Math.max(1,H.w-1),sy=(W.h-1)/Math.max(1,H.h-1);
  for(let y=0;y<H.h;y++){const fy=y*sy,y0=Math.floor(fy),y1=Math.min(W.h-1,y0+1),ty=fy-y0;
    for(let x=0;x<H.w;x++){const fx=x*sx,x0=Math.floor(fx),x1=Math.min(W.w-1,x0+1),tx=fx-x0;
      const v=(lab[y0*W.w+x0]*(1-tx)+lab[y0*W.w+x1]*tx)*(1-ty)+(lab[y1*W.w+x0]*(1-tx)+lab[y1*W.w+x1]*tx)*ty;hl[y*H.w+x]=v>.5?1:0;}}
  let L2=grow(hl,H.w,H.h,Math.round(opt.bgEdge||0));
  const A=matte(H,L2,Math.max(2,Math.round(Math.max(H.w,H.h)/150)),null);
  return {A,w:H.w,h:H.h};
}
/* গাইডেড ফিল্টার: AI মাস্কের কিনারা আসল ছবির কিনারায় বসায় (চুল/ঝালর মসৃণ হয়) */
function guided(A,w,h,gray,r,eps){
  const N=w*h,mean=f=>boxBlur(f,w,h,r);
  const mI=mean(gray),mP=mean(A);
  const II=new Float32Array(N),IP=new Float32Array(N);
  for(let i=0;i<N;i++){II[i]=gray[i]*gray[i];IP[i]=gray[i]*A[i];}
  const mII=mean(II),mIP=mean(IP),a=new Float32Array(N),b=new Float32Array(N);
  for(let i=0;i<N;i++){const v=mII[i]-mI[i]*mI[i],c=mIP[i]-mI[i]*mP[i];a[i]=c/(v+eps);b[i]=mP[i]-a[i]*mI[i];}
  const ma=mean(a),mb=mean(b),o=new Float32Array(N);
  for(let i=0;i<N;i++)o[i]=clamp01(ma[i]*gray[i]+mb[i]);
  return o;
}
function refineAlpha(img,rawA,rw,rh){
  const W=work(img,1000),N=W.w*W.h,d=W.d;
  // মাস্ককে কাজের রেজোলিউশনে (বাইলিনিয়ার)
  const A=new Float32Array(N),sx=(rw-1)/Math.max(1,W.w-1),sy=(rh-1)/Math.max(1,W.h-1);
  for(let y=0;y<W.h;y++){const fy=y*sy,y0=Math.floor(fy),y1=Math.min(rh-1,y0+1),ty=fy-y0;
    for(let x=0;x<W.w;x++){const fx=x*sx,x0=Math.floor(fx),x1=Math.min(rw-1,x0+1),tx=fx-x0;
      A[y*W.w+x]=(rawA[y0*rw+x0]*(1-tx)+rawA[y0*rw+x1]*tx)*(1-ty)+(rawA[y1*rw+x0]*(1-tx)+rawA[y1*rw+x1]*tx)*ty;}}
  const gray=new Float32Array(N);for(let i=0;i<N;i++)gray[i]=(.299*d[i*4]+.587*d[i*4+1]+.114*d[i*4+2])/255;
  const r=Math.max(3,Math.round(Math.max(W.w,W.h)/260));
  let G=guided(A,W.w,W.h,gray,r,1e-3);
  // নিশ্চিত অংশ অক্ষত রাখা, শুধু কিনারার ব্যান্ডে ফিল্টার বসানো
  for(let i=0;i<N;i++){const v=A[i];if(v>.97)G[i]=1;else if(v<.03)G[i]=0;else G[i]=clamp01(.7*v+.3*G[i]);}
  // হালকা কনট্রাস্ট: আধা-স্বচ্ছ ধোঁয়া কমানো
  for(let i=0;i<N;i++){const g=G[i];G[i]=g<.08?0:g>.92?1:g;}
  return {A:G,w:W.w,h:W.h};
}
/* ---------- AI (RMBG-1.4) — ব্যাকগ্রাউন্ড থ্রেডে (অ্যাপ হ্যাং হয় না) ---------- */
const AISRC=window.__illustraAISrc||['https://cdn.jsdelivr.net/npm/@huggingface/transformers@3.5.1/+esm','https://esm.sh/@huggingface/transformers@3.5.1'];
Object.assign(opt,{aiModel:'modnet',rmSize:384,aiSize:512,aiGpu:false});
const MID='briaai/RMBG-1.4';
const WCODE=`
let T=null,model=null,procs={},dev='wasm',LP=null;
let MID=${JSON.stringify(MID)},CUSTOM=true;
self.onmessage=async e=>{const m=e.data;
 try{
  if(m.type==='load'){
    MID=m.mid;CUSTOM=!!m.custom;
    let last=null;
    for(const u of m.srcs){try{T=await import(u);break;}catch(er){last=er;}}
    if(!T)throw new Error('লাইব্রেরি লোড হয়নি ('+String(last&&last.message||last).slice(0,60)+')');
    T.env.allowLocalModels=false;
    let lt=0;const pc=p=>{if(p&&p.status==='progress'&&p.progress!=null&&Date.now()-lt>700){lt=Date.now();self.postMessage({type:'progress',v:Math.round(p.progress)});}};
    const tries=m.gpu?[{dtype:'fp32',device:'webgpu'},{dtype:'fp32',device:'wasm'}]:[{dtype:'fp32',device:'wasm'}];
    let er2=null;
    LP=pc;for(const t of tries){try{dev=t.device;model=await T.AutoModel.from_pretrained(MID,Object.assign(CUSTOM?{config:{model_type:'custom'},progress_callback:pc}:{progress_callback:pc},t));er2=null;break;}catch(er){er2=er;}}
    if(!model)throw er2||new Error('মডেল লোড হয়নি');
    self.postMessage({type:'loaded'});
  }else if(m.type==='run'){
    const s=m.size;
    if(!procs[s])procs[s]=await (CUSTOM?T.AutoProcessor.from_pretrained(MID,{config:{do_normalize:true,do_pad:false,do_rescale:true,do_resize:true,image_mean:[.5,.5,.5],feature_extractor_type:'ImageFeatureExtractor',image_std:[1,1,1],resample:2,rescale_factor:.00392156862745098,size:{width:s,height:s}}}):T.AutoProcessor.from_pretrained(MID));
    const image=new T.RawImage(new Uint8ClampedArray(m.data),s,s,4).rgb();
    const {pixel_values}=await procs[s](image);
    let output;
    try{({output}=await model({input:pixel_values}));}
    catch(er){if(dev!=='webgpu')throw er;dev='wasm';model=await T.AutoModel.from_pretrained(MID,Object.assign(CUSTOM?{config:{model_type:'custom'}}:{},{dtype:'fp32',device:'wasm'}));({output}=await model({input:pixel_values}));}
    const mask=T.RawImage.fromTensor(output[0].mul(255).to('uint8'));
    const d=new Uint8Array(mask.data);
    self.postMessage({type:'result',id:m.id,w:mask.width,h:mask.height,data:d.buffer},[d.buffer]);
  }
 }catch(err){self.postMessage({type:'error',id:m.id,msg:String(err&&err.message||err).slice(0,160)});}
};`;
let wk=null,wkP=null,pend=new Map(),wid=0;
let wkM=null;
function curModel(){return opt.aiModel==='rmbg'?{mid:MID,custom:true}:{mid:'Xenova/modnet',custom:false};}
function startWorker(){
  const cm=curModel();
  if(wkP&&wkM===cm.mid)return wkP;
  if(wk){try{wk.terminate();}catch(_){}wk=null;wkP=null;}
  wkM=cm.mid;
  wkP=new Promise((res,rej)=>{
    let w;try{w=new Worker(URL.createObjectURL(new Blob([WCODE],{type:'text/javascript'})));}catch(e){const er=new Error('worker: '+e.message);er.fallback=true;return rej(er);}
    wk=w;
    w.onmessage=e=>{const m=e.data;
      if(m.type==='progress'){window.__aiPh='⬇ মডেল নামছে '+m.v+'% (একবারই)';toast(window.__aiPh,1200);}
      else if(m.type==='loaded'){window.__aiPh='';try{localStorage.setItem('illustra-ai-ready','1');}catch(_){}res(w);}
      else if(m.type==='result'){const p=pend.get(m.id);if(p){pend.delete(m.id);p.res(m);}}
      else if(m.type==='error'){const p=pend.get(m.id);if(p){pend.delete(m.id);p.rej(new Error(m.msg));}else rej(new Error(m.msg));}};
    w.onerror=ev=>{const er=new Error('worker: '+(ev.message||'চালু হয়নি'));er.fallback=true;rej(er);pend.forEach(p=>p.rej(er));pend.clear();};
    w.postMessage({type:'load',srcs:AISRC,gpu:cm.custom,mid:cm.mid,custom:cm.custom});
  }).catch(e=>{wkP=null;if(wk){try{wk.terminate();}catch(_){}wk=null;}throw e;});
  return wkP;
}
async function workerAlpha(img,size){
  const w=await startWorker();
  const cv=document.createElement('canvas');cv.width=size;cv.height=size;const cx=cv.getContext('2d',{willReadFrequently:true});
  cx.drawImage(img,0,0,size,size);
  const buf=cx.getImageData(0,0,size,size).data.buffer;
  const id=++wid;
  const r=await new Promise((res,rej)=>{pend.set(id,{res,rej});w.postMessage({type:'run',id,size,data:buf},[buf]);});
  const A=new Float32Array(r.w*r.h),u=new Uint8Array(r.data);for(let i=0;i<A.length;i++)A[i]=u[i]/255;
  return {A,w:r.w,h:r.h};
}
/* ফলব্যাক: মূল থ্রেডে (ধীর, হ্যাং করতে পারে) */
let aiP=null;
async function loadAI(){
  if(aiP)return aiP;
  aiP=(async()=>{
    let T=null,last=null;for(const u of AISRC){try{T=await import(u);break;}catch(e){last=e;}}
    if(!T)throw new Error('লাইব্রেরি লোড হয়নি');
    T.env.allowLocalModels=false;let lt=0;
    const progress_callback=p=>{if(p&&p.status==='progress'&&p.progress!=null&&Date.now()-lt>700){lt=Date.now();toast('AI মডেল নামছে… '+Math.round(p.progress)+'%',1200);}};
    const model=await T.AutoModel.from_pretrained(MID,{config:{model_type:'custom'},dtype:'fp32',device:'wasm',progress_callback});
    return {T,model,procs:{}};
  })().catch(e=>{aiP=null;throw e;});
  return aiP;
}
async function mainAlpha(img,size){
  const S=await loadAI(),T=S.T;
  if(!S.procs[size])S.procs[size]=await T.AutoProcessor.from_pretrained(MID,{config:{do_normalize:true,do_pad:false,do_rescale:true,do_resize:true,image_mean:[.5,.5,.5],feature_extractor_type:'ImageFeatureExtractor',image_std:[1,1,1],resample:2,rescale_factor:.00392156862745098,size:{width:size,height:size}}});
  const cv=document.createElement('canvas');cv.width=size;cv.height=size;cv.getContext('2d').drawImage(img,0,0,size,size);
  const image=await T.RawImage.fromURL(cv.toDataURL('image/png'));
  const {pixel_values}=await S.procs[size](image);
  const {output}=await S.model({input:pixel_values});
  const mask=T.RawImage.fromTensor(output[0].mul(255).to('uint8'));
  const A=new Float32Array(mask.width*mask.height);for(let i=0;i<A.length;i++)A[i]=mask.data[i]/255;
  return {A,w:mask.width,h:mask.height};
}
/* MODNet-এর টুকরো/ফাঁক পরিষ্কার */
function cleanAlpha(R){
  const {A,w,h}=R,N=w*h,lab=new Uint8Array(N);for(let i=0;i<N;i++)lab[i]=A[i]>.5?1:0;
  let k=keepCenter(lab,w,h,.04);
  const near=grow(k,w,h,3),fl=fillHoles(k,w,h),O=new Float32Array(N);
  for(let i=0;i<N;i++){let a=near[i]?A[i]:0;if(fl[i]&&!k[i]&&near[i])a=Math.max(a,1);O[i]=a<.1?0:a>.9?1:a;}
  return {A:O,w,h};
}
async function aiAlpha(url,img){
  const size=Math.round(opt.aiModel==='rmbg'?(opt.rmSize||384):768);
  if(window.__illustraAIRunner){const r=await window.__illustraAIRunner(url,img);return refineAlpha(img,r.A,r.w,r.h);}
  let r;
  try{r=await workerAlpha(img,size);}
  catch(e){
    if(e&&e.fallback&&opt.aiModel==='rmbg'){toast('ব্যাকগ্রাউন্ড থ্রেড চালু হয়নি — সাধারণ মোডে চলছে (ধীর হতে পারে)',3500);await tick();r=await mainAlpha(img,size);}
    else throw e;
  }
  const R=refineAlpha(img,r.A,r.w,r.h);
  return opt.aiModel==='rmbg'?R:cleanAlpha(R);
}
window.__illustraAI={load:()=>startWorker(),ready:()=>!!wk};
function prewarm(){try{if(localStorage.getItem('illustra-ai-ready')&&!wkP&&opt.bgMode==='ai')startWorker().catch(()=>{});}catch(e){}}
document.getElementById('props').addEventListener('click',e=>{if(e.target.closest('[data-a="bgm-ai"]'))setTimeout(prewarm,50);});
setTimeout(()=>{if(opt.bgMode==='ai')prewarm();},1500);
/* আলফা ম্যাপ (যেকোনো রেজোলিউশনের) → ছবির উপর প্রয়োগ (বাইলিনিয়ার) */
function applyAlpha(img,al,feather,edge){
  const w=img.width,h=img.height;
  const c=document.createElement('canvas');c.width=w;c.height=h;
  const cx=c.getContext('2d',{willReadFrequently:true});cx.drawImage(img,0,0);
  const id=cx.getImageData(0,0,w,h),d=id.data;
  let a=new Float32Array(w*h);
  const sx=(al.w-1)/Math.max(1,w-1),sy=(al.h-1)/Math.max(1,h-1);
  for(let y=0;y<h;y++){const fy=y*sy,y0=Math.floor(fy),y1=Math.min(al.h-1,y0+1),ty=fy-y0;
    for(let x=0;x<w;x++){const fx=x*sx,x0=Math.floor(fx),x1=Math.min(al.w-1,x0+1),tx=fx-x0;
      a[y*w+x]=(al.A[y0*al.w+x0]*(1-tx)+al.A[y0*al.w+x1]*tx)*(1-ty)+(al.A[y1*al.w+x0]*(1-tx)+al.A[y1*al.w+x1]*tx)*ty;}}
  const sc=w/al.w;
  if(edge){ // কিনারা ছোট/বড়: আলফা থ্রেশোল্ড সরিয়ে
    const t=.5+(-edge)*.07;for(let i=0;i<a.length;i++)a[i]=clamp01((a[i]-t)/(1-t)*1+(t>.5?0:0));
    if(edge>0)for(let i=0;i<a.length;i++)a[i]=clamp01(a[i]*(1+edge*.35));
  }
  if(feather>0)a=boxBlur(a,w,h,Math.max(1,Math.round(feather*Math.max(1,sc*.5))));
  // কিনারার রঙ-ধোয়া (decontaminate): আধা-স্বচ্ছ পিক্সেলে পুরনো ব্যাকগ্রাউন্ডের রঙ সরিয়ে কাছের বিষয়ের রঙ বসানো
  if(w*h<=3.5e6){
    const N=w*h,hard=new Float32Array(N);for(let p=0;p<N;p++)hard[p]=a[p]>.97?1:0;
    const R=Math.max(2,Math.round(Math.max(w,h)/300)),HW=boxBlur(boxBlur(hard,w,h,R),w,h,R);
    for(let q=0;q<3;q++){const ch=new Float32Array(N);for(let p=0;p<N;p++)ch[p]=d[p*4+q]*hard[p];const B=boxBlur(boxBlur(ch,w,h,R),w,h,R);
      for(let p=0;p<N;p++){const v=a[p];if(v>.02&&v<=.97&&HW[p]>.02)d[p*4+q]=B[p]/HW[p];}}
  }
  let n=0;
  for(let p=0;p<w*h;p++){const v=clamp01(a[p]);if(v<.5)n++;d[p*4+3]=Math.round(d[p*4+3]*v);}
  cx.putImageData(id,0,0);
  return {canvas:c,removedFrac:n/(w*h)};
}
const old=window.removeBgSelected;
window.removeBgSelected=async function(){
  if(opt.bgMode==='color'||!opt.bgMode)return old();
  const s=selImage();if(!s)return;
  await tick();
  try{
    const url=assets[s.aid],img=await loadImage(url);
    let al=null,used=opt.bgMode;
    if(opt.bgMode==='ai'){
      const t0=Date.now();toast('🤖 AI ব্যাকগ্রাউন্ড সরাচ্ছে…',1500);const iv=setInterval(()=>toast((window.__aiPh||'🤖 AI কাটছে…')+' · '+Math.round((Date.now()-t0)/1000)+'s',1100),1000);
      try{al=await aiAlpha(url,img);clearInterval(iv);}
      catch(e){clearInterval(iv);console.warn('AI',e);toast('❌ AI চালু হয়নি: '+String(e&&e.message||e).slice(0,110)+' — ইন্টারনেট ও Chrome-এ ফাইল খুলে আবার চেষ্টা করুন',10000);return;}
    }
    if(!al){toast('✂ স্মার্ট মোডে সরানো হচ্ছে…',2500);await tick();al=await smartAlpha(img);}
    toast('কিনারা মসৃণ হচ্ছে…',1200);await tick();
    const r=applyAlpha(img,al,opt.bgFeather||0,opt.bgEdge||0);
    if(r.removedFrac<.003){toast('কিছু মোছা হয়নি',2500);return;}
    if(r.removedFrac>.985){toast('প্রায় সবটাই মুছে গেছে — অন্য মোড বা কিনারা (−/+) ঠিক করুন',3500);return;}
    s.aid=addAsset(r.canvas.toDataURL('image/png'));
    commit();render();
    toast((used==='ai'?'🤖 AI দিয়ে':'✂ স্মার্ট মোডে')+' ব্যাকগ্রাউন্ড সরানো হয়েছে (আনডু করা যায়)',3000);
  }catch(err){toast('ব্যর্থ: '+(err&&err.message||err),3500);}
};
window.__illustraBg={smartAlpha,applyAlpha,grabcutGC,work,keepCenter,refineAlpha,guided};
})();

;
/* ==== pro28.js ==== */
/* pro28: Trace লাইভ প্রিভিউ + BG Remove ব্রাশ (ফিরিয়ে আনুন / মুছুন) */
(function(){
Object.assign(opt,{tprev:false,bgBrush:false,bgBrushMode:'restore',bgBrushR:22});
/* ===== Trace প্রিভিউ ===== */
const bt0=window.bodyTrace;
window.bodyTrace=function(){
  const h=bt0();if(h.indexOf('Trace করুন')<0)return h;
  return h.replace('<div class="acts full">',`<div class="acts full">${btn('tr-prev',(opt.tprev?'👁 প্রিভিউ চালু':'👁 লাইভ প্রিভিউ'),opt.tprev?'pri':'')}`);
};
let timer=null,busy=false,again=false,cache=null;
async function runPrev(){
  if(!opt.tprev||tool!=='trace'){cache=null;renderOverlay();return;}
  if(busy){again=true;return;}
  const s=selImage();if(!s){cache=null;renderOverlay();return;}
  busy=true;
  try{
    const r=await window.traceSelected(true);
    if(r&&r.news){cache={s:r.s,list:r.news};toast(r.news.length+' লেয়ার • '+r.totalNodes+' পয়েন্ট (প্রিভিউ)',1500);}
  }catch(e){}
  busy=false;renderOverlay();if(again){again=false;schedule();}
}
function schedule(){clearTimeout(timer);timer=setTimeout(runPrev,380);}
document.getElementById('props').addEventListener('click',e=>{
  const b=e.target.closest('[data-a="tr-prev"]');if(!b)return;
  e.stopPropagation();opt.tprev=!opt.tprev;renderProps();if(opt.tprev)runPrev();else{cache=null;renderOverlay();}
},true);
['input','change','click'].forEach(ev=>document.getElementById('props').addEventListener(ev,e=>{
  if(!opt.tprev||tool!=='trace')return;
  const t=e.target;if((t.dataset&&t.dataset.o)||(t.closest&&t.closest('[data-a^="tp-"]')))setTimeout(schedule,0);
}));
const ro1=window.renderOverlay;
window.renderOverlay=function(){
  ro1.apply(this,arguments);
  if(!(opt.tprev&&tool==='trace'&&cache))return;
  const ov=document.getElementById('over'),s=cache.s;if(!ov||!byId(s.id))return;
  let h=`<g pointer-events="none"><rect x="${s.x}" y="${s.y}" width="${s.w}" height="${s.h}" fill="#fff" fill-opacity=".93"/>`;
  cache.list.forEach(p=>{h+=`<path d="${pathD(p)}"${p.more&&p.more.length?' fill-rule="evenodd"':''} fill="${p.fill}"/>`;});
  ov.insertAdjacentHTML('beforeend',h+'</g>');
};
const st1=window.setTool;
window.setTool=function(t){st1.apply(this,arguments);if(t!=='trace'){cache=null;}else if(opt.tprev)schedule();};

/* ===== BG ব্রাশ ===== */
const bb0=window.bodyBg;
window.bodyBg=function(){
  let h=bb0();if(h.indexOf('bg-go')<0)return h;
  const M=(k,l)=>`<button class="btn sm${opt.bgBrushMode===k?' pri':''}" data-a="bgb-${k}" style="flex:1">${l}</button>`;
  const extra=`<div class="muted full" style="margin-top:6px">✋ হাতে ঠিক করুন: ব্রাশ চালু করে ছবির উপর আঙুল ঘষুন</div>
   <div class="acts full">${btn('bgb-on',opt.bgBrush?'✋ ব্রাশ চালু':'✋ ব্রাশ',opt.bgBrush?'pri':'')}</div>`
   +(opt.bgBrush?`<div class="full" style="display:flex;gap:6px">${M('restore','➕ ফিরিয়ে আনুন')}${M('erase','➖ মুছুন')}</div>`+orng('ব্রাশের মাপ','bgBrushR',6,80,1):'');
  return h.replace('<div class="acts full">'+btn('bg-go','Background সরান','pri')+'</div>',extra+'<div class="acts full">'+btn('bg-go','Background সরান','pri')+'</div>');
};
document.getElementById('props').addEventListener('click',e=>{
  const b=e.target.closest('[data-a]');if(!b||!b.dataset.a.startsWith('bgb-'))return;
  e.stopPropagation();const k=b.dataset.a.slice(4);
  if(k==='on'){opt.bgBrush=!opt.bgBrush;if(opt.bgBrush)toast('ছবির উপর আঙুল ঘষুন। জুম/প্যান: দুই আঙুলে',3000);}else opt.bgBrushMode=k;
  renderProps();
},true);
/* মূল ছবি মনে রাখা */
const rb0=window.removeBgSelected;
window.removeBgSelected=async function(){
  const s=selImage(),before=s&&s.aid;
  await rb0.apply(this,arguments);
  if(s&&s.aid!==before&&!s.oaid){s.oaid=before;}
};
/* ব্রাশ ড্র — সরাসরি ক্যানভাসে (ল্যাগ-মুক্ত), শেষে একবারই সেভ */
const svgEl=document.getElementById('cv');
const imgOf=a=>loadImage(assets[a]);
let ws=null,pending=Promise.resolve();
function placeCanvas(){
  if(!ws)return;const r=rectOf(),s=ws.s;
  const st=ws.cv.style;st.left=(r.left+view.x+s.x*view.z)+'px';st.top=(r.top+view.y+s.y*view.z)+'px';
  st.width=(s.w*view.z)+'px';st.height=(s.h*view.z)+'px';
}
function toImg(e){const p=toWorld(e);return [(p.x-ws.s.x)/ws.s.w*ws.cv.width,(p.y-ws.s.y)/ws.s.h*ws.cv.height];}
function seg(a,b){
  const k=ws.cv.width/ws.s.w/Math.max(.0001,view.z); // স্ক্রিন px → ছবির px
  const cx=ws.cx;cx.save();cx.lineCap='round';cx.lineJoin='round';cx.lineWidth=Math.max(2,opt.bgBrushR*2*k);
  if(ws.mode==='erase'){cx.globalCompositeOperation='destination-out';cx.strokeStyle='#000';}
  else{cx.globalCompositeOperation='source-over';cx.strokeStyle=ws.pat;}
  cx.beginPath();cx.moveTo(a[0],a[1]);cx.lineTo(b[0]+.01,b[1]);cx.stroke();cx.restore();
}
svgEl.addEventListener('pointerdown',async e=>{
  if(!(opt.bgBrush&&tool==='bgremove')||opt.bgMode==='assist')return;
  if(e.pointerType==='touch'&&!e.isPrimary)return;
  const s=getSel();if(!s||s.type!=='image')return;
  if(s.m){toast('রোটেট করা ছবিতে ব্রাশ চলে না',2500);return;}
  const p=toWorld(e);if(p.x<s.x||p.y<s.y||p.x>s.x+s.w||p.y>s.y+s.h)return;
  e.stopImmediatePropagation();e.preventDefault();
  const id=e.pointerId,first=[e.clientX,e.clientY];
  ws={s,id,busy:true};
  try{
    await pending;
    const cur=await imgOf(s.aid),orig=await imgOf(s.oaid||s.aid);
    if(!ws)return;
    const cv=document.createElement('canvas');cv.width=cur.width;cv.height=cur.height;
    const cx=cv.getContext('2d');cx.drawImage(cur,0,0);
    const oc=document.createElement('canvas');oc.width=cur.width;oc.height=cur.height;oc.getContext('2d').drawImage(orig,0,0,cur.width,cur.height);
    Object.assign(ws,{cv,cx,mode:opt.bgBrushMode,pat:cx.createPattern(oc,'no-repeat'),busy:false});
    cv.style.cssText='position:fixed;pointer-events:none;z-index:40';document.body.appendChild(cv);placeCanvas();
    const el=document.querySelector('#s'+s.id+' image');if(el){ws.el=el;el.style.visibility='hidden';}
    ws.last=toImg({clientX:ws.pend?ws.pend.clientX:first[0],clientY:ws.pend?ws.pend.clientY:first[1]});seg(ws.last,ws.last);
    if(ws.pend){const q=toImg(ws.pend);seg(ws.last,q);ws.last=q;}
    if(ws.up)finish();
  }catch(err){ws=null;}
},true);
svgEl.addEventListener('pointermove',e=>{
  if(!ws||e.pointerId!==ws.id)return;e.stopImmediatePropagation();e.preventDefault();
  if(ws.busy||!ws.cv){ws.pend=e;return;}
  const list=e.getCoalescedEvents?e.getCoalescedEvents():[e];
  (list.length?list:[e]).forEach(ev=>{const q=toImg(ev);seg(ws.last,q);ws.last=q;});
},true);
function finish(){
  const w=ws;ws=null;if(!w||!w.cv){return;}
  pending=new Promise(res=>w.cv.toBlob(b=>{
    const fr=new FileReader();fr.onload=()=>{
      if(!w.s.oaid)w.s.oaid=w.s.aid;
      w.s.aid=addAsset(fr.result);commit();render();
      requestAnimationFrame(()=>{w.cv.remove();});res();
    };fr.readAsDataURL(b);
  },'image/png'));
}
const endB=e=>{
  if(!ws||(e.pointerId!==undefined&&e.pointerId!==ws.id))return;
  if(ws.busy||!ws.cv){ws.up=true;return;}
  finish();
};
svgEl.addEventListener('pointerup',endB,true);svgEl.addEventListener('pointercancel',endB,true);
window.addEventListener('resize',placeCanvas);
})();

;
/* ==== pro29.js ==== */
/* pro29: 🖍 সহায়ক মোড — সবুজ (বিষয়) / লাল (ব্যাকগ্রাউন্ড) ঘষে দিলে নিখুঁত গ্রাফ-কাট */
(function(){
Object.assign(opt,{asMode:'fg',asR:16});
const HW=256;
let hint=null; // {id,cv,cx,ov,w,h}
const svgEl=document.getElementById('cv');
/* ---- প্যানেল ---- */
const bb1=window.bodyBg;
window.bodyBg=function(){
  let h=bb1();if(h.indexOf('bgm-ai')<0)return h;
  h=h.replace(/(<button[^>]*data-a="bgm-color"[^>]*>[^<]*<\/button>)/,'$1<button class="btn sm'+(opt.bgMode==='assist'?' pri':'')+'" data-a="bgm-assist" style="flex:1">🖍 সহায়ক</button>');
  if(opt.bgMode!=='assist')return h;
  const C=(k,l)=>`<button class="btn sm${opt.asMode===k?' pri':''}" data-a="asm-${k}" style="flex:1">${l}</button>`;
  const head=h.slice(0,h.indexOf('</div><div class="muted full">')+6); // মোড চিপ সারি
  return head+`<div class="muted full">🖍 সবুজ দিয়ে <b>বিষয়</b>-এর উপর, লাল দিয়ে <b>ব্যাকগ্রাউন্ডে</b> আঙুল ঘষুন (লম্বা দাগ দিন), তারপর ✂ কাটুন। ভুল হলে আরও দাগ দিয়ে আবার কাটুন।</div>
  <div class="full" style="display:flex;gap:6px">${C('fg','🟢 বিষয়')}${C('bg','🔴 ব্যাকগ্রাউন্ড')}${C('er','⌫ দাগ মুছুন')}</div>`
  +orng('ব্রাশের মাপ','asR',4,60,1)+orng('কিনারা নরম (Feather)','bgFeather',0,8,1)+orng('কিনারা ছোট/বড় (−/+)','bgEdge',-6,6,1)
  +`<div class="acts full">${btn('as-cut','✂ কাটুন','pri')}${btn('as-clear','🗑 দাগ পরিষ্কার')}</div>`;
};
document.getElementById('props').addEventListener('click',e=>{
  const b=e.target.closest('[data-a]');if(!b)return;const a=b.dataset.a;
  if(a.startsWith('asm-')){e.stopPropagation();opt.asMode=a.slice(4);renderProps();return;}
  if(a==='as-clear'){e.stopPropagation();clearHint();return;}
  if(a==='as-cut'){e.stopPropagation();doCut();return;}
  if(a==='bgm-assist'){e.stopPropagation();opt.bgMode='assist';opt.bgBrush=false;renderProps();setTimeout(syncHint,0);toast('সবুজ = বিষয়, লাল = ব্যাকগ্রাউন্ড। ছবির উপর ঘষুন',3500);}
},true);
/* ---- হিন্ট ক্যানভাস ---- */
function curImg(){const s=getSel();return s&&s.type==='image'?s:null;}
function ensureHint(){
  const s=curImg();if(!s||opt.bgMode!=='assist'||tool!=='bgremove'){removeHint();return null;}
  if(hint&&hint.id===s.id)return hint;
  removeHint();
  const sc=HW/Math.max(s.w,s.h),w=Math.max(8,Math.round(s.w*sc)),h=Math.max(8,Math.round(s.h*sc));
  const cv=document.createElement('canvas');cv.width=w;cv.height=h;
  const ov=document.createElement('canvas');ov.width=w;ov.height=h;
  ov.style.cssText='position:fixed;pointer-events:none;z-index:39;opacity:.62;image-rendering:auto';
  document.body.appendChild(ov);
  hint={id:s.id,cv,cx:cv.getContext('2d'),ov,ocx:ov.getContext('2d'),w,h};place();return hint;
}
function removeHint(){if(hint){hint.ov.remove();hint=null;}}
function clearHint(){if(!hint)return;hint.cx.clearRect(0,0,hint.w,hint.h);hint.ocx.clearRect(0,0,hint.w,hint.h);}
function place(){
  if(!hint)return;const s=byId(hint.id);if(!s){removeHint();return;}
  const r=rectOf(),st=hint.ov.style;
  st.left=(r.left+view.x+s.x*view.z)+'px';st.top=(r.top+view.y+s.y*view.z)+'px';st.width=(s.w*view.z)+'px';st.height=(s.h*view.z)+'px';
}
function syncHint(){ensureHint();place();}
const ro2=window.renderOverlay;window.renderOverlay=function(){ro2.apply(this,arguments);syncHint();};
const st2=window.setTool;window.setTool=function(t){st2.apply(this,arguments);if(t!=='bgremove')removeHint();else setTimeout(syncHint,0);};
window.addEventListener('resize',place);
/* ---- ঘষা ---- */
let drag=null;
function pos(e){const s=byId(hint.id),p=toWorld(e);return [(p.x-s.x)/s.w*hint.w,(p.y-s.y)/s.h*hint.h];}
function stroke(a,b){
  const s=byId(hint.id),k=hint.w/s.w/Math.max(.0001,view.z),lw=Math.max(2,opt.asR*2*k);
  const paint=(cx,erase)=>{cx.save();cx.lineCap='round';cx.lineJoin='round';cx.lineWidth=lw;
    if(erase){cx.globalCompositeOperation='destination-out';cx.strokeStyle='#000';}else cx.strokeStyle=opt.asMode==='fg'?'rgb(20,200,60)':'rgb(235,40,40)';
    cx.beginPath();cx.moveTo(a[0],a[1]);cx.lineTo(b[0]+.01,b[1]);cx.stroke();cx.restore();};
  const er=opt.asMode==='er';paint(hint.cx,er);paint(hint.ocx,er);
}
svgEl.addEventListener('pointerdown',e=>{
  if(opt.bgMode!=='assist'||tool!=='bgremove')return;if(e.pointerType==='touch'&&!e.isPrimary)return;
  const s=curImg();if(!s||!ensureHint())return;
  if(s.m){toast('রোটেট করা ছবিতে চলে না',2500);return;}
  const p=toWorld(e);if(p.x<s.x||p.y<s.y||p.x>s.x+s.w||p.y>s.y+s.h)return;
  e.stopImmediatePropagation();e.preventDefault();
  drag={id:e.pointerId,last:pos(e)};stroke(drag.last,drag.last);
},true);
svgEl.addEventListener('pointermove',e=>{
  if(!drag||e.pointerId!==drag.id)return;e.stopImmediatePropagation();e.preventDefault();
  (e.getCoalescedEvents?e.getCoalescedEvents():[e]).forEach(ev=>{const q=pos(ev);stroke(drag.last,q);drag.last=q;});
},true);
const up=e=>{if(drag&&(e.pointerId===undefined||e.pointerId===drag.id))drag=null;};
svgEl.addEventListener('pointerup',up,true);svgEl.addEventListener('pointercancel',up,true);
/* ---- কাট ---- */
async function doCut(){
  const s=curImg();if(!s||!hint){toast('আগে ছবির উপর দাগ দিন',2500);return;}
  const d=hint.cx.getImageData(0,0,hint.w,hint.h).data,a=new Uint8Array(hint.w*hint.h);let nf=0,nb=0;
  for(let p=0;p<a.length;p++){const al=d[p*4+3];if(al<110)continue;if(d[p*4+1]>d[p*4]){a[p]=1;nf++;}else{a[p]=2;nb++;}}
  if(nf<8){toast('সবুজ দিয়ে বিষয়ের উপর দাগ দিন',3000);return;}
  toast('✂ কাটা হচ্ছে…',2500);await new Promise(r=>setTimeout(r,30));
  try{
    const orig=s.oaid||s.aid,img=await loadImage(assets[orig]);
    const al=await __illustraBg.smartAlpha(img,{w:hint.w,h:hint.h,a});
    const r=__illustraBg.applyAlpha(img,al,opt.bgFeather||0,opt.bgEdge||0);
    if(r.removedFrac<.003){toast('কিছু মোছা হয়নি — লাল দাগ দিন',3000);return;}
    if(!s.oaid)s.oaid=s.aid;
    s.aid=addAsset(r.canvas.toDataURL('image/png'));commit();render();
    toast('✓ কাটা হয়েছে। ভুল থাকলে আরও দাগ দিয়ে আবার ✂ চাপুন',3500);
  }catch(err){toast('ব্যর্থ: '+(err&&err.message||err),3500);}
}
})();

;
/* ==== pro31.js ==== */
/* pro31: ব্যাকগ্রাউন্ড রিমুভ — শুধু একটি বাটন (AI) */
(function(){
opt.bgMode='ai';opt.aiSize=512;opt.aiGpu=false;opt.aiModel=opt.aiModel||'modnet';opt.rmSize=opt.rmSize||384;
document.getElementById('props').addEventListener('click',e=>{const b=e.target.closest('[data-a^="rms-"]');if(!b)return;e.stopPropagation();opt.rmSize=+b.dataset.a.slice(4);renderProps();},true);
document.getElementById('props').addEventListener('click',e=>{const b=e.target.closest('[data-a^="aim-"]');if(!b)return;e.stopPropagation();opt.aiModel=b.dataset.a.slice(4);renderProps();},true);
const old=window.bodyBg;
window.bodyBg=function(){
  const s=getSel();
  if(!s||s.type!=='image')return old();
  opt.bgMode='ai';opt.bgBrush=false;
  const M=(k,l)=>`<button class="btn sm${opt.aiModel===k?' pri':''}" data-a="aim-${k}" style="flex:1">${l}</button>`;
  const R=(v,l)=>`<button class="btn sm${+opt.rmSize===v?' pri':''}" data-a="rms-${v}" style="flex:1">${l}</button>`;
  const info=opt.aiModel==='rmbg'?'RMBG: সব ধরনের ছবি (১৭৬MB)। GPU থাকলে আগে সেটা চেষ্টা করে। ছোট সাইজ = দ্রুত।':'MODNet: মানুষের ছবির জন্য, ছোট (~২৫MB) ও দ্রুত।';
  return `<div class="full" style="display:flex;gap:6px">${M('modnet','⚡ MODNet')}${M('rmbg','🤖 RMBG')}</div><div class="muted full">${info}</div>`
   +(opt.aiModel==='rmbg'?`<div class="full" style="display:flex;gap:6px">${R(384,'⚡ দ্রুত')}${R(512,'⚖ ভালো')}${R(768,'🎯 সেরা')}</div>`:'')
   +`<div class="acts full">${btn('bg-go','✂ Background সরান','pri')}</div>`;
};
})();

;
/* ==== pro32.js ==== */
/* pro32: নতুন ব্যাকগ্রাউন্ড রিমুভার প্যানেল — Auto • Refine Edge • Brush • Reset • Before/After */
(function(){
Object.assign(opt,{bgFeather:opt.bgFeather||0,bgEdge:opt.bgEdge||0,bgBrushR:opt.bgBrushR||22});
const prev=window.bodyBg;
const imgOf=a=>loadImage(assets[a]);
window.bodyBg=function(){
  const s=getSel();
  if(!s||s.type!=='image')return `<div class="muted full">আগে একটি ছবি সিলেক্ট করুন।</div>`;
  opt.bgMode='ai';
  const M=(k,l)=>`<button class="btn sm${opt.aiModel===k?' pri':''}" data-a="aim-${k}" style="flex:1">${l}</button>`;
  const R=(v,l)=>`<button class="btn sm${+opt.rmSize===v?' pri':''}" data-a="rms-${v}" style="flex:1">${l}</button>`;
  const B=(k,l)=>`<button class="btn sm${opt.bgBrushMode===k?' pri':''}" data-a="bgb-${k}" style="flex:1">${l}</button>`;
  const has=!!s.oaid&&s.oaid!==s.aid||!!s.__orig;
  let h=`<div class="muted full"><b>১. মডেল</b></div><div class="full" style="display:flex;gap:6px">${M('modnet','⚡ MODNet (মানুষ)')}${M('rmbg','🤖 RMBG (সব)')}</div>`;
  if(opt.aiModel==='rmbg')h+=`<div class="full" style="display:flex;gap:6px">${R(384,'⚡ দ্রুত')}${R(512,'⚖ ভালো')}${R(768,'🎯 সেরা')}</div>`;
  h+=`<div class="acts full">${btn('bg-go','✂ Auto Remove','pri')}${btn('bgx-reset','↺ Reset')}${btn('bgx-ba','👁 Before/After')}</div>`;
  h+=`<div class="muted full"><b>২. কিনারা ঠিক করা</b></div>`+orng('Feather (নরম)','bgFeather',0,8,1)+orng('কিনারা ছোট/বড় (−/+)','bgEdge',-6,6,1)+`<div class="acts full">${btn('bgx-refine','✨ Refine Edge প্রয়োগ')}</div>`;
  h+=`<div class="muted full"><b>৩. হাতে ঠিক করা</b></div><div class="acts full">${btn('bgb-on',opt.bgBrush?'🖌 ব্রাশ চালু':'🖌 ব্রাশ',opt.bgBrush?'pri':'')}</div>`;
  if(opt.bgBrush)h+=`<div class="full" style="display:flex;gap:6px">${B('restore','➕ Restore')}${B('erase','➖ Eraser')}</div>`+orng('ব্রাশের মাপ','bgBrushR',6,80,1);
  return h+`<div class="muted full">Undo/Redo উপরের বাটনে। ছবি আসল রেজোলিউশনেই থাকে।</div>`;
};
async function alphaOf(aid){
  const im=await imgOf(aid),c=document.createElement('canvas');c.width=im.width;c.height=im.height;
  const x=c.getContext('2d',{willReadFrequently:true});x.drawImage(im,0,0);
  const d=x.getImageData(0,0,c.width,c.height).data,A=new Float32Array(c.width*c.height);
  for(let i=0;i<A.length;i++)A[i]=d[i*4+3]/255;return {A,w:c.width,h:c.height};
}
document.getElementById('props').addEventListener('click',async e=>{
  const b=e.target.closest('[data-a^="bgx-"]');if(!b)return;
  e.stopPropagation();
  const s=getSel();if(!s||s.type!=='image')return;const a=b.dataset.a;
  try{
    if(a==='bgx-reset'){
      if(s.__showOrig){s.aid=s.__cutAid;s.__showOrig=false;}
      if(!s.oaid){toast('এখনও কিছু সরানো হয়নি',2000);return;}
      s.aid=s.oaid;delete s.oaid;delete s.__base;commit();render();toast('↺ আসল ছবি ফিরেছে',2000);
    }else if(a==='bgx-ba'){
      if(!s.oaid){toast('আগে Auto Remove করুন',2000);return;}
      if(s.__showOrig){s.aid=s.__cutAid;s.__showOrig=false;toast('ফলাফল (After)',1500);}
      else{s.__cutAid=s.aid;s.aid=s.oaid;s.__showOrig=true;toast('আসল ছবি (Before) — আবার চাপলে ফলাফল',2500);}
      render();
    }else if(a==='bgx-refine'){
      if(s.__showOrig){s.aid=s.__cutAid;s.__showOrig=false;}
      if(!s.oaid){toast('আগে Auto Remove করুন',2000);return;}
      toast('কিনারা ঠিক হচ্ছে…',1500);await tick();
      if(!s.__base||s.__baseFor!==s.oaid){s.__base=await alphaOf(s.aid);s.__baseFor=s.oaid;}
      const orig=await imgOf(s.oaid),r=window.__illustraBg.applyAlpha(orig,s.__base,opt.bgFeather||0,opt.bgEdge||0);
      s.aid=addAsset(r.canvas.toDataURL('image/png'));commit();render();toast('✓ Refine Edge হয়েছে (আনডু করা যায়)',2500);
    }
  }catch(err){toast('ব্যর্থ: '+(err&&err.message||err),4000);}
},true);
/* নতুন Auto Remove হলে বেস আলফা মুছে ফেলা */
const rb=window.removeBgSelected;
window.removeBgSelected=async function(){const s=selImage();if(s){delete s.__base;s.__showOrig=false;}return rb.apply(this,arguments);};
})();

;
/* ==== pro34.js ==== */
/* pro34: হেডারে 🗑 ডিলিট ও 〰 পাথ দেখান/লুকান আইকন */
(function(){
const lock=document.getElementById('b-lock');if(!lock)return;
const st=document.createElement('style');
st.textContent='header{gap:3px!important;padding:6px 5px!important}header .ib{width:29px!important;font-size:15px!important}header .logo{font-size:15px!important}';
document.head.appendChild(st);
Object.assign(opt,{hidePaths:false});
try{opt.hidePaths=localStorage.getItem('illustra-hidepaths')==='1';}catch(e){}
const pb=document.createElement('button');pb.className='ib';pb.id='b-paths';pb.setAttribute('aria-label','পাথ দেখান/লুকান');
const del=document.createElement('button');del.className='ib';del.id='b-del';del.setAttribute('aria-label','Delete');del.textContent='🗑';
lock.insertAdjacentElement('afterend',pb);pb.insertAdjacentElement('afterend',del);
const ICON='<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M3 18C7 4 14 4 15 12s4 4 6-6"/><rect x="1.5" y="16.5" width="3" height="3" fill="currentColor"/><rect x="19.5" y="4.5" width="3" height="3" fill="currentColor"/></svg>';
function sync(){pb.innerHTML=ICON+(opt.hidePaths?'<span style="position:absolute;width:22px;height:2px;background:#ff6b81;transform:rotate(-45deg)"></span>':'');pb.style.position='relative';pb.classList.toggle('on',!opt.hidePaths);}
pb.onclick=()=>{opt.hidePaths=!opt.hidePaths;try{localStorage.setItem('illustra-hidepaths',opt.hidePaths?'1':'0');}catch(e){}sync();renderOverlay();toast(opt.hidePaths?'পাথ/পয়েন্ট লুকানো':'পাথ/পয়েন্ট দেখাচ্ছে',1500);};
del.onclick=()=>{if(!selIds.length){toast('আগে কিছু সিলেক্ট করুন',1500);return;}delSel();renderProps();updateBars();toast('মুছে ফেলা হয়েছে (আনডু করা যায়)',1800);};
sync();
})();

;
/* ==== pro35.js ==== */
/* pro35: প্রফেশনাল Align প্যানেল (Illustrator-স্টাইল) — Align Objects • Distribute Objects • Distribute Spacing • Align To */
(function(){
Object.assign(opt,{alTo:'sel',alGap:''});
const R=(x,y,w,h)=>`<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="1" fill="currentColor" stroke="none"/>`;
const L=(a,b,c,d,o)=>`<path d="M${a} ${b}L${c} ${d}" stroke-width="${o||1.6}"/>`;
const ICON={
 l:L(4,3,4,21)+R(6,6,13,5)+R(6,13,8,5),
 ch:L(12,3,12,21)+R(4,6,16,5)+R(7,13,10,5),
 r:L(20,3,20,21)+R(5,6,13,5)+R(10,13,8,5),
 t:L(3,4,21,4)+R(6,6,5,13)+R(13,6,5,8),
 cv:L(3,12,21,12)+R(6,4,5,16)+R(13,7,5,10),
 b:L(3,20,21,20)+R(6,5,5,13)+R(13,10,5,8),
 dt:R(4,3,16,3)+R(4,10,16,3)+R(4,17,16,3)+L(2,3,22,3,1)+L(2,10,22,10,1)+L(2,17,22,17,1),
 dv:R(4,3,16,3)+R(4,10.5,16,3)+R(4,18,16,3)+L(2,4.5,22,4.5,1)+L(2,12,22,12,1)+L(2,19.5,22,19.5,1),
 db:R(4,3,16,3)+R(4,10,16,3)+R(4,17,16,3)+L(2,6,22,6,1)+L(2,13,22,13,1)+L(2,20,22,20,1),
 dl:R(3,4,3,16)+R(10,4,3,16)+R(17,4,3,16)+L(3,2,3,22,1)+L(10,2,10,22,1)+L(17,2,17,22,1),
 dh:R(3,4,3,16)+R(10.5,4,3,16)+R(18,4,3,16)+L(4.5,2,4.5,22,1)+L(12,2,12,22,1)+L(19.5,2,19.5,22,1),
 dr:R(3,4,3,16)+R(10,4,3,16)+R(17,4,3,16)+L(6,2,6,22,1)+L(13,2,13,22,1)+L(20,2,20,22,1),
 sh:R(3,6,4,12)+R(10,6,4,12)+R(17,6,4,12)+'<path d="M7 12h3M14 12h3" stroke-width="1.4"/>',
 sv:R(6,3,12,4)+R(6,10,12,4)+R(6,17,12,4)+'<path d="M12 7v3M12 14v3" stroke-width="1.4"/>'};
const svg=k=>`<svg viewBox="0 0 24 24" width="24" height="24" fill="none" stroke="currentColor" stroke-linecap="round" style="pointer-events:none">${ICON[k]}</svg>`;
const st=document.createElement('style');
st.textContent=`#alp{position:fixed;left:0;right:0;z-index:60;border-radius:12px 12px 0 0!important;background:#2b2b30;border:1px solid #1a1a1e;border-radius:12px;box-shadow:0 6px 24px #000a;color:#dcdce2;font-size:12px;overflow:auto;display:none}
#alp.show{display:block}
#alp .hd{display:flex;align-items:center;padding:4px 10px;border-bottom:1px solid #1a1a1e;font-weight:700;font-size:13px;color:#fff}
#alp .hd span{flex:1}#alp .x{background:none;border:0;color:#bbb;font-size:18px;padding:2px 8px}
#alp .sc{padding:5px 10px 1px;color:#a9a9b8;font-size:11px}
#alp .g{display:flex;gap:4px;padding:2px 10px 4px;flex-wrap:nowrap}
#alp .ab{flex:1;min-width:0;height:34px;display:flex;align-items:center;justify-content:center;background:#3a3a40;border:0;border-radius:8px;color:#e8e8f0}
#alp .ab:active{background:#6c5ce7}
#alp .ab:disabled{opacity:.35}
#alp .r{display:flex;align-items:center;gap:6px;padding:2px 10px 4px}
#alp .r input{width:70px;background:#1d1d22;color:#fff;border:1px solid #444;border-radius:6px;padding:6px;font:inherit}
#alp .seg{flex:1;height:34px;font-size:11px;padding:0 2px;white-space:nowrap;border:0;border-radius:8px;background:#3a3a40;color:#e8e8f0;font:inherit}
#alp .seg.on{background:#6c5ce7;color:#fff}`;
document.head.appendChild(st);
const P=document.createElement('div');P.id='alp';document.body.appendChild(P);
const AB=(k,t)=>`<button class="ab" data-al="${k}" title="${t}" aria-label="${t}">${svg(k)}</button>`;
function html(){
  const n=getSels().length,key=opt.keyId&&byId(opt.keyId);
  const S=(k,t)=>`<button class="seg${opt.alTo===k?' on':''}" data-al="to-${k}">${t}</button>`;
  return `<div class="sc" style="display:flex;align-items:center;padding-top:4px"><span style="flex:1">Align Objects · সিলেক্ট: ${n}টি${n===1?' → আর্টবোর্ডের সাপেক্ষে':''}</span><button class="x" data-al="close" style="background:none;border:0;color:#ccc;font-size:18px;padding:0 6px;line-height:1">✕</button></div>
  <div class="g">${AB('l','Left')}${AB('ch','Horizontal center')}${AB('r','Right')}${AB('t','Top')}${AB('cv','Vertical center')}${AB('b','Bottom')}</div>
  <div class="sc">Distribute Objects (৩+)</div><div class="g">${AB('dt','Vertical top')}${AB('dv','Vertical center')}${AB('db','Vertical bottom')}${AB('dl','Horizontal left')}${AB('dh','Horizontal center')}${AB('dr','Horizontal right')}</div>
  <div class="sc">Distribute Spacing</div><div class="r"><button class="ab" style="flex:none;width:52px" data-al="sv" title="Vertical space">${svg('sv')}</button><button class="ab" style="flex:none;width:52px" data-al="sh" title="Horizontal space">${svg('sh')}</button><input type="number" id="al-gap" placeholder="auto" value="${opt.alGap}"><span>px</span></div>
  <div class="r" style="padding-bottom:6px"><span style="width:54px;color:#a9a9b8;font-size:11px">Align To</span>${S('ab','▭ Artboard')}${S('sel','⬚ Selection')}${S('key','🔑 Key'+(opt.alTo==='key'?(key?': '+esc(key.name).slice(0,6):': নেই'):''))}${opt.alTo==='key'?'<button class="seg" style="flex:none;padding:0 8px" data-al="setkey" title="সিলেক্টের শেষটি Key করুন">＋</button>':''}</div>`;
}
function place(){
  const nav=document.getElementById('tools'),bars=document.getElementById('bars');
  const navTop=nav?nav.getBoundingClientRect().top:innerHeight-70;
  P.style.bottom=Math.max(0,innerHeight-navTop)+'px';P.style.top='auto';
  const bt=bars?bars.getBoundingClientRect().top:innerHeight*.5;
  P.style.maxHeight=Math.max(160,navTop-bt)+'px';
}
function open(){opt.alOpen=true;P.innerHTML=html();place();P.classList.add('show');}
function close(){P.classList.remove('show');}
function refresh(){if(P.classList.contains('show')){P.innerHTML=html();place();}}
window.__alRefresh=refresh;
function items(){const s=getSels().map(x=>({s:x,b:bboxOf(x)})).filter(i=>i.b);return s;}
function refBox(its){
  if(opt.alTo==='ab')return {x:doc.ax,y:doc.ay,w:doc.w,h:doc.h};
  if(opt.alTo==='key'){const k=opt.keyId&&byId(opt.keyId);const kb=k&&bboxOf(k);if(kb&&its.some(i=>i.s===k))return kb;}
  const x0=Math.min(...its.map(i=>i.b.x)),y0=Math.min(...its.map(i=>i.b.y)),x1=Math.max(...its.map(i=>i.b.x+i.b.w)),y1=Math.max(...its.map(i=>i.b.y+i.b.h));
  return {x:x0,y:y0,w:x1-x0,h:y1-y0};
}
function alignTo(kind){
  const its=items();if(!its.length){toast('আগে shape সিলেক্ট করুন',1800);return;}
  const single=its.length===1; // একটি shape/text হলে নিজে থেকে আর্টবোর্ডের সাপেক্ষে
  if(!single&&opt.alTo==='key'&&!(opt.keyId&&its.some(i=>i.s.id===opt.keyId))){toast('আগে Key বেছে নিন (＋ বাটনে)',2600);return;}
  const ref=single?{x:doc.ax,y:doc.ay,w:doc.w,h:doc.h}:refBox(its);
  its.forEach(({s,b})=>{
    if(!single&&opt.alTo==='key'&&s.id===opt.keyId)return;
    let dx=0,dy=0;
    if(kind==='l')dx=ref.x-b.x;else if(kind==='ch')dx=ref.x+ref.w/2-(b.x+b.w/2);else if(kind==='r')dx=ref.x+ref.w-(b.x+b.w);
    else if(kind==='t')dy=ref.y-b.y;else if(kind==='cv')dy=ref.y+ref.h/2-(b.y+b.h/2);else dy=ref.y+ref.h-(b.y+b.h);
    moveS(s,dx,dy);
  });
  render();commit();renderOverlay();
}
function distObj(kind){
  const its=items();if(its.length<3){toast('Distribute এর জন্য ৩+ shape লাগে',2000);return;}
  const v=['dt','dv','db'].includes(kind);
  const pos=b=>kind==='dt'?b.y:kind==='dv'?b.y+b.h/2:kind==='db'?b.y+b.h:kind==='dl'?b.x:kind==='dh'?b.x+b.w/2:b.x+b.w;
  its.sort((a,c)=>pos(a.b)-pos(c.b));
  const p0=pos(its[0].b),p1=pos(its[its.length-1].b),step=(p1-p0)/(its.length-1);
  its.forEach((i,k)=>{const d=p0+step*k-pos(i.b);moveS(i.s,v?0:d,v?d:0);});
  render();commit();renderOverlay();
}
function distSpace(horiz){
  const its=items();if(its.length<2){toast('Spacing এর জন্য ২+ shape লাগে',2000);return;}
  const gv=P.querySelector('#al-gap').value;opt.alGap=gv;
  its.sort((a,c)=>horiz?a.b.x-c.b.x:a.b.y-c.b.y);
  const sz=i=>horiz?i.b.w:i.b.h,ps=i=>horiz?i.b.x:i.b.y;
  let gap;
  if(gv!==''&&isFinite(+gv))gap=+gv;
  else{if(its.length<3){toast('Auto spacing এর জন্য ৩+ লাগে; ২টির জন্য px দিন',2400);return;}
    const span=ps(its[its.length-1])+sz(its[its.length-1])-ps(its[0]),sum=its.reduce((t,i)=>t+sz(i),0);gap=(span-sum)/(its.length-1);}
  let cur=ps(its[0]);
  its.forEach((i,k)=>{if(k>0){const d=cur-ps(i);moveS(i.s,horiz?d:0,horiz?0:d);}cur+=sz(i)+gap;});
  render();commit();renderOverlay();
}
P.addEventListener('click',e=>{
  const b=e.target.closest('[data-al]');if(!b)return;const k=b.dataset.al;
  if(k==='close'){close();return;}
  if(k==='to-ab'||k==='to-sel'||k==='to-key'){opt.alTo=k.slice(3);refresh();return;}
  if(k==='setkey'){const ids=selIds;if(ids.length<2){toast('২+ shape সিলেক্ট করে চাপুন; শেষটি Key হবে',2400);return;}opt.keyId=ids[ids.length-1];toast('Key: '+(byId(opt.keyId)||{}).name,1800);refresh();return;}
  if(['l','ch','r','t','cv','b'].includes(k))alignTo(k);
  else if(['dt','dv','db','dl','dh','dr'].includes(k))distObj(k);
  else if(k==='sh')distSpace(true);else if(k==='sv')distSpace(false);
  refresh();
});
document.addEventListener('click',e=>{const t=e.target.closest&&e.target.closest('[data-a="al-panel"]');if(t){e.stopPropagation();P.classList.contains('show')?close():open();}},true);
/* সিলেকশন বদলালে সংখ্যা আপডেট */
const ub=window.updateBars;window.updateBars=function(){const r=ub.apply(this,arguments);refresh();return r;};
})();

;
/* ==== pro36.js ==== */
/* pro36: লেয়ারে ছোট ছবি (thumbnail) + ▲▼ বাটনে ক্রম বদল (ক্যানভাসের z-order সাথে সাথে বদলায়) */
(function(){
const st=document.createElement('style');
st.textContent='.layer .th{width:34px;height:34px;flex:none;border-radius:6px;border:1px solid #fff3;background:repeating-conic-gradient(#3a3a4a 0 25%,#2a2a38 0 50%) 0 0/10px 10px;overflow:hidden}.layer .th svg{display:block;width:100%;height:100%}.layer .mini.ud{width:28px}';
document.head.appendChild(st);
const old=window.layerRow;
window.layerRow=function(s,inFolder){
  let h=old.apply(this,arguments);
  try{
    const b=bboxOf(s);
    if(b&&b.w>0&&b.h>=0){
      const pad=Math.max(b.w,b.h)*.06+1,w=Math.max(b.w,1),hh=Math.max(b.h,1);
      const th=`<span class="th"><svg viewBox="${b.x-pad} ${b.y-pad} ${w+pad*2} ${hh+pad*2}" preserveAspectRatio="xMidYMid meet">${renderShape(s)}</svg></span>`;
      h=h.replace(/<span class="sw"[^>]*><\/span>/,th);
    }
  }catch(e){}
  return h.replace('<button class="mini dh"','<button class="mini ud" data-a="lyup" aria-label="Up">▲</button><button class="mini ud" data-a="lydn" aria-label="Down">▼</button><button class="mini dh"');
};
const sheetEl=document.getElementById('sheet');
sheetEl.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-a="lyup"],[data-a="lydn"]');if(!t)return;
  e.stopImmediatePropagation();e.preventDefault();
  const row=t.closest('.layer[data-id]');if(!row)return;
  const s=byId(+row.dataset.id),L=doc.shapes,i=L.indexOf(s);if(!s)return;
  const up=t.dataset.a==='lyup',j=up?i+1:i-1;
  if(j<0||j>=L.length){toast(up?'এটা আগে থেকেই সবার উপরে':'এটা আগে থেকেই সবার নিচে',1400);return;}
  L.splice(i,1);L.splice(j,0,s);
  selIds=[s.id];commit();fullRender();toast((up?'⬆ উপরে গেল':'⬇ নিচে গেল')+' — এখন '+(L.length-j)+'/'+L.length+' নম্বরে',1500);
},true);
})();

;
/* ==== pro37.js ==== */
/* pro37: PSD/PSB ইমপোর্ট — লেয়ার, গ্রুপ, মাস্ক, ব্লেন্ড, এডিটেবল টেক্সট, ড্রপ শ্যাডো/গ্লো; RGB/Gray/CMYK/Lab/Indexed; 8/16/32-bit
   সবকিছু ফোনের ভেতরেই চলে — ছবি কোথাও যায় না */
(function(){
const u16=(d,o)=>d.getUint16(o),u32=(d,o)=>d.getUint32(o),i16=(d,o)=>d.getInt16(o);
const BIG8=['LMsk','Lr16','Lr32','Layr','Mt16','Mt32','Mtrn','Alph','FMsk','lnk2','FEid','FXid','PxSD'];
const BLEND={'mul ':'multiply','scrn':'screen','over':'overlay','dark':'darken','lite':'lighten','diff':'difference','hLit':'hard-light','sLit':'soft-light','div ':'color-dodge','idiv':'color-burn','hue ':'hue','sat ':'saturation','colr':'color','lum ':'luminosity','smud':'exclusion'};
async function inflate(u8){
  const ds=new DecompressionStream('deflate'),w=ds.writable.getWriter();w.write(u8);w.close();
  return new Uint8Array(await new Response(ds.readable).arrayBuffer());
}
function unpackRLE(src,rows,rowBytes,cb){ // cb = কাউন্ট টেবিলের এন্ট্রি সাইজ (2/4)
  const dv=new DataView(src.buffer,src.byteOffset,src.byteLength),out=new Uint8Array(rowBytes*rows);
  let p=rows*cb,o=0;
  for(let r=0;r<rows;r++){
    const end=p+(cb===2?dv.getUint16(r*2):dv.getUint32(r*4));
    while(p<end&&o<out.length){
      const n=src[p++];
      if(n<128){const c=n+1;out.set(src.subarray(p,p+c),o);o+=c;p+=c;}
      else if(n>128){const c=257-n,v=src[p++];out.fill(v,o,o+c);o+=c;}
    }
    p=end;
  }
  return out;
}
function unzipPredict(raw,w,h,depth){
  if(depth===8){for(let r=0;r<h;r++){const b=r*w;for(let x=1;x<w;x++)raw[b+x]=(raw[b+x]+raw[b+x-1])&255;}}
  else if(depth===16){for(let r=0;r<h;r++){const b=r*w*2;for(let x=1;x<w;x++){const i=b+x*2,v=((raw[i]<<8|raw[i+1])+(raw[i-2]<<8|raw[i-1]))&65535;raw[i]=v>>8;raw[i+1]=v&255;}}}
  else if(depth===32){
    const out=new Uint8Array(raw.length),rb=w*4;
    for(let r=0;r<h;r++){const b=r*rb;for(let x=1;x<rb;x++)raw[b+x]=(raw[b+x]+raw[b+x-1])&255;
      for(let x=0;x<w;x++){out[b+x*4]=raw[b+x];out[b+x*4+1]=raw[b+w+x];out[b+x*4+2]=raw[b+2*w+x];out[b+x*4+3]=raw[b+3*w+x];}}
    return out;
  }
  return raw;
}
function to8(raw,w,h,depth){
  if(depth===8)return raw;
  const n=w*h,o=new Uint8Array(n);
  if(depth===16){for(let i=0;i<n;i++)o[i]=raw[i*2];}
  else{const dv=new DataView(raw.buffer,raw.byteOffset,raw.byteLength);for(let i=0;i<n;i++){const f=dv.getFloat32(i*4);o[i]=Math.max(0,Math.min(255,Math.round((f<=0.0031308?f*12.92:1.055*Math.pow(f,1/2.4)-.055)*255)));}}
  return o;
}
async function readChan(buf,off,len,w,h,depth,comp,cb){
  const data=new Uint8Array(buf,off,len),rb=w*depth/8;let raw;
  if(comp===0)raw=data.slice();
  else if(comp===1)raw=unpackRLE(data,h,rb,cb);
  else if(comp===2)raw=await inflate(data);
  else if(comp===3)raw=unzipPredict(await inflate(data),w,h,depth);
  else throw new Error('compression '+comp);
  return to8(raw,w,h,depth);
}
/* ---------- Descriptor পার্সার (টেক্সট ও ইফেক্টের জন্য) ---------- */
function descParser(buf){
  const d=new DataView(buf),u=new Uint8Array(buf);let p=0;
  const str4=()=>{let n=u32(d,p);p+=4;if(n===0)n=4;const s=String.fromCharCode(...u.subarray(p,p+n));p+=n;return s;};
  const uni=()=>{const n=u32(d,p);p+=4;let s='';for(let i=0;i<n;i++)s+=String.fromCharCode(u16(d,p+i*2));p+=n*2;return s.replace(/\0+$/,'');};
  const os=()=>{const s=String.fromCharCode(...u.subarray(p,p+4));p+=4;return s;};
  function val(t){
    switch(t){
      case 'Objc':case 'GlbO':return obj();
      case 'VlLs':{const n=u32(d,p);p+=4;const a=[];for(let i=0;i<n;i++)a.push(val(os()));return a;}
      case 'doub':{const v=d.getFloat64(p);p+=8;return v;}
      case 'UntF':{p+=4;const v=d.getFloat64(p);p+=8;return v;}
      case 'long':{const v=d.getInt32(p);p+=4;return v;}
      case 'comp':{p+=8;return 0;}
      case 'bool':{return u[p++]===1;}
      case 'TEXT':return uni();
      case 'enum':{str4();return str4();}
      case 'type':case 'GlbC':{uni();str4();return null;}
      case 'tdta':{const n=u32(d,p);p+=4;const b=u.slice(p,p+n);p+=n;return {raw:b};}
      case 'obj ':{const n=u32(d,p);p+=4;for(let i=0;i<n;i++){const t=os();if(t==='prop'){uni();str4();str4();}else if(t==='Clss'){uni();str4();}else if(t==='Enmr'){uni();str4();str4();str4();}else if(t==='rele'){uni();str4();p+=4;}else if(t==='Idnt'||t==='indx'){p+=4;}else if(t==='name'){uni();str4();uni();}else throw new Error('ref');}return null;}
      default:throw new Error('desc type '+t);
    }
  }
  function obj(){uni();str4();const n=u32(d,p);p+=4;const o={};for(let i=0;i<n;i++){const k=str4();o[k]=val(os());}return o;}
  return {at:o=>{p=o;},pos:()=>p,obj};
}
function parseTySh(buf,off,len){
  const d=new DataView(buf,off,len);
  const tr=[];for(let i=0;i<6;i++)tr.push(d.getFloat64(2+i*8));
  const dp=descParser(buf.slice(off,off+len));dp.at(2+48+2+4);
  const o=dp.obj();
  const txt=o['Txt ']; if(typeof txt!=='string')return null;
  let size=0,col=null,just=0,font='',bold=false,ital=false;
  if(o.EngineData&&o.EngineData.raw){
    const eng=new TextDecoder('latin1').decode(o.EngineData.raw);
    let m=eng.match(/\/FontSize ([\d.]+)/);if(m)size=parseFloat(m[1]);
    m=eng.match(/\/FillColor\s*<<[^>]*?\/Values \[\s*([\d.\-eE ]+)\]/);if(m){const v=m[1].trim().split(/\s+/).map(Number);if(v.length>=4)col=v.slice(1,4);}
    m=eng.match(/\/Justification (\d)/);if(m)just=+m[1];
    try{
      const fi=(eng.match(/\/Font (\d+)/)||[0,0])[1];
      const fs=eng.indexOf('/FontSet');
      if(fs>=0){
        const names=[];const re=/\/Name \(/g;re.lastIndex=fs;let mm;
        while((mm=re.exec(eng))&&names.length<=+fi){
          let i=re.lastIndex,bytes=[];
          while(i<eng.length&&eng[i]!==')'){let c=eng.charCodeAt(i);if(c===92){i++;c=eng.charCodeAt(i);if(c===110)c=10;else if(c===114)c=13;}bytes.push(c);i++;}
          let st=0;if(bytes[0]===0xFE&&bytes[1]===0xFF)st=2;let t='';for(let k=st;k+1<bytes.length;k+=2)t+=String.fromCharCode(bytes[k]<<8|bytes[k+1]);
          names.push(t);
        }
        font=names[+fi]||names[0]||'';
      }
      m=eng.match(/\/FauxBold (true|false)/);bold=!!(m&&m[1]==='true');m=eng.match(/\/FauxItalic (true|false)/);ital=!!(m&&m[1]==='true');
    }catch(e){}
  }
  const sc=Math.hypot(tr[0],tr[1])||1;
  return {font,bold,ital,text:txt.replace(/\r\n?/g,'\n').replace(/\u0003/g,'\n'),size:(size||24)*sc,col,just,x:tr[4],y:tr[5]};
}
function parseFx(buf,off,len){
  try{
    const dp=descParser(buf.slice(off,off+len));dp.at(8);const o=dp.obj();
    if(o.masterFXSwitch===false)return null;
    const g=(c,k)=>c&&c[k.padEnd(4,' ')];
    const rgb=c=>{if(!c)return null;const v=[g(c,'Rd'),g(c,'Grn'),g(c,'Bl')];if(v.some(x=>x==null))return null;return '#'+v.map(x=>Math.max(0,Math.min(255,Math.round(x))).toString(16).padStart(2,'0')).join('');};
    const on=e=>e&&e.enab!==false;
    const fx={};
    const sh=o.DrSh;
    if(on(sh)){
      const a=(sh.lagl??120)*Math.PI/180,dist=sh.Dstn??5;
      fx.sh={dx:-Math.cos(a)*dist,dy:Math.sin(a)*dist,b:sh.blur??5,o:(sh.Opct??75)/100,c:rgb(g(sh,'Clr'))||'#000000'};
    }else if(on(o.OrGl)){
      const q=o.OrGl;fx.sh={dx:0,dy:0,b:(q.blur??5)*1.5,o:(q.Opct??75)/100,c:rgb(g(q,'Clr'))||'#ffffff'};
    }
    const B={};
    if(on(o.SoFi))B.so={c:rgb(g(o.SoFi,'Clr'))||'#ff0000',o:(o.SoFi.Opct??100)/100};
    if(on(o.GrFl)){
      const q=o.GrFl,gr=q.Grad||{},cl=(gr.Clrs||[]).map(c=>({l:(c.Lctn??0)/4096,c:rgb(g(c,'Clr'))||'#000000'}));
      if(cl.length>=2)B.go={o:(q.Opct??100)/100,ang:q.Angl??90,type:q.Type||'Lnr',rev:!!q.Rvrs,stops:cl};
    }
    if(on(o.IrSh)){const q=o.IrSh,a=(q.lagl??120)*Math.PI/180,d=q.Dstn??5;B.is={dx:-Math.cos(a)*d,dy:Math.sin(a)*d,b:q.blur??5,o:(q.Opct??75)/100,c:rgb(g(q,'Clr'))||'#000000'};}
    if(on(o.IrGl)){const q=o.IrGl;B.ig={b:q.blur??5,o:(q.Opct??75)/100,c:rgb(g(q,'Clr'))||'#ffffff'};}
    if(on(o.ebbl)){const q=o.ebbl,a=(q.lagl??120)*Math.PI/180;B.bv={ax:Math.cos(a),ay:-Math.sin(a),size:q.blur??5,soft:q.Sftn??0,hc:rgb(q.hglC)||'#ffffff',ho:(q.hglO??75)/100,sc:rgb(q.sdwC)||'#000000',so:(q.sdwO??75)/100,down:q.bvlD==='Dwn'||q.bvlD==='Dw'};}
    if(on(o.patternFill)){const q=o.patternFill,pt=q.Ptrn||{};B.pf={o:(q.Opct??100)/100,id:pt.Idnt||'',name:pt['Nm  ']||'',sc:q['Scl ']??100};}
    if(on(o.ChFX)){const q=o.ChFX,a=(q.lagl??19)*Math.PI/180,d=q.Dstn??11;B.sa={dx:-Math.cos(a)*d,dy:Math.sin(a)*d,b:q.blur??14,o:(q.Opct??50)/100,c:rgb(g(q,'Clr'))||'#000000',inv:q.Invr!==false};}
    if(on(o.FrFX)){const q=o.FrFX;B.st={sz:q['Sz  ']??3,pos:q.Styl||'OutF',c:rgb(g(q,'Clr'))||'#000000',o:(q.Opct??100)/100};}
    if(Object.keys(B).length)fx.bake=B;
    return (fx.sh||fx.bake)?fx:null;
  }catch(e){console.warn('lfx2',e);return null;}
}
/* ---------- প্যাটার্ন (Pattern Overlay এর জন্য) ---------- */
function parsePatterns(buf,off,len,out){
  const d=new DataView(buf);let q=off;const end=off+len;
  while(q+40<end){
    const plen=u32(d,q),pend=q+4+plen;if(plen<40||pend>end)break;
    let c=q+4;c+=4;const pm=u32(d,c);c+=4;c+=4;
    const nn=u32(d,c);c+=4;let name='';for(let i=0;i<nn;i++)name+=String.fromCharCode(u16(d,c+i*2));c+=nn*2;name=name.replace(/\0+$/,'');
    const il=d.getUint8(c);const id=new TextDecoder('latin1').decode(new Uint8Array(buf,c+1,il));c+=1+il;
    if(pm===2)c+=768;
    c+=8; // VMAL version, length
    const top=d.getInt32(c),left=d.getInt32(c+4),bot=d.getInt32(c+8),rig=d.getInt32(c+12);c+=16;c+=4;
    const arrs=[];
    while(c+4<=pend){
      const wr=u32(d,c);c+=4;if(!wr)continue;
      const al=u32(d,c);c+=4;if(al<23)break;
      const a0=c;const dep=u32(d,c);const rt=d.getInt32(c+4),rl=d.getInt32(c+8),rb=d.getInt32(c+12),rr=d.getInt32(c+16);
      const comp=d.getUint8(c+22),pl=al-23,w=rr-rl,h=rb-rt;
      if(w>0&&h>0&&dep===8){
        const data=new Uint8Array(buf,c+23,pl);
        let raw;
        if(comp===0)raw=data.slice(0,w*h);
        else if(comp===1)raw=unpackRLE(data,h,w,2);
        if(raw)arrs.push({w,h,raw});
      }
      c=a0+al;
    }
    const nc=pm===1?1:3;
    if(arrs.length>=nc){
      const w=arrs[0].w,h=arrs[0].h,tile=newCv(w,h),x=tile.getContext('2d'),im=x.createImageData(w,h);
      for(let i=0;i<w*h;i++){im.data[i*4]=arrs[0].raw[i];im.data[i*4+1]=arrs[nc===1?0:1].raw[i];im.data[i*4+2]=arrs[nc===1?0:2].raw[i];im.data[i*4+3]=255;}
      x.putImageData(im,0,0);
      out[id]=tile;out['name:'+name]=tile;
    }
    q=(pend+3)&~3;
  }
}
/* ---------- মূল PSD পার্সার ---------- */
async function parsePSD(buf){
  const d=new DataView(buf);
  if(d.getUint32(0)!==0x38425053)throw new Error('এটা PSD ফাইল নয়');
  const ver=u16(d,4);if(ver!==1&&ver!==2)throw new Error('PSD ভার্সন বোঝা যায়নি');
  const big=ver===2,cb=big?4:2;
  const len8=o=>big?Number(d.getBigUint64(o)):u32(d,o),sz8=big?8:4;
  const nch=u16(d,12),H=u32(d,14),W=u32(d,18),depth=u16(d,22),mode=u16(d,24);
  if(!(depth===1&&mode===0)&&![8,16,32].includes(depth))throw new Error('এই বিট-ডেপথ ('+depth+') সাপোর্টেড নয়');
  if(![0,1,2,3,4,7,8,9].includes(mode))throw new Error('এই কালার মোড সাপোর্টেড নয়');
  let p=26;const cmLen=u32(d,p);p+=4;
  let pal=null;if(mode===2&&cmLen>=768)pal=new Uint8Array(buf,p,768);
  p+=cmLen;p+=4+u32(d,p);
  const lmLen=len8(p);p+=sz8;const lmEnd=p+lmLen;
  const layers=[],patterns={};
  async function layerInfo(lp,end){
    let cnt=Math.abs(i16(d,lp));lp+=2;const arr=[];
    for(let i=0;i<cnt;i++){
      const L={top:d.getInt32(lp),left:d.getInt32(lp+4),bottom:d.getInt32(lp+8),right:d.getInt32(lp+12)};lp+=16;
      const nc=u16(d,lp);lp+=2;L.ch=[];
      for(let c=0;c<nc;c++){L.ch.push({id:i16(d,lp),len:len8(lp+2)});lp+=2+sz8;}
      lp+=4;L.blend=String.fromCharCode(d.getUint8(lp),d.getUint8(lp+1),d.getUint8(lp+2),d.getUint8(lp+3));lp+=4;
      L.op=d.getUint8(lp)/255;lp+=2;
      L.vis=!(d.getUint8(lp)&2);lp+=2;
      const exLen=u32(d,lp);lp+=4;const exEnd=lp+exLen;let q=lp;
      const mLen=u32(d,q);
      if(mLen>=20){L.mask={t:d.getInt32(q+4),l:d.getInt32(q+8),b:d.getInt32(q+12),r:d.getInt32(q+16),def:d.getUint8(q+20),flags:mLen>=22?d.getUint8(q+21):0};}
      q+=4+mLen;q+=4+u32(d,q);
      const nl=d.getUint8(q);L.name=new TextDecoder('latin1').decode(new Uint8Array(buf,q+1,nl));q+=Math.ceil((nl+1)/4)*4;
      while(q+12<=exEnd){
        const key=String.fromCharCode(d.getUint8(q+4),d.getUint8(q+5),d.getUint8(q+6),d.getUint8(q+7));
        const big8=big&&BIG8.includes(key),ln=big8?Number(d.getBigUint64(q+8)):u32(d,q+8),dp=q+8+(big8?8:4);
        try{
          if(key==='luni'){const n=u32(d,dp);let s='';for(let k=0;k<n;k++)s+=String.fromCharCode(u16(d,dp+4+k*2));if(s)L.name=s.replace(/\0+$/,'');}
          else if(key==='lsct'||key==='lsdk'){L.sect=u32(d,dp);}
          else if(key==='TySh'){L.tx=parseTySh(buf,dp,ln);}
          else if(key==='lfx2'){L.fx=parseFx(buf,dp,ln);}
        }catch(e){console.warn('PSD '+key,e);}
        q=dp+ln+(ln&1);
      }
      lp=exEnd;arr.push(L);
    }
    for(const L of arr){
      L.data={};const w=L.right-L.left,h=L.bottom-L.top;
      for(const c of L.ch){
        if(c.len>=2){
          const comp=u16(d,lp);
          try{
            if(c.id>=-1&&w>0&&h>0)L.data[c.id]=await readChan(buf,lp+2,c.len-2,w,h,depth,comp,cb);
            else if(c.id===-2&&L.mask){const mw=L.mask.r-L.mask.l,mh=L.mask.b-L.mask.t;if(mw>0&&mh>0)L.data[-2]=await readChan(buf,lp+2,c.len-2,mw,mh,depth,comp,cb);}
          }catch(e){console.warn('PSD ch',e);}
        }
        lp+=c.len;
      }
    }
    return arr;
  }
  if(lmLen>0){
    let lp=p;const liLen=len8(lp);lp+=sz8;
    if(liLen>0)layers.push(...await layerInfo(lp,lp+liLen));
    let q=lp+liLen;if(q&1&&false)q++;
    // গ্লোবাল মাস্ক ইনফো, তারপর অ্যাডিশনাল ইনফো (16/32-bit এ লেয়ার এখানে থাকে)
    try{
      q=lp+liLen;const gm=u32(d,q);q+=4+gm;
      while(q+12<=lmEnd){
        const sig=d.getUint32(q);if(sig!==0x3842494D&&sig!==0x38423634)break;
        const key=String.fromCharCode(d.getUint8(q+4),d.getUint8(q+5),d.getUint8(q+6),d.getUint8(q+7));
        const big8=big&&BIG8.includes(key),ln=big8?Number(d.getBigUint64(q+8)):u32(d,q+8),dp=q+8+(big8?8:4);
        if(!layers.length&&(key==='Lr16'||key==='Lr32'||key==='Layr'))layers.push(...await layerInfo(dp,dp+ln));
        if(key==='Patt'||key==='Pat2'||key==='Pat3'){try{parsePatterns(buf,dp,ln,patterns);}catch(e){console.warn('pattern',e);}}
        const e0=dp+ln+(ln&1),e4=(dp+ln+3)&~3,ok=o=>o+4<=lmEnd&&(d.getUint32(o)===0x3842494D||d.getUint32(o)===0x38423634);
        q=ok(e0)?e0:ok(e4)?e4:lmEnd;
      }
    }catch(e){console.warn('PSD extra',e);}
    p=lmEnd;
  }
  return {W,H,depth,mode,nch,layers,imgOff:p,pal,cb,patterns};
}
/* কালার মোড → RGB */
function mkPix(mode,pal,nch){
  if(mode===7)mode=nch>=4?4:nch>=3?5:1;
  const clamp=v=>v<0?0:v>255?255:v;
  if(mode===3)return (ch,i,o)=>{o[0]=ch[0][i];o[1]=ch[1][i];o[2]=ch[2][i];};
  if(mode===1||mode===8)return (ch,i,o)=>{o[0]=o[1]=o[2]=ch[0][i];};
  if(mode===2)return (ch,i,o)=>{const k=ch[0][i];o[0]=pal?pal[k]:k;o[1]=pal?pal[256+k]:k;o[2]=pal?pal[512+k]:k;};
  if(mode===5)return (ch,i,o)=>{o[0]=ch[0][i];o[1]=ch[1][i];o[2]=ch[2][i];};
  if(mode===0)return (ch,i,o)=>{o[0]=o[1]=o[2]=ch[0][i];};
  if(mode===4)return (ch,i,o)=>{const k=ch[3][i];o[0]=ch[0][i]*k/255;o[1]=ch[1][i]*k/255;o[2]=ch[2][i]*k/255;};
  if(mode===9)return (ch,i,o)=>{
    const L=ch[0][i]*100/255,a=ch[1][i]-128,b=ch[2][i]-128;
    let fy=(L+16)/116,fx=fy+a/500,fz=fy-b/200;
    const f=t=>t*t*t>0.008856?t*t*t:(t-16/116)/7.787;
    const X=.9642*f(fx),Y=f(fy),Z=.8249*f(fz);
    let r=3.1339*X-1.6169*Y-.4906*Z,g=-.9785*X+1.9160*Y+.0333*Z,bl=.0720*X-.2290*Y+1.4057*Z;
    const gm=v=>clamp(Math.round((v<=0.0031308?12.92*v:1.055*Math.pow(Math.max(v,0),1/2.4)-.055)*255));
    o[0]=gm(r);o[1]=gm(g);o[2]=gm(bl);};
}
const NCOL={0:1,1:1,2:1,3:3,4:4,8:1,9:3};
const ncol=(m,n)=>m===7?(n>=4?4:n>=3?3:1):NCOL[m];
function layerCanvas(L,mode,pal,nch){
  const w=L.right-L.left,h=L.bottom-L.top;if(w<=0||h<=0)return null;
  const n=ncol(mode,nch),ch=[];for(let c=0;c<n;c++){if(!L.data[c])return null;ch.push(L.data[c]);}
  const cv=document.createElement('canvas');cv.width=w;cv.height=h;
  const x=cv.getContext('2d'),im=x.createImageData(w,h),o=im.data,A=L.data[-1],pix=mkPix(mode,pal,nch),t=[0,0,0];
  const M=L.mask&&!(L.mask.flags&2)&&L.data[-2]?L.mask:null,Md=M&&L.data[-2],mw=M?M.r-M.l:0;
  for(let i=0,N=w*h;i<N;i++){
    pix(ch,i,t);o[i*4]=t[0];o[i*4+1]=t[1];o[i*4+2]=t[2];
    let a=A?A[i]:255;
    if(M){const px=i%w+L.left-M.l,py=((i/w)|0)+L.top-M.t;
      const mv=(px>=0&&py>=0&&px<mw&&py<(M.b-M.t))?Md[py*mw+px]:M.def;a=a*mv/255;}
    o[i*4+3]=a;
  }
  x.putImageData(im,0,0);return cv;
}
async function composite(buf,P){
  const d=new DataView(buf),comp=u16(d,P.imgOff),W=P.W,H=P.H,n=ncol(P.mode,P.nch),db=P.depth/8;
  let p=P.imgOff+2;const planes=[];
  if(P.depth===1){ // Bitmap: প্রতি পিক্সেল ১ বিট (১ = কালো)
    const rb=Math.ceil(W/8);
    const raw=comp===0?new Uint8Array(buf,p,rb*H):unpackRLE(new Uint8Array(buf,p),H,rb,P.cb);
    const pl=new Uint8Array(W*H);
    for(let y=0;y<H;y++)for(let x=0;x<W;x++)pl[y*W+x]=((raw[y*rb+(x>>3)]>>(7-(x&7)))&1)?0:255;
    planes.push(pl);
  }
  else if(comp===0){for(let c=0;c<n;c++)planes.push(to8(new Uint8Array(buf,p+c*W*H*db,W*H*db).slice(),W,H,P.depth));}
  else if(comp===1){
    const cb=P.cb,tot=P.nch*H,lens=[];for(let i=0;i<tot;i++)lens.push(cb===2?u16(d,p+i*2):u32(d,p+i*4));
    let dp=p+tot*cb;
    for(let c=0;c<n;c++){
      const out=new Uint8Array(W*db*H);let o=0;
      for(let r=0;r<H;r++){const end=dp+lens[c*H+r];while(dp<end){const k=d.getUint8(dp++);if(k<128){for(let j=0;j<=k;j++)out[o++]=d.getUint8(dp++);}else if(k>128){const v=d.getUint8(dp++);for(let j=0;j<257-k;j++)out[o++]=v;}}dp=end;}
      planes.push(to8(out,W,H,P.depth));
    }
    // বাকি চ্যানেল বাদ
  }else throw new Error('compression '+comp);
  const cv=document.createElement('canvas');cv.width=W;cv.height=H;const x=cv.getContext('2d'),im=x.createImageData(W,H),pix=mkPix(P.mode,P.pal,P.nch),t=[0,0,0];
  for(let i=0;i<W*H;i++){pix(planes,i,t);im.data[i*4]=t[0];im.data[i*4+1]=t[1];im.data[i*4+2]=t[2];im.data[i*4+3]=255;}
  x.putImageData(im,0,0);return cv;
}

/* ---------- ইফেক্ট ছবির ভেতরে এঁকে দেওয়া (Overlay, Stroke, Inner Shadow/Glow, Bevel) ---------- */
function newCv(w,h){const c=document.createElement('canvas');c.width=w;c.height=h;return c;}
function copyCv(c){const n=newCv(c.width,c.height);n.getContext('2d').drawImage(c,0,0);return n;}
function tintCv(c,col){const n=copyCv(c),x=n.getContext('2d');x.globalCompositeOperation='source-in';x.fillStyle=col;x.fillRect(0,0,n.width,n.height);return n;}
function blurCv(c,px){if(px<=0.3)return c;const n=newCv(c.width,c.height),x=n.getContext('2d');x.filter='blur('+px+'px)';x.drawImage(c,0,0);return n;}
function shiftCv(c,dx,dy){const n=newCv(c.width,c.height);n.getContext('2d').drawImage(c,dx,dy);return n;}
function invCv(c){const n=newCv(c.width,c.height),x=n.getContext('2d');x.fillStyle='#000';x.fillRect(0,0,n.width,n.height);x.globalCompositeOperation='destination-out';x.drawImage(c,0,0);return n;}
function dilateCv(c,r){
  const n=newCv(c.width,c.height),x=n.getContext('2d');x.drawImage(c,0,0);
  r=Math.max(1,r);const rings=Math.max(1,Math.ceil(r/2));
  for(let k=1;k<=rings;k++){const rr=r*k/rings,steps=Math.max(8,Math.ceil(rr*3));for(let i=0;i<steps;i++){const a=i/steps*Math.PI*2;x.drawImage(c,Math.cos(a)*rr,Math.sin(a)*rr);}}
  return n;
}
function bakeFx(cv,B,pats){
  // বাইরের স্ট্রোকের জন্য ক্যানভাস বড় করা
  let m=0;if(B.st&&B.st.pos!=='InsF')m=Math.ceil(B.st.sz*(B.st.pos==='CtrF'?.5:1))+2;
  const W=cv.width+m*2,H=cv.height+m*2;
  const base=newCv(W,H);base.getContext('2d').drawImage(cv,m,m);
  const alpha=copyCv(base),out=base.getContext('2d');
  const paint=(layerCv,op)=>{ // layerCv কে base এর আকারের ভেতরে (source-atop) বসাই
    out.save();out.globalCompositeOperation='source-atop';out.globalAlpha=op;out.drawImage(layerCv,0,0);out.restore();
  };
  if(B.so){const t=tintCv(alpha,B.so.c);paint(t,B.so.o);}
  if(B.go){
    const g=B.go,x=newCv(W,H),cx=x.getContext('2d');let gr;
    const a=g.ang*Math.PI/180,dx=Math.cos(a),dy=-Math.sin(a),len=Math.abs(W*dx)+Math.abs(H*dy);
    if(g.type==='Rdl'||g.type==='Rdl '){gr=cx.createRadialGradient(W/2,H/2,0,W/2,H/2,Math.max(W,H)/2);}
    else gr=cx.createLinearGradient(W/2-dx*len/2,H/2-dy*len/2,W/2+dx*len/2,H/2+dy*len/2);
    const st=g.stops.slice().sort((p,q)=>p.l-q.l);
    st.forEach(q=>gr.addColorStop(Math.max(0,Math.min(1,g.rev?1-q.l:q.l)),q.c));
    cx.fillStyle=gr;cx.fillRect(0,0,W,H);
    const t=copyCv(x);paint(t,g.o);
  }
  if(B.pf&&pats){
    const tile=pats[B.pf.id]||pats['name:'+B.pf.name];
    if(tile){
      const k=Math.max(.05,B.pf.sc/100),tw=Math.max(1,Math.round(tile.width*k)),th=Math.max(1,Math.round(tile.height*k));
      const tc=newCv(tw,th);tc.getContext('2d').drawImage(tile,0,0,tw,th);
      const pc=newCv(W,H),px=pc.getContext('2d');px.fillStyle=px.createPattern(tc,'repeat');px.fillRect(0,0,W,H);
      paint(pc,B.pf.o);
    }
  }
  if(B.sa){
    const q=B.sa,a1=blurCv(shiftCv(alpha,q.dx,q.dy),q.b/2),a2=blurCv(shiftCv(alpha,-q.dx,-q.dy),q.b/2);
    const d1=a1.getContext('2d').getImageData(0,0,W,H).data,d2=a2.getContext('2d').getImageData(0,0,W,H).data;
    const sc=newCv(W,H),sx=sc.getContext('2d'),im=sx.createImageData(W,H),o=im.data;
    const r=parseInt(q.c.slice(1,3),16),g2=parseInt(q.c.slice(3,5),16),b2=parseInt(q.c.slice(5,7),16);
    for(let i=0;i<W*H;i++){let v=Math.abs(d1[i*4+3]-d2[i*4+3]);v=q.inv?255-v:v;o[i*4]=r;o[i*4+1]=g2;o[i*4+2]=b2;o[i*4+3]=v;}
    sx.putImageData(im,0,0);paint(sc,q.o);
  }
  if(B.is||B.ig){
    const q=B.is||{dx:0,dy:0,b:B.ig.b,o:B.ig.o,c:B.ig.c};
    const col=newCv(W,H),cx=col.getContext('2d');cx.fillStyle=q.c;cx.fillRect(0,0,W,H);
    cx.globalCompositeOperation='destination-out';cx.drawImage(blurCv(shiftCv(alpha,q.dx,q.dy),q.b/2),0,0);
    paint(col,q.o);
  }
  if(B.ig&&B.is){ // দুটোই থাকলে গ্লো আলাদা
    const q=B.ig,col=newCv(W,H),cx=col.getContext('2d');cx.fillStyle=q.c;cx.fillRect(0,0,W,H);
    cx.globalCompositeOperation='destination-out';cx.drawImage(blurCv(alpha,q.b/2),0,0);paint(col,q.o);
  }
  if(B.bv){
    const v=B.bv,d=Math.max(1,v.size*.5),sx=v.ax*d*(v.down?-1:1),sy=v.ay*d*(v.down?-1:1);
    const hl=copyCv(alpha),hx=hl.getContext('2d');hx.globalCompositeOperation='destination-out';hx.drawImage(alpha,-sx,-sy);
    const sd=copyCv(alpha),sdx=sd.getContext('2d');sdx.globalCompositeOperation='destination-out';sdx.drawImage(alpha,sx,sy);
    const sf=Math.max(.5,v.soft+v.size*.15);
    paint(blurCv(tintCv(hl,v.hc),sf),v.ho);paint(blurCv(tintCv(sd,v.sc),sf),v.so);
  }
  if(B.st){
    const q=B.st,s=q.sz;let ring;
    if(q.pos==='InsF'){ring=dilateCv(invCv(alpha),s);const x=ring.getContext('2d');x.globalCompositeOperation='destination-in';x.drawImage(alpha,0,0);}
    else if(q.pos==='CtrF'){ring=dilateCv(alpha,s/2);const x=ring.getContext('2d');x.globalCompositeOperation='destination-in';x.drawImage(dilateCv(invCv(alpha),s/2),0,0);}
    else{ring=dilateCv(alpha,s);const x=ring.getContext('2d');x.globalCompositeOperation='destination-out';x.drawImage(alpha,0,0);}
    const t=tintCv(ring,q.c);out.save();out.globalAlpha=q.o;out.drawImage(t,0,0);out.restore();
  }
  return {cv:base,m};
}
const hex=c=>'#'+c.map(v=>Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0')).join('');
function applyFx(s,L){
  if(L.blend&&BLEND[L.blend])s.bm=BLEND[L.blend];
  if(L.fx&&L.fx.sh){const f=L.fx.sh;s.shOn=true;s.shx=f.dx;s.shy=f.dy;s.shb=f.b;s.sho=f.o;s.shc=f.c;}
}
function famCandidates(ps){
  const b=cleanPs(String(ps).split('-')[0]);
  const sp=b.replace(/([a-z\d])([A-Z])/g,'$1 $2').replace(/([A-Z]+)([A-Z][a-z])/g,'$1 $2');
  return [...new Set([sp,b,sp.replace(/ MT$| PS$/,'')])].filter(x=>x.length>2);
}
function fontSheet(mmap){
  const old=document.getElementById('psdfonts');if(old)old.remove();
  const el=document.createElement('div');el.id='psdfonts';
  el.style.cssText='position:fixed;left:0;right:0;bottom:0;max-height:70vh;overflow:auto;z-index:99999;background:#1a1a26;color:#fff;border-radius:16px 16px 0 0;padding:14px;box-shadow:0 -8px 30px #000a;font:14px system-ui,sans-serif';
  const names=Object.keys(mmap);
  el.innerHTML='<div style="font-weight:700;font-size:16px;margin-bottom:6px">ফন্ট পাওয়া যায়নি ('+names.length+'টি)</div>'
   +'<div style="opacity:.8;margin-bottom:10px;line-height:1.5">PSD ফাইলের ভেতরে ফন্ট থাকে না, শুধু নাম থাকে। তাই লেখাগুলো এখন ছবি হিসেবে হুবহু দেখাচ্ছে। লেখা বদলাতে চাইলে নিচের যেকোনো উপায় নিন।</div>'
   +names.map((n,i)=>'<div style="display:flex;gap:8px;align-items:center;margin:6px 0;background:#262636;border-radius:10px;padding:8px"><div style="flex:1;min-width:0;word-break:break-all">'+n.replace(/[<>&]/g,'')+'</div><label style="background:#6c5ce7;border-radius:8px;padding:8px 10px;white-space:nowrap">📁 ফন্ট ফাইল দিন<input type="file" accept=".ttf,.otf,.woff,.woff2" data-pf="'+i+'" style="display:none"></label></div>').join('')
   +'<button id="pf-sub" style="width:100%;margin-top:8px;padding:12px;border-radius:10px;border:0;background:#2d2d44;color:#fff;font-size:14px">✏️ বিকল্প ফন্টে লেখা এডিট করুন (চেহারা একটু বদলাবে)</button>'
   +'<button id="pf-x" style="width:100%;margin-top:8px;padding:12px;border-radius:10px;border:0;background:#3a3a52;color:#fff;font-size:14px">বন্ধ করুন (ছবি হিসেবেই থাক)</button>';
  document.body.appendChild(el);
  const apply=(name,font)=>{(mmap[name]||[]).forEach(it=>{if(it.text){it.text.font=font;if(!it.baked){it.text.vis=it.vis;if(it.img)it.img.vis=false;}else{it.text.vis=false;}}});commit();fullRender();};
  el.addEventListener('change',async e=>{
    const t=e.target;if(!(t&&t.dataset&&t.dataset.pf!=null)||!t.files[0])return;
    const name=names[+t.dataset.pf],f=t.files[0];t.value='';
    try{
      const url=await new Promise((res,rej)=>{const r=new FileReader();r.onload=()=>res(r.result);r.onerror=rej;r.readAsDataURL(f);});
      const aid=addAsset(url);
      const ok=await registerFont(name,aid);
      if(!ok){toast('ফন্ট লোড হয়নি — .ttf / .otf দিন',3500);return;}
      doc.fonts=(doc.fonts||[]).filter(x=>x.name!==name);doc.fonts.push({name,aid});
      apply(name,name);
      const row=t.closest('div');row.style.opacity='.5';row.querySelector('label').textContent='✅ হয়েছে';
      toast('ফন্ট যোগ হয়েছে: '+name,2500);
    }catch(err){toast('ফন্ট যোগ ব্যর্থ',3000);}
  });
  el.querySelector('#pf-sub').onclick=()=>{names.forEach(n=>apply(n,'sans-serif'));toast('বিকল্প ফন্টে এডিটেবল হয়েছে। Text প্যানেল থেকে ফন্ট বদলাতে পারবেন',4500);el.remove();};
  el.querySelector('#pf-x').onclick=()=>el.remove();
}
const cleanPs=n=>String(n).replace(/[-_](Regular|Bold|Italic|BoldItalic|Medium|Light|Semibold|Black)$/i,'').replace(/MT$|PSMT$/,'').trim();
const normN=n=>String(n).toLowerCase().replace(/[^a-z0-9\u0980-\u09ff]/g,'');
function matchFont(ps){
  if(!ps)return null;
  const b=normN(String(ps).split('-')[0]);if(b.length<3)return null;
  let list=[];try{list=allFonts();}catch(e){}
  for(const f of list){const n=normN(f);if(n.length>=3&&['sansserif','serif','monospace','cursive'].indexOf(n)<0&&(n===b||b.startsWith(n)||n.startsWith(b)))return f;}
  return null;
}
window.openPSD=async function(file){
  try{
    toast('PSD পড়া হচ্ছে…',30000);
    const buf=await file.arrayBuffer();
    const P=await parsePSD(buf);
    if(P.W>16000||P.H>16000)throw new Error('ছবি খুব বড় (১৬০০০ পিক্সেলের বেশি)');
    try{if(doc.shapes.length&&window.__illustraStep2)await window.__illustraStep2.addVersion('অটো (PSD খোলার আগে)',true);}catch(e){}
    const oldF=(doc.fonts||[]).map(f=>({name:f.name,url:assets[f.aid]})).filter(f=>f.url);
    doc={w:P.W,h:P.H,ax:0,ay:0,bg:'#ffffff',bgOn:false,abLock:true,shapes:[],next:1,gnext:1,gnames:{},fonts:[],name:(file.name||'PSD').replace(/\.[^.]+$/,'').slice(0,30)};
    assets={};assetN=1;Object.keys(urlCache).forEach(k=>delete urlCache[k]);selIds=[];hist=[];hi=-1;
    oldF.forEach(f=>doc.fonts.push({name:f.name,aid:addAsset(f.url)})); // আপনার যোগ করা ফন্ট নতুন কাজেও থাকে
    const missing=new Set(),mmap={};
    // ফন্ট আগে থেকে খোঁজা: Google Fonts (শুধু ফন্টের নাম পাঠানো হয়, কোনো ছবি নয়)
    try{
      const need=[...new Set(P.layers.filter(l=>l.tx&&l.tx.font&&!matchFont(l.tx.font)).map(l=>l.tx.font))];
      for(let i=0;i<need.length&&navigator.onLine!==false;i++){
        toast('ফন্ট খোঁজা হচ্ছে ('+(i+1)+'/'+need.length+'): '+cleanPs(need[i]),12000);
        for(const cand of famCandidates(need[i])){
          let ok=false;
          try{ok=await Promise.race([window.__gfont?window.__gfont(cand,true):false,new Promise(r=>setTimeout(()=>r(false),9000))]);}catch(e){}
          if(ok)break;
        }
      }
    }catch(e){console.warn('gfont',e);}
    const stack=[];let added=0,texts=0,fxn=0;
    for(const L of P.layers){
      if(L.sect===3){stack.push({g:doc.gnext++});continue;}
      if(L.sect===1||L.sect===2){const t=stack.pop();if(t)doc.gnames[t.g]=(L.name||'Group').slice(0,30);continue;}
      const gid=stack.length?stack[stack.length-1].g:undefined;
      let cv=layerCanvas(L,P.mode,P.pal,P.nch),m=0,baked=false;
      if(cv&&L.fx&&L.fx.bake){try{const r=bakeFx(cv,L.fx.bake,P.patterns);cv=r.cv;m=r.m;baked=true;}catch(e){console.warn('bake',e);}}
      let img=null;
      if(cv){
        img=base('image',{x:L.left-m,y:L.top-m,w:cv.width,h:cv.height,aid:addAsset(cv.toDataURL('image/png'))});
        img.fillOn=false;img.sw=0;img.op=L.op;img.vis=L.vis;img.name=(L.name||'Layer').slice(0,24);
        if(gid)img.gid=gid;
      }
      if(L.tx&&L.tx.text&&L.tx.text.trim()){
        const T=L.tx,mf=matchFont(T.font);
        const editVis=!baked&&!!mf;               // ফন্ট আছে ও বাড়তি ইফেক্ট নেই → এডিটেবল টেক্সট দেখাবে
        if(!mf&&T.font){const cn=cleanPs(T.font);missing.add(cn);(mmap[cn]=mmap[cn]||[]).push({img,text:null,baked,vis:L.vis});}
        if(img){img.vis=L.vis&&!editVis;img.name=(img.name+(editVis?' (ছবি)':'')).slice(0,30);applyFx(img,L);doc.shapes.push(img);}
        const s=base('text',{x:T.x,y:T.y,text:T.text.slice(0,5000),size:Math.max(4,Math.round(T.size*10)/10),font:mf||(T.font?cleanPs(T.font):'sans-serif')});
        if(T.bold||/bold/i.test(T.font))s.fw='bold';if(T.ital||/italic|oblique/i.test(T.font))s.fi=true;
        s.sw=0;s.fillOn=true;s.grad=false;s.fill=T.col?hex(T.col.map(v=>v*255)):'#000000';
        if(T.just===1)s.ta='end';else if(T.just===2)s.ta='middle';
        s.op=L.op;s.vis=L.vis&&(editVis||!img);s.name=(L.name||'Text').slice(0,22)+((editVis||!img)?'':' (এডিটেবল)');if(gid)s.gid=gid;
        applyFx(s,L);if(L.fx)fxn++;
        if(!mf&&T.font){const arr=mmap[cleanPs(T.font)];if(arr)arr[arr.length-1].text=s;}
        doc.shapes.push(s);texts++;added++;continue;
      }
      if(img){applyFx(img,L);if(L.fx)fxn++;doc.shapes.push(img);added++;}
    }
    if(!added){
      const cv=await composite(buf,P);
      const s=base('image',{x:0,y:0,w:P.W,h:P.H,aid:addAsset(cv.toDataURL('image/png'))});
      s.fillOn=false;s.sw=0;s.name='PSD ছবি';doc.shapes.push(s);added=1;
    }
    commit();closeModal();fitView();fullRender();
    const hm=document.getElementById('home');if(hm)hm.remove();
    toast('PSD খোলা হয়েছে — '+added+'টি লেয়ার'+(texts?', '+texts+'টি এডিটেবল টেক্সট':'')+(fxn?', '+fxn+'টিতে ইফেক্ট':'')+(missing.size?' • ফন্ট নেই: '+[...missing].slice(0,4).join(', ')+' — Fonts থেকে যোগ করে PSD আবার খুলুন':''),missing.size?9000:5000);
    if(missing.size)fontSheet(mmap);
  }catch(e){console.warn(e);toast('PSD খোলা গেল না: '+(e.message||e),6000);}
};
const oi=window.importFile;
window.importFile=function(f,k){
  if(/\.(psd|psb)$/i.test(f.name||''))return window.openPSD(f);
  return oi.apply(this,arguments);
};
const oc=window.openProject;
window.openProject=function(f){
  const n=(f&&f.name)||'';
  if(/\.(psd|psb)$/i.test(n))return window.openPSD(f);
  if(/\.plp$/i.test(n))return toast('.plp ফরম্যাট এখনো সাপোর্টেড নয়',4000);
  return oc.apply(this,arguments);
};
function addBtn(){
  const home=document.getElementById('home');if(!home||home.querySelector('#hm-psd'))return;
  const lb=home.querySelector('#hm-open');if(!lb||!lb.parentNode)return;
  const l=document.createElement('label');l.className='btn filebtn';l.style.cssText='display:inline-block;margin-left:8px';
  l.innerHTML='🎨 PSD খুলুন<input type="file" id="hm-psd" accept=".psd,.psb,image/vnd.adobe.photoshop,application/octet-stream">';
  const lab=lb.parentNode;lab.parentNode.insertBefore(l,lab.nextSibling);
}
new MutationObserver(addBtn).observe(document.body,{childList:true});addBtn();
document.addEventListener('change',e=>{
  if(e.target&&e.target.id==='hm-psd'&&e.target.files&&e.target.files[0]){const f=e.target.files[0];e.target.value='';window.openPSD(f);}
});
})();

;
/* ==== pro38.js ==== */
/* pro38 (ধাপ ১): টাচ-ফ্রেন্ডলি সাইজ (৪৪–৪৮px), Back বাটন, স্টাইলাস থাকলে পাম রিজেকশন, পুল-টু-রিফ্রেশ বন্ধ */
(function(){
const st=document.createElement('style');
st.textContent=`
html,body{overscroll-behavior:none}
button,.btn,.mini,.ib,label.filebtn,select,.hm-chip{touch-action:manipulation}
/* হেডার: বাটন ৪৪×৪৮, জায়গা না হলে পাশে স্ক্রল; দরকারি বাটন আগে */
header{overflow-x:auto!important;overflow-y:hidden;scrollbar-width:none;gap:4px!important;padding:5px 6px!important}
header::-webkit-scrollbar{display:none}
header .ib{width:44px!important;min-width:44px;height:48px!important;flex:none;font-size:18px!important}
header .logo{flex:none;font-size:16px!important;margin-right:4px!important}
#b-undo{order:1}#b-redo{order:2}#b-layers{order:3}#b-file{order:4}#b-export{order:4}#b-del{order:5}#b-snap{order:6}#b-guides{order:7}#b-hist{order:8}#b-lock{order:9}#b-paths{order:10}
/* বাটন ও প্যানেল */
.mini{min-width:44px!important;min-height:44px!important;width:auto}
.btn,.btn.sm,.floatbar button,#selbar button,#selbar .btn{min-height:44px!important}
#bars button{min-height:44px}
.keyswatch{width:40px!important;height:40px!important}
input[type=checkbox]{width:24px!important;height:24px!important}
select,.sz-sel,#sheet select{min-height:44px}
.layer .btns{gap:6px!important}
#tools button{min-height:48px}
`;
document.head.appendChild(st);

/* ---------- Back বাটন: আগে প্যানেল/শিট বন্ধ, তারপর সিলেকশন বাদ, তারপর দুবার চাপলে বের ---------- */
let guard=false,exitArm=0;
const $=id=>document.getElementById(id);
function closeTop(){
  if(window.__isoActive&&window.__isoActive()&&!document.getElementById('psdfonts')&&!(document.getElementById('modal')||{classList:{contains:()=>false}}).classList.contains('show')){window.__isoExit();return true;}
  const f=$('psdfonts');if(f){f.remove();return true;}
  const a=$('alp');if(a&&a.classList.contains('show')){a.classList.remove('show');return true;}
  const m=$('modal');if(m&&m.classList.contains('show')){try{closeModal();}catch(e){m.classList.remove('show');}return true;}
  const fl=$('flyout');if(fl&&fl.classList.contains('show')){try{closeFlyout();}catch(e){fl.classList.remove('show');}return true;}
  const h=$('home');if(h&&typeof doc!=='undefined'&&doc.shapes.length){h.remove();return true;}
  return false;
}
function ensureGuard(){if(guard)return;try{history.pushState({ill:1},'');guard=true;}catch(e){}}
document.addEventListener('pointerdown',ensureGuard,true);
window.addEventListener('popstate',()=>{
  guard=false;
  if(closeTop())return;
  try{if(typeof selIds!=='undefined'&&selIds.length){selIds=[];fullRender();return;}}catch(e){}
  try{if(typeof tool!=='undefined'&&tool!=='select'){setTool('select');return;}}catch(e){}
  const now=Date.now();
  if(now-exitArm<2200){history.back();return;}
  exitArm=now;toast('আবার Back চাপলে বের হবে',2000);
});

/* ---------- পাম রিজেকশন: স্টাইলাস ব্যবহার হচ্ছে বুঝলে, আঁকার টুলে হাতের টাচ উপেক্ষা ---------- */
let lastPen=0;
const DRAW=()=>{try{return ['pen','pencil','brush','blob','eraser','callig','line',...(typeof BRUSH_TOOLS!=='undefined'?BRUSH_TOOLS:[])].includes(tool);}catch(e){return false;}};
['pointerover','pointermove','pointerdown','pointerup'].forEach(t=>window.addEventListener(t,e=>{if(e.pointerType==='pen')lastPen=Date.now();},true));
window.addEventListener('pointerdown',e=>{
  if(e.pointerType!=='touch')return;
  if(Date.now()-lastPen<1200&&DRAW()&&e.target&&e.target.closest&&e.target.closest('#cv')){
    e.stopImmediatePropagation();e.preventDefault();
  }
},true);
window.__illustraT38={closeTop};
})();

;
/* ==== pro39.js ==== */
/* pro39 (ধাপ ২): শুধু যে শেপ বদলেছে সেটাই আবার আঁকা (পুরো SVG নতুন করে বানানো নয়) → বড় ডকুমেন্টে দ্রুত */
(function(){
const NS='http://www.w3.org/2000/svg';
const cache=new Map();
window.__patchShapes=function(list){
  const seen=new Set(),want=[];
  for(const s of list){
    const str=renderShape(s);
    let c=cache.get(s.id);
    if(!c||c.str!==str){
      const t=document.createElementNS(NS,'g');t.innerHTML=str;
      const nodes=[...t.childNodes];
      if(c)c.nodes.forEach(n=>{if(n.parentNode)n.parentNode.removeChild(n);});
      c={str,nodes};cache.set(s.id,c);
    }
    seen.add(s.id);for(const n of c.nodes)want.push(n);
  }
  for(const [id,c] of cache){if(!seen.has(id)){c.nodes.forEach(n=>{if(n.parentNode)n.parentNode.removeChild(n);});cache.delete(id);}}
  let ref=shapesG.firstChild;
  for(const n of want){if(n===ref)ref=ref.nextSibling;else shapesG.insertBefore(n,ref);}
  while(ref){const nx=ref.nextSibling;shapesG.removeChild(ref);ref=nx;}
};
window.__patchReset=()=>{cache.clear();shapesG.innerHTML='';window.__lastDefs=null;};
})();

;
/* ==== pro40.js ==== */
/* pro40 (ধাপ ৩): Live Corner, Isolation Mode, Transform Each, Repeat (Radial/Grid/Mirror), Symmetry ড্র */
(function(){
const $=id=>document.getElementById(id);
const NS='http://www.w3.org/2000/svg';
const st=document.createElement('style');
st.textContent=`.p40 label{display:flex;align-items:center;gap:8px;margin:8px 0;font-size:13px}.p40 label span{width:92px;flex:none;color:#b8b8d0}.p40 input[type=range]{flex:1}.p40 input[type=number]{width:78px;background:#12121a;color:#fff;border:1px solid #3a3a55;border-radius:8px;padding:8px}.p40 .row2{display:flex;gap:8px;flex-wrap:wrap;margin:8px 0}.p40 .chip{padding:10px 14px;border-radius:10px;background:#262637;border:1px solid #3a3a55;color:#fff}.p40 .chip.on{background:#6c5ce7;border-color:#8a7dff}
#isochip{position:fixed;top:64px;left:50%;transform:translateX(-50%);z-index:60;background:#6c5ce7;color:#fff;border-radius:20px;padding:8px 14px;font-size:13px;display:none;box-shadow:0 4px 14px #0008}#isochip.show{display:block}`;
document.head.appendChild(st);
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p40">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};
const closeM=()=>{try{closeModal();}catch(e){$('modal').classList.remove('show');}};
const rnd=()=>Math.random()*2-1;
const lock=s=>s.lock||!s.vis;

/* ================= Live Corner (রেক্ট) ================= */
const inv=M=>{const d=M[0]*M[3]-M[1]*M[2];if(Math.abs(d)<1e-9)return null;return [M[3]/d,-M[1]/d,-M[2]/d,M[0]/d,(M[2]*M[5]-M[3]*M[4])/d,(M[1]*M[4]-M[0]*M[5])/d];};
const ap=(M,x,y)=>M?[M[0]*x+M[2]*y+M[4],M[1]*x+M[3]*y+M[5]]:[x,y];
let lcDrag=null;
function lcTarget(){
  if(typeof tool==='undefined'||tool!=='select'||selIds.length!==1)return null;
  const s=byId(selIds[0]);return s&&s.type==='rect'&&!s.lock&&s.vis?s:null;
}
const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  try{
    // সিমেট্রি অক্ষ
    if(sym.mode){
      const cx=doc.ax+doc.w/2,cy=doc.ay+doc.h/2,z=view.z,g=document.createElementNS(NS,'g');g.setAttribute('pointer-events','none');
      const ln=(x1,y1,x2,y2)=>`<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="#ff4fa3" stroke-width="${1.5/z}" stroke-dasharray="${6/z} ${4/z}"/>`;
      let h='';
      if(sym.mode==='v'||sym.mode==='vh')h+=ln(cx,doc.ay,cx,doc.ay+doc.h);
      if(sym.mode==='h'||sym.mode==='vh')h+=ln(doc.ax,cy,doc.ax+doc.w,cy);
      if(sym.mode[0]==='r'){const n=+sym.mode.slice(1);for(let i=0;i<n;i++){const a=i*Math.PI/n;h+=ln(cx-Math.cos(a)*doc.w,cy-Math.sin(a)*doc.w,cx+Math.cos(a)*doc.w,cy+Math.sin(a)*doc.w);}}
      g.innerHTML=h;over.appendChild(g);
    }
    // Live Corner হ্যান্ডেল
    const s=lcTarget();if(!s)return;
    const z=view.z,M=s.m||[1,0,0,1,0,0],mr=Math.min(s.w,s.h)/2;
    const rr=Math.max(0,Math.min(s.r||0,mr)),px=Math.max(rr,26/z);
    if(s.w*z<52)return;
    const [hx,hy]=ap(M,s.x+Math.min(px,s.w-22/z),s.y);
    const g=document.createElementNS(NS,'g');
    g.innerHTML=`<circle data-lc="1" cx="${hx}" cy="${hy}" r="${18/z}" fill="transparent" pointer-events="all"/><circle cx="${hx}" cy="${hy}" r="${9/z}" fill="#ffb300" stroke="#fff" stroke-width="${2/z}" pointer-events="none"/>`;
    over.appendChild(g);
  }catch(e){console.warn('p40 overlay',e);}
};
const ptOf=e=>{const r=$('cv').getBoundingClientRect();return {x:(e.clientX-r.left-view.x)/view.z,y:(e.clientY-r.top-view.y)/view.z};};
document.addEventListener('pointerdown',e=>{
  const t=e.target;if(!(t&&t.dataset&&t.dataset.lc))return;
  const s=lcTarget();if(!s)return;
  e.stopImmediatePropagation();e.preventDefault();
  lcDrag={s,pid:e.pointerId,iM:inv(s.m||[1,0,0,1,0,0])};
},true);
window.addEventListener('pointermove',e=>{
  if(!lcDrag)return;e.stopImmediatePropagation();e.preventDefault();
  const s=lcDrag.s,p=ptOf(e),[lx]=ap(lcDrag.iM,p.x,p.y);
  s.r=Math.round(Math.max(0,Math.min(Math.min(s.w,s.h)/2,lx-s.x))*10)/10;
  render();toast('কোণা: '+s.r+' px',800);
},true);
window.addEventListener('pointerup',e=>{if(!lcDrag)return;lcDrag=null;commit();fullRender();},true);
window.addEventListener('pointercancel',()=>{if(lcDrag){lcDrag=null;commit();fullRender();}},true);

/* ---- পাথ/পলিগনের কোণা গোল (Round Corners) ---- */
const ZERO=(n,k)=>{const a=n[k==='i'?'ix':'ox'],b=n[k==='i'?'iy':'oy'];return a==null||(Math.abs(a-n.x)<1e-6&&Math.abs(b-n.y)<1e-6);};
function roundNodes(nodes,closed,R){
  const N=nodes.length,out=[];
  for(let i=0;i<N;i++){
    const n=nodes[i],p=nodes[(i-1+N)%N],q=nodes[(i+1)%N];
    const edge=(closed||(i>0&&i<N-1));
    const straightIn=ZERO(n,'i')&&ZERO(p,'o'),straightOut=ZERO(n,'o')&&ZERO(q,'i');
    if(!edge||!straightIn||!straightOut||R<=0){out.push(n);continue;}
    const ax=p.x-n.x,ay=p.y-n.y,bx=q.x-n.x,by=q.y-n.y,la=Math.hypot(ax,ay),lb=Math.hypot(bx,by);
    if(la<1e-6||lb<1e-6){out.push(n);continue;}
    const ux=ax/la,uy=ay/la,vx=bx/lb,vy=by/lb;
    const cos=Math.max(-1,Math.min(1,ux*vx+uy*vy)),th=Math.acos(cos); // কোণ
    if(th<0.05||th>Math.PI-0.05){out.push(n);continue;}
    const phi=Math.PI-th,tanh=Math.tan(th/2);
    let d=R/tanh;d=Math.min(d,la*(closed||i>1?.5:1),lb*(closed||i<N-2?.5:1));
    const rho=d*tanh,hl=(4/3)*Math.tan(phi/4)*rho;
    const P1={x:n.x+ux*d,y:n.y+uy*d},P2={x:n.x+vx*d,y:n.y+vy*d};
    out.push({x:P1.x,y:P1.y,ix:P1.x,iy:P1.y,ox:P1.x-ux*hl,oy:P1.y-uy*hl,smooth:false});
    out.push({x:P2.x,y:P2.y,ix:P2.x-vx*hl,iy:P2.y-vy*hl,ox:P2.x,oy:P2.y,smooth:false});
  }
  return out;
}
function applyRound(R){
  let n=0;
  getSels().forEach(s=>{
    if(s.lock)return;
    if(s.type==='rect'){s.r=Math.min(R,Math.min(s.w,s.h)/2);n++;return;}
    if(s.type==='poly'||s.type==='line'){try{toPath(s);}catch(e){return;}}
    if(s.type==='path'&&s.nodes&&s.nodes.length>2){s.nodes=roundNodes(s.nodes,!!s.closed,R);n++;}
  });
  commit();fullRender();return n;
}

/* ================= Isolation Mode ================= */
let iso=null,isoKnown=null;
const chip=document.createElement('div');chip.id='isochip';chip.innerHTML='🔍 Isolation — <b style="text-decoration:underline">বের হন ✕</b>';document.body.appendChild(chip);
chip.onclick=()=>exitIso();
window.__isoActive=()=>!!iso;window.__isoExit=()=>exitIso();
function enterIso(){
  const sels=getSels(),g=sels.length&&sels.every(s=>s.gid&&s.gid===sels[0].gid)?sels[0].gid:null;
  if(!g){toast('আগে একটা গ্রুপ সিলেক্ট করুন',2200);return;}
  iso=g;isoKnown=new Set(doc.shapes.map(s=>s.id));selIds=[];chip.classList.add('show');
  chip.firstChild.textContent='🔍 Isolation: '+((doc.gnames&&doc.gnames[g])||('Group '+g))+' — ';
  fullRender();toast('গ্রুপের ভেতরে ঢুকেছেন — অন্য সব ঝাপসা ও লক',2600);
}
function exitIso(){
  if(!iso)return;iso=null;isoKnown=null;chip.classList.remove('show');
  shapesG.querySelectorAll('[data-isod]').forEach(n=>{n.style.opacity='';n.style.pointerEvents='';n.removeAttribute('data-isod');});
  fullRender();toast('Isolation থেকে বের হয়েছেন',1500);
}
const oe=window.expandGroup;
window.expandGroup=function(id){if(iso){const s=byId(id);if(s&&s.gid===iso)return [id];}return oe.apply(this,arguments);};
const rr0=window.render;
window.render=function(){
  rr0.apply(this,arguments);
  if(!iso)return;
  try{doc.shapes.forEach(s=>{const el=$('s'+s.id);if(!el)return;if(s.gid===iso){if(el.dataset.isod){el.style.opacity='';el.style.pointerEvents='';el.removeAttribute('data-isod');}}else{el.style.opacity='.22';el.style.pointerEvents='none';el.setAttribute('data-isod','1');}});}catch(e){}
};

/* ================= commit আটকে: Isolation এ নতুন শেপ গ্রুপে + Symmetry কপি ================= */
const sym={mode:null};
const SYMS=[null,'v','h','vh','r4','r6','r8','r12'];
const SYMN={v:'ডান-বাম আয়না',h:'উপর-নিচ আয়না',vh:'চার দিক আয়না',r4:'রেডিয়াল ×৪',r6:'রেডিয়াল ×৬',r8:'রেডিয়াল ×৮',r12:'রেডিয়াল ×১২'};
let startNext=Infinity,inSym=false;
const DRAWT=['pen','pencil','brush','blob','callig','line','rect','ellipse','poly','star'];
function symMats(){
  const cx=doc.ax+doc.w/2,cy=doc.ay+doc.h/2,m=sym.mode,L=[];
  const fv=scaleAbout(cx,0,-1,1),fh=scaleAbout(0,cy,1,-1);
  if(m==='v')L.push(fv);else if(m==='h')L.push(fh);else if(m==='vh')L.push(fv,fh,mul(fv,fh));
  else if(m&&m[0]==='r'){const n=+m.slice(1);for(let i=1;i<n;i++)L.push(rotAbout(i*360/n,cx,cy));}
  return L;
}
document.addEventListener('pointerdown',e=>{try{if(e.target&&e.target.closest&&e.target.closest('#cv')){startNext=(sym.mode&&DRAWT.includes(tool))?doc.next:Infinity;}}catch(err){}},true);
const oc=window.commit;
window.commit=function(){
  try{
    if(iso){doc.shapes.forEach(s=>{if(!s.gid&&!isoKnown.has(s.id)){s.gid=iso;}isoKnown.add(s.id);});}
    if(sym.mode&&!inSym&&startNext!==Infinity){
      const fresh=doc.shapes.filter(s=>s.id>=startNext&&!s.symc&&['path','line','rect','ellipse','poly'].includes(s.type));
      if(fresh.length){
        inSym=true;const Ms=symMats();
        fresh.forEach(s=>{
          const at=doc.shapes.indexOf(s);const copies=[];
          Ms.forEach(M=>{const c=clone(s);c.id=doc.next++;c.name=(s.name||'')+' ◐';c.symc=1;try{xformS(c,M);}catch(e){}copies.push(c);});
          doc.shapes.splice(at+1,0,...copies);
        });
        inSym=false;startNext=Infinity;
      }
    }
  }catch(e){inSym=false;console.warn('p40 commit',e);}
  return oc.apply(this,arguments);
};

/* ================= Transform Each ================= */
function teDialog(){
  if(!getSels().length){toast('আগে শেপ সিলেক্ট করুন',2000);return;}
  open(`<h3>Transform Each <button class="mini" id="m-close">✕</button></h3>
  <div class="muted" style="margin-bottom:6px">সিলেক্ট করা প্রতিটি শেপ নিজের মাঝ বরাবর আলাদাভাবে বদলাবে।</div>
  <label><span>স্কেল আড়াআড়ি %</span><input type="range" id="te-sx" min="10" max="300" value="100"><b id="te-sxv" style="width:44px">100</b></label>
  <label><span>স্কেল লম্বালম্বি %</span><input type="range" id="te-sy" min="10" max="300" value="100"><b id="te-syv" style="width:44px">100</b></label>
  <label><span>সরানো ডানে (px)</span><input type="number" id="te-mx" value="0"></label>
  <label><span>সরানো নিচে (px)</span><input type="number" id="te-my" value="0"></label>
  <label><span>ঘোরানো (°)</span><input type="range" id="te-r" min="-180" max="180" value="0"><b id="te-rv" style="width:44px">0</b></label>
  <label><span>এলোমেলো (Random)</span><input type="checkbox" id="te-rand"></label>
  <button class="btn pri" id="te-go" style="width:100%;height:48px">প্রয়োগ করুন</button>`);
}
function teApply(){
  const v=id=>+($(id).value)||0,rand=$('te-rand').checked;
  const sx=v('te-sx')/100,sy=v('te-sy')/100,mx=v('te-mx'),my=v('te-my'),ro=v('te-r');
  getSels().forEach(s=>{
    if(s.lock)return;const b=bboxOf(s);if(!b)return;const cx=b.x+b.w/2,cy=b.y+b.h/2;
    const k=rand?Math.random():1,sgn=rand?rnd():1;
    const fx=rand?1+(sx-1)*k:sx,fy=rand?1+(sy-1)*Math.random():sy;
    let M=scaleAbout(cx,cy,fx,fy);
    M=mul(rotAbout(rand?ro*sgn:ro,cx,cy),M);
    M=mul(Tr(rand?mx*rnd():mx,rand?my*rnd():my),M);
    xformS(s,M);
  });
  commit();fullRender();closeM();toast('Transform Each হয়েছে',1800);
}

/* ================= Repeat ================= */
let rep={type:'radial'};
function repDialog(){
  if(!getSels().length){toast('আগে শেপ সিলেক্ট করুন',2000);return;}
  const T=rep.type;
  open(`<h3>Repeat <button class="mini" id="m-close">✕</button></h3>
  <div class="row2"><button class="chip ${T==='radial'?'on':''}" data-rt="radial">⟳ Radial</button><button class="chip ${T==='grid'?'on':''}" data-rt="grid">▦ Grid</button><button class="chip ${T==='mirror'?'on':''}" data-rt="mirror">⟷ Mirror</button></div>
  ${T==='radial'?`<label><span>কপি (মোট)</span><input type="number" id="rp-n" value="${rep.n||8}" min="2" max="72"></label>
   <label><span>কেন্দ্র</span><select id="rp-c"><option value="sel">শেপের কেন্দ্র থেকে সরে</option><option value="ab">আর্টবোর্ডের কেন্দ্র</option></select></label>
   <label><span>কপি ঘুরবে</span><input type="checkbox" id="rp-rot" checked></label>`:''}
  ${T==='grid'?`<label><span>কলাম</span><input type="number" id="rp-cols" value="${rep.cols||3}" min="1" max="30"></label>
   <label><span>সারি</span><input type="number" id="rp-rows" value="${rep.rows||3}" min="1" max="30"></label>
   <label><span>ফাঁক আড়াআড়ি</span><input type="number" id="rp-gx" value="${rep.gx??20}"></label>
   <label><span>ফাঁক লম্বালম্বি</span><input type="number" id="rp-gy" value="${rep.gy??20}"></label>`:''}
  ${T==='mirror'?`<label><span>অক্ষ</span><select id="rp-ax"><option value="v">ডান-বাম</option><option value="h">উপর-নিচ</option><option value="vh">চার দিক</option></select></label>
   <label><span>অক্ষের জায়গা</span><select id="rp-c"><option value="ab">আর্টবোর্ডের মাঝ</option><option value="sel">শেপের কিনারা</option></select></label>`:''}
  <div class="muted" style="margin:6px 0">মূল শেপ থাকবে, নতুন কপি যোগ হবে। ভুল হলে Undo।</div>
  <button class="btn pri" id="rp-go" style="width:100%;height:48px">তৈরি করুন</button>`);
}
function repApply(){
  const sels=getSels().filter(s=>!s.lock);if(!sels.length)return;
  const U=unionBox(sels);if(!U)return;
  const v=id=>$(id)?+$(id).value:0,T=rep.type;
  const ordered=doc.shapes.filter(s=>sels.includes(s));
  let Ms=[];
  if(T==='radial'){
    const n=Math.max(2,Math.min(72,v('rp-n')||8));rep.n=n;
    const ab=$('rp-c').value==='ab';
    // শেপের কেন্দ্র থেকে সরে ঘুরানো মানে: কেন্দ্র = আর্টবোর্ড মাঝ (বা শেপের নিচের মাঝ)
    const cx=ab?doc.ax+doc.w/2:U.x+U.w/2,cy=ab?doc.ay+doc.h/2:U.y+U.h;
    const turn=$('rp-rot').checked;
    for(let i=1;i<n;i++){const a=i*360/n;let M=rotAbout(a,cx,cy);if(!turn){const c0=[U.x+U.w/2,U.y+U.h/2],c1=ap(M,c0[0],c0[1]);M=Tr(c1[0]-c0[0],c1[1]-c0[1]);}Ms.push(M);}
  }else if(T==='grid'){
    const cols=Math.max(1,Math.min(30,v('rp-cols')||3)),rows=Math.max(1,Math.min(30,v('rp-rows')||3)),gx=v('rp-gx'),gy=v('rp-gy');
    rep.cols=cols;rep.rows=rows;rep.gx=gx;rep.gy=gy;
    for(let r=0;r<rows;r++)for(let c=0;c<cols;c++){if(!r&&!c)continue;Ms.push(Tr(c*(U.w+gx),r*(U.h+gy)));}
  }else{
    const ab=$('rp-c').value==='ab',ax=$('rp-ax').value;
    const cx=ab?doc.ax+doc.w/2:U.x+U.w,cy=ab?doc.ay+doc.h/2:U.y+U.h;
    const fv=scaleAbout(cx,0,-1,1),fh=scaleAbout(0,cy,1,-1);
    if(ax==='v')Ms=[fv];else if(ax==='h')Ms=[fh];else Ms=[fv,fh,mul(fv,fh)];
  }
  if(ordered.length*(Ms.length+1)>2500){toast('অনেক বেশি কপি হয়ে যাচ্ছে — সংখ্যা কমান',3000);return;}
  const news=[];
  Ms.forEach(M=>{
    const gm=new Map();
    ordered.forEach(s=>{
      const c=clone(s);c.id=doc.next++;c.name=(s.name||'')+' ⟳';
      if(s.gid){if(!gm.has(s.gid))gm.set(s.gid,doc.gnext++);c.gid=gm.get(s.gid);}
      try{xformS(c,M);}catch(e){}news.push(c);
    });
  });
  const last=doc.shapes.indexOf(ordered[ordered.length-1]);
  doc.shapes.splice(last+1,0,...news);
  selIds=[...sels.map(s=>s.id),...news.map(s=>s.id)];
  commit();fullRender();closeM();toast(news.length+'টি কপি তৈরি হয়েছে',2200);
}

/* ================= বাটন ও ইভেন্ট ================= */
const pop=$('more-pop');
function mk(id,label,fn){
  const b=document.createElement('button');b.className='btn sm';b.id=id;b.textContent=label;b.addEventListener('click',fn);
  (pop||$('selbar')).appendChild(b);return b;
}
mk('sb-iso','🔍 Isolate',enterIso);
mk('sb-te','⤧ Transform Each',teDialog);
mk('sb-rep','⟳ Repeat',repDialog);

const sheetEl=$('sheet');
sheetEl.addEventListener('input',e=>{
  const t=e.target,id=t.id;
  if(id==='te-sx'||id==='te-sy'||id==='te-r'||id==='rc-r'){const o=$(id+'v')||$({'te-sx':'te-sxv','te-sy':'te-syv','te-r':'te-rv','rc-r':'rc-rv'}[id]);if(o)o.textContent=t.value;}
});
sheetEl.addEventListener('click',e=>{
  const t=e.target;if(!t)return;
  if(t.id==='te-go'){e.stopPropagation();teApply();}
  else if(t.id==='rp-go'){e.stopPropagation();repApply();}
  else if(t.id==='rc-go'){e.stopPropagation();const n=applyRound(+$('rc-r').value||0);closeM();toast(n?'কোণা গোল হয়েছে':'গোল করার মতো কোণা পাওয়া যায়নি',2000);}
  else if(t.dataset&&t.dataset.rt){e.stopPropagation();rep.type=t.dataset.rt;repDialog();}
});

/* ---- Symmetry বাটন (হেডারে) ---- */
const hb=document.createElement('button');hb.className='ib';hb.id='b-sym';hb.setAttribute('aria-label','Symmetry');hb.textContent='◐';hb.style.order=11;
const anchor=$('b-paths')||$('b-del');anchor.insertAdjacentElement('afterend',hb);
hb.onclick=()=>{
  const i=(SYMS.indexOf(sym.mode)+1)%SYMS.length;sym.mode=SYMS[i];
  hb.classList.toggle('on',!!sym.mode);
  toast(sym.mode?'Symmetry চালু: '+SYMN[sym.mode]+' — আঁকলে আয়নার কপি তৈরি হবে (আর্টবোর্ডের মাঝ বরাবর)':'Symmetry বন্ধ',3200);
  renderOverlay();
};
})();

;
/* ==== pro41.js ==== */
/* pro41 (ধাপ ৪): Text Pro — Area Type (বক্স-ওয়াইডথ + র‍্যাপ), প্যারাগ্রাফ গ্যাপ, জাস্টিফাই, কার্নিং, OpenType ফিচার */
(function(){
const NS='http://www.w3.org/2000/svg';
['bw','ps','jf','kern','ff','aw'].forEach(k=>{if(!TEXT_KEYS.includes(k))TEXT_KEYS.push(k);});

/* ---------- মাপার উপাদান ---------- */
let mt=null;const cache=new Map();
function feat(s){
  const o=[];String(s.ff||'').split(/[\s,]+/).forEach(t=>{
    let off=false;if(t[0]==='-'){off=true;t=t.slice(1);}
    if(/^[A-Za-z0-9]{4}$/.test(t))o.push(`'${t}' ${off?0:1}`);
  });return o.join(',');
}
function styleOf(s){
  const a=[];if(s.kern===false)a.push('font-kerning:none');
  const f=feat(s);if(f)a.push('font-feature-settings:'+f);
  return a.join(';');
}
function measure(str,s){
  const key=[s.size,s.font,s.ls,s.fw,s.fi,s.sc,s.kern,s.ff,str].join('|');
  let v=cache.get(key);if(v!=null)return v;
  try{
    if(!mt){const sv=document.createElementNS(NS,'svg');sv.setAttribute('style','position:absolute;left:-9999px;top:0;width:10px;height:10px;visibility:hidden');
      mt=document.createElementNS(NS,'text');mt.setAttribute('xml:space','preserve');sv.appendChild(mt);document.body.appendChild(sv);}
    mt.setAttribute('font-size',num(s.size));mt.setAttribute('font-family',ffam(s.font));
    mt.setAttribute('letter-spacing',s.ls?num(s.ls):0);mt.setAttribute('font-weight',s.fw||'normal');mt.setAttribute('font-style',s.fi?'italic':'normal');
    mt.setAttribute('style',styleOf(s)+(s.sc?';font-variant:small-caps':''));
    mt.textContent=str||' ';v=mt.getComputedTextLength();
  }catch(e){v=str.length*s.size*.5;}
  if(cache.size>4000)cache.clear();cache.set(key,v);return v;
}

/* ---------- র‍্যাপ: লাইনের তালিকা {t, idx, last} ---------- */
function wrap(s){
  const text=String(s.text),paras=text.split('\n'),out=[];let base=0;
  paras.forEach((p,pi)=>{
    const first=[];let line='',lineStart=base,i=0;
    const W=Math.max(10,s.bw);
    const push=(t,idx,last)=>out.push({t,idx,last,pfirst:out.length===0||out[out.length-1].last});
    if(!(s.bw>0)||!p){push(p,base,true);base+=p.length+1;return;}
    // টোকেন: শব্দ + পরের স্পেস
    const toks=[];const re=/\S+\s*|\s+/g;let m;while((m=re.exec(p)))toks.push({t:m[0],i:m.index});
    let cur='',curI=0,curTrim='';
    const ind=()=>((out.length===0||out[out.length-1].last)&&!cur&&false)?0:0;
    const avail=()=>W-((out.length===0||out[out.length-1].last)?(s.ind||0):0);
    toks.forEach(tk=>{
      const trial=cur+tk.t;
      if(cur&&measure(trial.replace(/\s+$/,''),s)>avail()){
        push(cur.replace(/\s+$/,''),base+curI,false);cur='';curI=tk.i;
      }
      if(!cur)curI=tk.i;
      // একটা শব্দই বক্সের চেয়ে বড় হলে অক্ষর ধরে ভাঙা
      let w=tk.t;
      if(!cur&&measure(w.replace(/\s+$/,''),s)>avail()){
        let k=0,seg='';const chars=Array.from(w);let pos=tk.i;
        for(let c=0;c<chars.length;c++){
          const tr=seg+chars[c];
          if(seg&&measure(tr,s)>avail()){push(seg,base+pos,false);pos+=seg.length;seg=chars[c];}
          else seg=tr;
        }
        cur=seg;curI=pos;
      }else cur+=w;
    });
    push(cur.replace(/\s+$/,''),base+curI,true);
    base+=p.length+1;
  });
  // শেষ লাইন ছাড়া প্যারা-শেষ চিহ্ন ঠিক রাখা
  return out;
}

const oldText=window.textEl;
function used(s){return s.bw>0||s.ps>0||s.jf||s.kern===false||s.ff||(s.cf&&Object.keys(s.cf).length)||(s.hs&&s.hs!==1)||(s.vs&&s.vs!==1)||s.pd>0;}
function runSpans(s,t,idx){
  const cf=s.cf||{};let out='',i=0;
  const k=o=>o?JSON.stringify(o):'';
  while(i<t.length){
    const o=cf[idx+i],kk=k(o);let j=i+1;while(j<t.length&&k(cf[idx+j])===kk)j++;
    const seg=esc(t.slice(i,j));
    if(o){let a='';
      if(o.fill)a+=` fill="${o.fill}"`;if(o.fw)a+=` font-weight="${o.fw}"`;if(o.fi)a+=' font-style="italic"';
      if(o.ul)a+=' text-decoration="underline"';if(o.sv)a+=` baseline-shift="${o.sv==='sup'?'super':'sub'}" font-size="${num((o.size||s.size)*.65)}"`;else if(o.size)a+=` font-size="${o.size}"`;if(o.font)a+=` font-family="${esc(ffam(o.font))}"`;
      out+=`<tspan${a}>${seg}</tspan>`;
    }else out+=seg;
    i=j;
  }
  return out;
}
window.textEl=function(s,a){
  if(s.tp||!used(s))return oldText(s,a);
  const pd=s.bw>0?(s.pd||0):0,sw=pd?Object.assign({},s,{bw:Math.max(20,s.bw-2*pd)}):s;
  const lines=s.bw>0?wrap(sw):(()=>{const r=[];let b=0;String(s.text).split('\n').forEach(p=>{r.push({t:p,idx:b,last:true,pfirst:true});b+=p.length+1;});return r;})();
  const lh=s.size*(s.lh||1.2),ps=s.ps||0,st=styleOf(s);
  const areaW=s.bw>0?sw.bw:0;
  const ex=(s.ls?` letter-spacing="${num(s.ls)}"`:'')+(s.fw&&s.fw!=='normal'?` font-weight="${s.fw}"`:'')+(s.fi?' font-style="italic"':'')+((s.ul||s.st)?` text-decoration="${[s.ul&&'underline',s.st&&'line-through'].filter(Boolean).join(' ')}"`:'')+(s.sc?' font-variant="small-caps"':'');
  const ta=s.ta||'start';
  const anchor=ta!=='start'?` text-anchor="${ta}"`:'';
  const ax=areaW?(ta==='middle'?areaW/2:ta==='end'?areaW:0):(ta==='middle'?textW(s)/2:ta==='end'?textW(s):0);
  let out='',para=0;
  lines.forEach((L,i)=>{
    const ind=(areaW||ps)?(L.pfirst?(s.ind||0):0):(i===0?(s.ind||0):0);
    const y=s.y+i*lh+para*ps-(s.bs||0);
    let inner=esc(L.t),sty=st;
    if(s.cs&&Object.keys(s.cs).some(k=>+k>=L.idx&&+k<L.idx+L.t.length))inner=charSpans(s,L.t,L.idx);
    else if(s.cf&&Object.keys(s.cf).length)inner=runSpans(s,L.t,L.idx);
    if(areaW&&s.jf&&!L.last&&ta==='start'){
      const sp=(L.t.match(/ /g)||[]).length;
      if(sp>0){const w=measure(L.t,s),extra=(areaW-ind)-w;if(extra>0)sty+=(sty?';':'')+`word-spacing:${num(extra/sp)}px`;}
    }
    const lx=s.x+pd+ax+ind,tf=((s.hs&&s.hs!==1)||(s.vs&&s.vs!==1))?` transform="translate(${num(lx)} ${num(y)}) scale(${num(s.hs||1)} ${num(s.vs||1)}) translate(${num(-lx)} ${num(-y)})"`:'';
    out+=`<text xml:space="preserve"${tf} x="${num(lx)}" y="${num(y)}" font-size="${num(s.size)}" font-family="${esc(ffam(s.font))}"${ex}${anchor}${sty?` style="${sty}"`:''} ${a}>${inner}</text>`;
    if(L.last)para++;
  });
  return out;
};

/* ---------- অটো র‍্যাপ: শুধু লেখা/সাইজ/ফন্ট বদলালে (সরালে নয়) ---------- */
const sigs=new Map();let seeded=false;
const sigOf=s=>[s.text,s.ind].join('|'); // সাইজ/ফন্ট বদলালে অটো-র‍্যাপ নেই — বক্স-ওয়াইডথ হ্যান্ডেল (↔) দিয়ে করুন
function autoWrap(){
  try{
    const T=doc.shapes.filter(s=>s.type==='text'&&!s.tp);
    const mx=Math.max(0,...doc.shapes.map(s=>s.id||0));
    T.forEach(s=>{
      const sg=sigOf(s),old=sigs.get(s.id);sigs.set(s.id,sg);
      if(!seeded&&s.id<mx)return;           // খোলা ফাইলের পুরনো টেক্সট ছোঁয়া হয় না
      if(old===sg||s.bw>0||s.aw===false||s.m)return;
      const avail=doc.ax+doc.w-s.x;
      if(avail>=40&&!s.cs&&!s.cf&&textW(s)+(s.ind||0)>avail+0.5){
        // লাইন-ভাঙা সরাসরি লেখার মধ্যে (Enter হিসেবে) বসে যায়; পরে ছোট করলেও আর এক লাইন হয় না
        const L=wrap(Object.assign({},s,{bw:Math.floor(avail)}));
        {const bk=[];let pos=0;L.forEach(x=>{pos+=x.t.length;if(!x.last)bk.push(pos);pos+=1;});s.bk=bk;}
        s.text=L.map(x=>x.t).join('\n');sigs.set(s.id,sigOf(s));
      }
    });
    seeded=true;
  }catch(e){}
}
const oc=window.commit;
window.commit=function(){autoWrap();return oc.apply(this,arguments);};

/* ---------- প্রপার্টি প্যানেল ---------- */
const oldTypo=window.typoUI;
const FEATS=[['onum','১২৩ old'],['tnum','tab'],['frac','½'],['smcp','small caps'],['ss01','ss01'],['ss02','ss02'],['-liga','liga off'],['-kern','']].filter(f=>f[1]);
window.typoUI=function(s){
  let h=oldTypo(s);
  if(s.tp)return h;
  const has=t=>String(s.ff||'').split(/[\s,]+/).includes(t);
  h+=`<div class="row full" style="margin-top:6px;font-weight:600">📦 Area Type / প্যারাগ্রাফ</div>`
   +rng('Box width','bw',0,1600,10,s.bw||0,v=>+v?v:'off')
   +`<div class="row full"><button class="btn sm" data-p41="fit">📐 বক্স করুন (বর্তমান মাপে)</button> <button class="btn sm" data-p41="off">✖ বক্স বন্ধ</button></div>`
   +`<div class="row"><input type="checkbox" data-k="aw" ${s.aw!==false?'checked':''}><label>লেখা বড় হলে অটো লাইন-ভাঙা</label></div>`
   +rng('Para gap','ps',0,80,1,s.ps||0)
   +`<div class="row"><input type="checkbox" data-k="jf" ${s.jf?'checked':''}><label>Justify (বক্স থাকলে)</label></div>`
   +`<div class="row full" style="margin-top:6px;font-weight:600">🔤 Kerning / OpenType</div>`
   +`<div class="row"><input type="checkbox" data-k="kern" ${s.kern!==false?'checked':''}><label>Kerning চালু</label></div>`
   +`<div class="row full" style="flex-wrap:wrap;gap:6px">${FEATS.map(([t,l])=>`<button class="btn sm${has(t)?' pri':''}" data-p41ff="${t}">${l}</button>`).join('')}</div>`
   +`<div class="row full"><input type="text" data-k="ff" value="${esc(s.ff||'')}" placeholder="অন্য ফিচার: ss03, cv01, -calt" style="width:100%"></div>`;
  return h;
};
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p41],[data-p41ff]');if(!t)return;
  const sels=getSels().filter(x=>x.type==='text'&&!x.tp);if(!sels.length)return;
  e.stopPropagation();
  if(t.dataset.p41==='fit'){sels.forEach(s=>{const w=measure(String(s.text).split('\n').reduce((a,b)=>b.length>a.length?b:a,''),s);s.bw=Math.max(80,Math.round(Math.min(w,doc.w*.8)||300));});}
  else if(t.dataset.p41==='off'){sels.forEach(s=>{s.bw=0;});}
  else if(t.dataset.p41ff){
    const tag=t.dataset.p41ff;
    sels.forEach(s=>{const a=String(s.ff||'').split(/[\s,]+/).filter(Boolean),i=a.indexOf(tag);if(i>=0)a.splice(i,1);else a.push(tag);s.ff=a.join(', ');});
  }
  commit();render();renderProps();
},true);

/* ---------- ক্যানভাসে বক্সের ডান-প্রান্তের হ্যান্ডেল ---------- */
const inv=M=>{const d=M[0]*M[3]-M[1]*M[2];if(Math.abs(d)<1e-9)return null;return [M[3]/d,-M[1]/d,-M[2]/d,M[0]/d,(M[2]*M[5]-M[3]*M[4])/d,(M[1]*M[4]-M[0]*M[5])/d];};
const ap=(M,x,y)=>M?[M[0]*x+M[2]*y+M[4],M[1]*x+M[3]*y+M[5]]:[x,y];
let drag=null;
function target(){
  if(typeof tool==='undefined'||tool!=='select'||selIds.length!==1)return null;
  const s=byId(selIds[0]);return s&&s.type==='text'&&!s.tp&&s.bw>0&&!s.lock&&s.vis?s:null;
}
const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  try{
    const s=target();if(!s)return;
    const z=view.z,M=s.m||[1,0,0,1,0,0];
    const x0=s.x,x1=s.x+s.bw,yy=s.y-s.size*.35;
    const [hx,hy]=ap(M,x1,yy),[bx,by]=ap(M,x0,yy);
    const g=document.createElementNS(NS,'g');
    g.innerHTML=`<circle data-tw="1" cx="${hx}" cy="${hy}" r="${20/z}" fill="transparent" pointer-events="all"/><circle cx="${hx}" cy="${hy}" r="${9/z}" fill="#00b894" stroke="#fff" stroke-width="${2/z}" pointer-events="none"/>`;
    /* সবুজ ডট সরানো — ↔ হ্যান্ডেল দিয়েই বক্স-ওয়াইডথ হয় */
  }catch(e){console.warn('p41 overlay',e);}
};
const ptOf=e=>{const r=document.getElementById('cv').getBoundingClientRect();return {x:(e.clientX-r.left-view.x)/view.z,y:(e.clientY-r.top-view.y)/view.z};};
document.addEventListener('pointerdown',e=>{
  const t=e.target;if(!(t&&t.dataset&&t.dataset.tw))return;
  const s=target();if(!s)return;
  e.stopImmediatePropagation();e.preventDefault();
  drag={s,iM:inv(s.m||[1,0,0,1,0,0])};
},true);
window.addEventListener('pointermove',e=>{
  if(!drag)return;e.stopImmediatePropagation();e.preventDefault();
  const s=drag.s,p=ptOf(e),[lx]=ap(drag.iM,p.x,p.y);
  s.bw=Math.max(20,Math.round(lx-s.x));render();toast('বক্স: '+s.bw+' px',700);
},true);
const endDrag=()=>{if(!drag)return;drag=null;commit();fullRender();try{renderProps();}catch(e){}};
window.addEventListener('pointerup',endDrag,true);
window.addEventListener('pointercancel',endDrag,true);
})();

;
/* ==== pro44.js ==== */
/* pro44 (ধাপ ৫ক): Width Tool (প্রোফাইল) + Brush Library — পাথের স্ট্রোককে বদলানো আউটলাইনে রেন্ডার */
(function(){
const $=id=>document.getElementById(id);
const NS='http://www.w3.org/2000/svg';
const st=document.createElement('style');
st.textContent=`.p44 h3{display:flex;justify-content:space-between;align-items:center;margin:0 0 8px;font-size:16px}
.p44 .sec{margin:12px 0 4px;font-size:13px;color:#b8b8d0}
.p44 .chips{display:flex;flex-wrap:wrap;gap:6px}.p44 .chips button{min-height:44px;padding:0 12px;border-radius:10px;border:1px solid #fff3;background:#2a2a40;color:#fff;font-size:14px}
.p44 .chips button.on{background:#6c5ce7}
.p44 label{display:flex;align-items:center;gap:8px;margin:8px 0;font-size:13px}.p44 label span{width:90px;flex:none;color:#b8b8d0}.p44 input[type=range]{flex:1}
.p44 .grid{display:grid;grid-template-columns:repeat(3,1fr);gap:8px}
.p44 .tile{background:#12121f;border:1px solid #fff2;border-radius:10px;padding:4px;color:#fff;font-size:12px;text-align:center;min-height:70px}
.p44 .tile svg{width:100%;height:46px;display:block}`;
document.head.appendChild(st);

/* ---------- নমুনা নেওয়া ---------- */
let tmpSvg=null,tmpPath=null;
const cache=new Map();
function sample(s){
  const d=subD(s.nodes,s.closed);
  try{
    if(!tmpSvg){tmpSvg=document.createElementNS(NS,'svg');tmpSvg.setAttribute('style','position:absolute;left:-9999px;width:10px;height:10px;visibility:hidden');tmpPath=document.createElementNS(NS,'path');tmpSvg.appendChild(tmpPath);document.body.appendChild(tmpSvg);}
    tmpPath.setAttribute('d',d);const L=tmpPath.getTotalLength();if(!(L>1))return null;
    const n=Math.max(12,Math.min(260,Math.ceil(L/2.5))),pts=[];
    for(let i=0;i<=n;i++){const p=tmpPath.getPointAtLength(L*i/n);pts.push([p.x,p.y]);}
    return {pts,L};
  }catch(e){return null;}
}
const hash=i=>{const x=Math.sin(i*127.1+311.7)*43758.5453;return x-Math.floor(x);};
const sm=(a,b,x)=>{x=Math.max(0,Math.min(1,(x-a)/(b-a)));return x*x*(3-2*x);};
function prof(s,t){
  const m=(s.wm==null?0:s.wm)/100;
  switch(s.wp){
    case 'te':return m+(1-m)*(1-t);
    case 'ts':return m+(1-m)*t;
    case 'tb':return m+(1-m)*Math.sin(Math.PI*t);
    case 'pr':return m+(1-m)*sm(0,.18,t)*sm(0,.45,1-t);
    case 'wave':return 0.55+0.45*Math.sin(t*Math.PI*6);
  }
  return 1;
}
function outline(s){
  const key=[subD(s.nodes,s.closed),s.sw,s.wp,s.wm,s.br,s.ca].join('|');
  let v=cache.get(key);if(v!==undefined)return v;
  v=build(s);if(cache.size>300)cache.clear();cache.set(key,v);return v;
}
function build(s){
  const S=sample(s);if(!S)return null;
  const P=S.pts,n=P.length,w0=Math.max(s.sw,1)/2;
  if(s.br==='dots'){
    let out='';const sp=Math.max(4,s.sw*1.25);let acc=0,k=0;
    for(let i=0;i<n;i++){
      if(i>0)acc+=Math.hypot(P[i][0]-P[i-1][0],P[i][1]-P[i-1][1]);
      if(i===0||acc>=sp){acc=0;const r=w0*(0.45+0.55*hash(k++))*prof(s,i/(n-1))||w0*.3;out+=`M${(P[i][0]-r).toFixed(1)},${P[i][1].toFixed(1)}a${r.toFixed(1)},${r.toFixed(1)} 0 1,0 ${(2*r).toFixed(1)},0a${r.toFixed(1)},${r.toFixed(1)} 0 1,0 ${(-2*r).toFixed(1)},0z`;}
    }
    return out;
  }
  const L=[],R=[],ca=(s.ca==null?45:s.ca)*Math.PI/180;
  for(let i=0;i<n;i++){
    const a=P[Math.max(0,i-1)],b=P[Math.min(n-1,i+1)];
    let tx=b[0]-a[0],ty=b[1]-a[1];const l=Math.hypot(tx,ty)||1;tx/=l;ty/=l;
    let h=w0*prof(s,i/(n-1));
    if(s.br==='cal'){const th=Math.atan2(ty,tx);h=w0*(0.1+0.9*Math.abs(Math.sin(th-ca)))*prof(s,i/(n-1));}
    let off=0;
    if(s.br==='rough'){h*=0.7+0.6*hash(i*3+1);off=(hash(i*5+2)-.5)*w0*.35;}
    const nx=-ty,ny=tx;
    L.push([P[i][0]+nx*(h+off),P[i][1]+ny*(h+off)]);R.push([P[i][0]-nx*(h-off),P[i][1]-ny*(h-off)]);
  }
  const f=p=>p[0].toFixed(1)+','+p[1].toFixed(1);
  return 'M'+L.map(f).join('L')+'L'+R.reverse().map(f).join('L')+'Z';
}
const active=s=>s.type==='path'&&s.sw>0&&((s.wp&&s.wp!=='none')||s.br);

const og=window.geom;
window.geom=function(s,a,ex){
  if(!active(s))return og(s,a,ex);
  const d=outline(s);if(!d)return og(s,a,ex);
  const op=/ opacity="([^"]*)"/.exec(a);let a2=a.replace(/ opacity="[^"]*"/,'');
  const fillPart=`<path d="${pathD(s)}"${s.more&&s.more.length?' fill-rule="evenodd"':''} ${a2.replace(/stroke="[^"]*"/,'stroke="none"')}/>`;
  const strokePart=`<path d="${d}" fill="${s.stroke}" stroke="none"${s.br==='dots'?' fill-rule="nonzero"':''}/>`;
  return `<g${op?` opacity="${op[1]}"`:''}>${fillPart}${strokePart}</g>`;
};

/* ---------- ব্রাশ লাইব্রেরি ---------- */
const LIB=[
 ['Plain','সাধারণ',{wp:'none',br:null,wm:0,op:1,sw:6,dash:'solid'}],
 ['Ink','কালির কলম',{wp:'tb',br:null,wm:6,sw:10,op:1}],
 ['Calligraphy','ক্যালিগ্রাফি ৪৫°',{wp:'none',br:'cal',ca:45,sw:20,op:1}],
 ['Cal2','ক্যালিগ্রাফি ১৩৫°',{wp:'none',br:'cal',ca:135,sw:16,op:1}],
 ['Marker','মার্কার',{wp:'none',br:null,sw:24,op:.7,cap:'round'}],
 ['Pencil','পেনসিল',{wp:'none',br:'rough',sw:4,op:.85}],
 ['Rough','খসখসে কালি',{wp:'tb',br:'rough',wm:10,sw:12,op:1}],
 ['Dry','শুকনো ব্রাশ',{wp:'te',br:'rough',wm:0,sw:28,op:.92}],
 ['Dots','ফোঁটা',{wp:'none',br:'dots',sw:12,op:1}],
 ['BigDots','বড় ফোঁটা',{wp:'none',br:'dots',sw:28,op:1}],
 ['Spike','সূঁচালো',{wp:'te',br:null,wm:0,sw:26,op:1}],
 ['Pressure','প্রেসার',{wp:'pr',br:null,wm:4,sw:22,op:1}],
 ['Wave','ঢেউ',{wp:'wave',br:null,sw:16,op:1}]
];
const WP=[['none','সমান'],['te','শেষে সরু'],['ts','শুরুতে সরু'],['tb','দুই মাথা সরু'],['pr','প্রেসার'],['wave','ঢেউ']];
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p44">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};
const targets=()=>getSels().filter(s=>s.type==='path');
function preview(p){
  const fake=Object.assign({id:-1,type:'path',vis:true,lock:false,fill:'none',fillOn:false,grad:false,stroke:'#e8e8ff',sw:Math.min(p.sw||6,20),op:1,join:'round',cap:'round',dash:'solid',closed:false,
    nodes:[{x:12,y:34,ix:12,iy:34,ox:30,oy:6,smooth:true},{x:60,y:25,ix:45,iy:46,ox:75,oy:4,smooth:true},{x:108,y:16,ix:92,iy:40,ox:108,oy:16,smooth:true}]},p,{sw:Math.min(p.sw||6,18)});
  try{return renderShape(fake);}catch(e){return '';}
}
function dlg(){
  const T=targets(),s=T[0]||{};
  open(`<h3>〰 Width ও Brush <button class="mini" data-p44="x">✕</button></h3>
  ${T.length?'':'<div class="sec" style="color:#f1c40f">আগে একটা পাথ (Pen / Brush দিয়ে আঁকা লাইন) সিলেক্ট করুন</div>'}
  <div class="sec">Width প্রোফাইল (স্ট্রোকের মোটা-সরু)</div>
  <div class="chips">${WP.map(([k,l])=>`<button data-p44="wp" data-v="${k}" class="${(s.wp||'none')===k?'on':''}">${l}</button>`).join('')}</div>
  <label><span>মোটা</span><input type="range" data-p44r="sw" min="1" max="120" value="${s.sw||6}"><b id="p44-sw">${s.sw||6}</b></label>
  <label><span>প্রান্ত %</span><input type="range" data-p44r="wm" min="0" max="100" value="${s.wm||0}"><b id="p44-wm">${s.wm||0}</b></label>
  <div class="sec">Brush Library (ট্যাপ করলে সিলেক্ট করা পাথে বসবে)</div>
  <div class="grid">${LIB.map(([k,l,p],i)=>`<button class="tile" data-p44="br" data-i="${i}"><svg viewBox="0 0 120 50">${preview(p)}</svg>${l}</button>`).join('')}</div>
  <div class="muted" style="margin-top:8px;font-size:12px;color:#8a8aa8">রং = Stroke রং। প্রান্ত % = সরু মাথার ন্যূনতম মোটা।</div>`);
}
function apply(patch){
  const T=targets();if(!T.length){toast('একটা পাথ সিলেক্ট করুন',2200);return false;}
  T.forEach(s=>Object.assign(s,patch));render();return true;
}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p44]');if(!t)return;
  const k=t.dataset.p44;
  if(k==='x'){e.stopPropagation();try{closeModal();}catch(x){$('modal').classList.remove('show');}return;}
  if(k==='wp'){e.stopPropagation();if(apply({wp:t.dataset.v==='none'?null:t.dataset.v})){commit();dlg();}return;}
  if(k==='br'){e.stopPropagation();const p=LIB[+t.dataset.i][2];
    if(apply(Object.assign({wp:null,br:null,wm:0,ca:undefined},p,{wp:p.wp==='none'?null:p.wp}))){commit();dlg();}}
},true);
document.addEventListener('input',e=>{
  const t=e.target;if(!(t.dataset&&t.dataset.p44r))return;
  const k=t.dataset.p44r,v=parseFloat(t.value);const o=$('p44-'+k);if(o)o.textContent=v;
  apply({[k]:v});
},true);
document.addEventListener('change',e=>{const t=e.target;if(t.dataset&&t.dataset.p44r&&targets().length)commit();},true);

const pop=$('more-pop');
const b=document.createElement('button');b.className='btn sm';b.id='sb-width';b.textContent='〰 Width/Brush';b.addEventListener('click',dlg);(pop||$('selbar')).appendChild(b);
window.__p44={dlg,outline};
})();

;
/* ==== pro45.js ==== */
/* pro45 (ধাপ ৫খ): Swatch Library + Recolor (Hue/Sat/Light, Invert, Gray, Palette map, Shuffle) */
(function(){
const $=id=>document.getElementById(id);
const st=document.createElement('style');
st.textContent=`.p45 h3{display:flex;justify-content:space-between;align-items:center;margin:0 0 8px;font-size:16px}
.p45 .pal{background:#12121f;border:1px solid #fff2;border-radius:10px;padding:8px;margin:8px 0}
.p45 .pal b{font-size:13px}.p45 .chips{display:flex;gap:4px;margin:6px 0;flex-wrap:wrap}.p45 .chips i{width:34px;height:34px;border-radius:8px;border:1px solid #fff4;display:block}
.p45 .rw{display:flex;gap:6px;flex-wrap:wrap}.p45 button.b{min-height:44px;padding:0 12px;border-radius:10px;border:1px solid #fff3;background:#2a2a40;color:#fff;font-size:14px}
.p45 button.on{background:#6c5ce7}.p45 button.pri{background:#00a37a}
.p45 label{display:flex;align-items:center;gap:8px;margin:8px 0;font-size:13px}.p45 label span{width:82px;flex:none;color:#b8b8d0}.p45 input[type=range]{flex:1}.p45 label b{width:40px;text-align:right}`;
document.head.appendChild(st);

const PALS=[
 ['সবুজ-সোনালি','#0b3d2e,#1e7a4f,#46b27a,#d4af37,#f5e6a8,#fffaf0'],
 ['Sunset','#2b1055,#7597de,#ff7e5f,#feb47b,#ffd194,#fff1d0'],
 ['Ocean','#03045e,#0077b6,#00b4d8,#90e0ef,#caf0f8,#ffffff'],
 ['Pastel','#ffd6e0,#ffefcf,#d4f1be,#c7ecee,#d6c9ff,#ffffff'],
 ['Neon','#ff00e5,#00f0ff,#39ff14,#fff200,#ff3131,#111111'],
 ['Earth','#3e2723,#6d4c41,#a1887f,#d7ccc8,#8d9440,#f4ecd8'],
 ['Material','#f44336,#e91e63,#9c27b0,#3f51b5,#2196f3,#009688,#4caf50,#ffc107,#ff5722'],
 ['Mono','#000000,#333333,#666666,#999999,#cccccc,#ffffff'],
 ['Retro','#264653,#2a9d8f,#e9c46a,#f4a261,#e76f51,#fdf6e3'],
 ['Rose','#590d22,#a4133c,#ff4d6d,#ff8fa3,#ffccd5,#fff0f3']
].map(([n,c])=>({n,c:c.split(',')}));

/* ---------- রং সহায়ক ---------- */
const hexOK=c=>typeof c==='string'&&/^#([0-9a-f]{3}|[0-9a-f]{6})$/i.test(c);
const toRGB=c=>{c=c.slice(1);if(c.length===3)c=c.split('').map(x=>x+x).join('');return [parseInt(c.slice(0,2),16),parseInt(c.slice(2,4),16),parseInt(c.slice(4,6),16)];};
const toHex=(r,g,b)=>'#'+[r,g,b].map(v=>Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0')).join('');
function rgb2hsl(r,g,b){r/=255;g/=255;b/=255;const mx=Math.max(r,g,b),mn=Math.min(r,g,b),l=(mx+mn)/2;let h=0,s=0;
  if(mx!==mn){const d=mx-mn;s=l>.5?d/(2-mx-mn):d/(mx+mn);h=mx===r?(g-b)/d+(g<b?6:0):mx===g?(b-r)/d+2:(r-g)/d+4;h*=60;}return [h,s,l];}
function hsl2rgb(h,s,l){h=((h%360)+360)%360;const c=(1-Math.abs(2*l-1))*s,x=c*(1-Math.abs((h/60)%2-1)),m=l-c/2;let r=0,g=0,b=0;
  if(h<60)[r,g,b]=[c,x,0];else if(h<120)[r,g,b]=[x,c,0];else if(h<180)[r,g,b]=[0,c,x];else if(h<240)[r,g,b]=[0,x,c];else if(h<300)[r,g,b]=[x,0,c];else [r,g,b]=[c,0,x];
  return [(r+m)*255,(g+m)*255,(b+m)*255];}
const dist=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2+(a[2]-b[2])**2;

/* ---------- Swatch Library ---------- */
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p45">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};
const closeM=()=>{try{closeModal();}catch(e){$('modal').classList.remove('show');}};
function swDlg(){
  open(`<h3>🎨 Swatch Library <button class="mini" data-p45="x">✕</button></h3>
  <div class="muted" style="font-size:12px;color:#8a8aa8">রঙে ট্যাপ = সিলেক্ট করা শেপের ফিল (কিছু সিলেক্ট না থাকলে নতুন শেপের রং)</div>
  ${PALS.map((p,i)=>`<div class="pal"><b>${p.n}</b><div class="chips">${p.c.map(c=>`<i data-p45="use" data-c="${c}" style="background:${c}"></i>`).join('')}</div>
   <div class="rw"><button class="b" data-p45="add" data-i="${i}">＋ Swatches-এ যোগ</button><button class="b" data-p45="rcp" data-i="${i}">🔄 এই রঙে Recolor</button></div></div>`).join('')}`);
}
function addPal(i){
  const L=swList();let n=0;PALS[i].c.forEach(c=>{if(!L.includes(c)){L.push(c);n++;}});
  commit();try{renderProps();}catch(e){}toast(n+'টি নতুন রং যোগ হয়েছে',1800);
}
function useColor(c){
  const sels=getSels();
  if(sels.length){sels.forEach(s=>{if(s.type==='image')return;if(s.type==='text'||true){s.fill=c;s.fillOn=true;s.grad=false;}});commit();render();try{renderProps();}catch(e){}}
  else{cur.fill=c;toast('নতুন শেপের ফিল রং বদলেছে',1500);}
}

/* ---------- Recolor ---------- */
let rc=null;
function collect(){
  const sels=getSels(),L=sels.length?sels:doc.shapes.filter(s=>s.vis&&!s.lock);
  const refs=[];
  const add=(o,k)=>{if(o&&hexOK(o[k]))refs.push({o,k,orig:o[k]});};
  const walk=s=>{
    if(s.type==='image')return;
    add(s,'fill');add(s,'fill2');add(s,'stroke');add(s,'shc');
    if(s.pat)add(s.pat,'c');
    if(s.gs&&s.gs.stops)s.gs.stops.forEach(t=>add(t,'c'));
  };
  L.forEach(walk);return {refs,scope:sels.length?'সিলেক্ট করা':'পুরো আর্টবোর্ড',n:L.length};
}
function recolorDlg(palIdx){
  const C=collect();
  if(!C.refs.length){toast('রিকালার করার মতো রং পাওয়া যায়নি',2200);return;}
  if(rc)restore();
  rc={refs:C.refs,h:0,s:0,l:0,mode:'none',pal:palIdx!=null?palIdx:0,seed:1};
  open(`<h3>🔄 Recolor <button class="mini" data-p45="rx">✕</button></h3>
  <div class="muted" style="font-size:12px;color:#8a8aa8">${C.scope} (${C.n}টি শেপ, ${new Set(C.refs.map(r=>r.orig.toLowerCase())).size}টি আলাদা রং)</div>
  <label><span>Hue</span><input type="range" data-p45r="h" min="-180" max="180" value="0"><b id="rcv-h">0</b></label>
  <label><span>Saturation</span><input type="range" data-p45r="s" min="-100" max="100" value="0"><b id="rcv-s">0</b></label>
  <label><span>Lightness</span><input type="range" data-p45r="l" min="-60" max="60" value="0"><b id="rcv-l">0</b></label>
  <div class="rw" id="rc-modes">
    <button class="b on" data-p45="mode" data-m="none">মূল রং</button><button class="b" data-p45="mode" data-m="invert">Invert</button><button class="b" data-p45="mode" data-m="gray">Gray</button>
    <button class="b" data-p45="mode" data-m="shuffle">🎲 Shuffle</button><button class="b" data-p45="mode" data-m="pal">Palette map</button>
  </div>
  <div class="rw" style="margin-top:6px;overflow-x:auto;flex-wrap:nowrap">${PALS.map((p,i)=>`<button class="b${i===rc.pal?' on':''}" data-p45="pick" data-i="${i}" style="flex:none">${p.n}</button>`).join('')}</div>
  <div class="rw" style="margin-top:12px"><button class="b" data-p45="rx" style="flex:1">বাতিল</button><button class="b pri" data-p45="ok" style="flex:2">✓ প্রয়োগ</button></div>`);
  if(palIdx!=null){rc.mode='pal';$('rc-modes').querySelectorAll('button').forEach(b=>b.classList.toggle('on',b.dataset.m==='pal'));}
  rcApply();
}
function rcApply(){
  if(!rc)return;
  const uniq=[...new Set(rc.refs.map(r=>r.orig.toLowerCase()))];
  const map=new Map();
  if(rc.mode==='shuffle'){
    let a=uniq.slice(),seed=rc.seed;const rnd=()=>{seed=(seed*16807)%2147483647;return seed/2147483647;};
    for(let i=a.length-1;i>0;i--){const j=Math.floor(rnd()*(i+1));[a[i],a[j]]=[a[j],a[i]];}
    uniq.forEach((c,i)=>map.set(c,a[i]));
  }else if(rc.mode==='pal'){
    const P=PALS[rc.pal].c.map(toRGB);
    uniq.forEach(c=>{const r=toRGB(c);let bi=0,bd=1e9;P.forEach((p,i)=>{const d=dist(r,p);if(d<bd){bd=d;bi=i;}});map.set(c,PALS[rc.pal].c[bi]);});
  }
  rc.refs.forEach(r=>{
    let c=r.orig.toLowerCase();
    if(rc.mode==='invert'){const [R,G,B]=toRGB(c);c=toHex(255-R,255-G,255-B);}
    else if(rc.mode==='gray'){const [R,G,B]=toRGB(c),y=.299*R+.587*G+.114*B;c=toHex(y,y,y);}
    else if(map.has(c))c=map.get(c);
    if(rc.h||rc.s||rc.l){
      const [R,G,B]=toRGB(c);let [h,s,l]=rgb2hsl(R,G,B);
      h+=rc.h;s=Math.max(0,Math.min(1,s+rc.s/100));l=Math.max(0,Math.min(1,l+rc.l/100));
      const o=hsl2rgb(h,s,l);c=toHex(o[0],o[1],o[2]);
    }
    r.o[r.k]=c;
  });
  render();
}
function restore(){if(!rc)return;rc.refs.forEach(r=>{r.o[r.k]=r.orig;});rc=null;try{fullRender();}catch(e){render();}}

document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p45]');if(!t)return;
  e.stopPropagation();const k=t.dataset.p45;
  if(k==='x'){closeM();}
  else if(k==='use')useColor(t.dataset.c);
  else if(k==='add')addPal(+t.dataset.i);
  else if(k==='rcp'){recolorDlg(+t.dataset.i);}
  else if(k==='rx'){restore();closeM();}
  else if(k==='ok'){if(rc){rc.refs.forEach(r=>{});rc=null;commit();fullRender();try{renderProps();}catch(x){}}closeM();toast('Recolor হয়েছে',1500);}
  else if(k==='mode'&&rc){rc.mode=t.dataset.m;if(rc.mode==='shuffle')rc.seed=(rc.seed*7+Date.now()%1000)%2147483646+1;
    $('rc-modes').querySelectorAll('button').forEach(b=>b.classList.toggle('on',b===t));rcApply();}
  else if(k==='pick'&&rc){rc.pal=+t.dataset.i;rc.mode='pal';t.parentNode.querySelectorAll('button').forEach(b=>b.classList.toggle('on',b===t));
    $('rc-modes').querySelectorAll('button').forEach(b=>b.classList.toggle('on',b.dataset.m==='pal'));rcApply();}
},true);
document.addEventListener('input',e=>{
  const t=e.target;if(!(t.dataset&&t.dataset.p45r)||!rc)return;
  rc[t.dataset.p45r]=parseFloat(t.value);const o=$('rcv-'+t.dataset.p45r);if(o)o.textContent=t.value;rcApply();
},true);
/* ✕ ছাড়া অন্যভাবে (Back বাটনে) শিট বন্ধ হলে প্রিভিউ ফেরত */
new MutationObserver(()=>{if(rc&&!$('modal').classList.contains('show'))restore();}).observe($('modal'),{attributes:true,attributeFilter:['class']});

const pop=$('more-pop');
[['sb-swlib','🎨 Swatch Library',swDlg],['sb-recolor','🔄 Recolor',()=>recolorDlg()]].forEach(([id,l,fn])=>{
  const b=document.createElement('button');b.className='btn sm';b.id=id;b.textContent=l;b.addEventListener('click',fn);(pop||$('selbar')).appendChild(b);});
window.__p45={swDlg,recolorDlg};
})();

;
/* ==== pro46.js ==== */
/* pro46 (ধাপ ৫গ): Gradient Mesh — রঙের গ্রিড → মসৃণ (bicubic) ছবি। সম্পাদনযোগ্য, কিন্তু ভেক্টর নয় (raster) */
(function(){
const $=id=>document.getElementById(id);
const st=document.createElement('style');
st.textContent=`.p46 h3{display:flex;justify-content:space-between;align-items:center;margin:0 0 8px;font-size:16px}
.p46 .cvw{position:relative;margin:18px 16px;border-radius:10px;border:1px solid #fff3;background:#222}
.p46 canvas{display:block;width:100%;height:auto;border-radius:10px}
.p46 .nd{position:absolute;width:30px;height:30px;margin:-15px 0 0 -15px;border-radius:50%;border:3px solid #fff;box-shadow:0 0 0 2px #0008;padding:0}
.p46 .nd.on{border-color:#ffd400;transform:scale(1.25)}
.p46 .rw{display:flex;gap:6px;align-items:center;flex-wrap:wrap;margin-top:8px}.p46 button.b{min-height:44px;padding:0 12px;border-radius:10px;border:1px solid #fff3;background:#2a2a40;color:#fff;font-size:14px}
.p46 button.pri{background:#00a37a;flex:1}.p46 input[type=color]{width:56px;height:44px;border:1px solid #fff4;border-radius:10px;background:none;padding:2px}.p46 .lb{font-size:13px;color:#b8b8d0}`;
document.head.appendChild(st);

const hexOK=c=>typeof c==='string'&&/^#[0-9a-f]{6}$/i.test(c);
const rgb=c=>{c=(c||'#888888').replace('#','');if(c.length===3)c=c.split('').map(x=>x+x).join('');return [parseInt(c.slice(0,2),16),parseInt(c.slice(2,4),16),parseInt(c.slice(4,6),16)];};
const hex=(r,g,b)=>'#'+[r,g,b].map(v=>Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0')).join('');
const cr=(a,b,c,d,t)=>b+.5*t*(c-a+t*(2*a-5*b+4*c-d+t*(3*(b-c)+d-a)));

function paint(cv,m,W,H){
  cv.width=W;cv.height=H;const ctx=cv.getContext('2d'),img=ctx.createImageData(W,H),R=m.r,C=m.c;
  const px=m.col.map(rgb),at=(i,j)=>px[Math.max(0,Math.min(R-1,i))*C+Math.max(0,Math.min(C-1,j))];
  for(let y=0;y<H;y++){
    const fy=H>1?y/(H-1)*(R-1):0;let i=Math.min(R-2,Math.floor(fy));if(i<0)i=0;const ty=R>1?fy-i:0;
    for(let x=0;x<W;x++){
      const fx=W>1?x/(W-1)*(C-1):0;let j=Math.min(C-2,Math.floor(fx));if(j<0)j=0;const tx=C>1?fx-j:0;
      const o=(y*W+x)*4;
      for(let ch=0;ch<3;ch++){
        const row=k=>cr(at(i+k,j-1)[ch],at(i+k,j)[ch],at(i+k,j+1)[ch],at(i+k,j+2)[ch],tx);
        img.data[o+ch]=Math.max(0,Math.min(255,cr(row(-1),row(0),row(1),row(2),ty)));
      }
      img.data[o+3]=255;
    }
  }
  ctx.putImageData(img,0,0);
}
function resample(m,R,C){
  const out=[];const px=m.col.map(rgb);
  for(let i=0;i<R;i++)for(let j=0;j<C;j++){
    const fy=R>1?i/(R-1)*(m.r-1):0,fx=C>1?j/(C-1)*(m.c-1):0,i0=Math.min(m.r-2<0?0:m.r-2,Math.floor(fy)),j0=Math.min(m.c-2<0?0:m.c-2,Math.floor(fx));
    const ty=fy-i0,tx=fx-j0,g=(a,b)=>px[Math.min(m.r-1,a)*m.c+Math.min(m.c-1,b)];
    const c=[0,1,2].map(ch=>{const t=g(i0,j0)[ch]*(1-tx)+g(i0,j0+1)[ch]*tx,b=g(i0+1,j0)[ch]*(1-tx)+g(i0+1,j0+1)[ch]*tx;return t*(1-ty)+b*ty;});
    out.push(hex(c[0],c[1],c[2]));
  }
  return {r:R,c:C,col:out};
}
function seed(R,C){
  const a=rgb(cur.fill),b=rgb(cur.fill2||'#00cec9'),col=[];
  for(let i=0;i<R;i++)for(let j=0;j<C;j++){
    const t=(i/(R-1||1)+j/(C-1||1))/2,j2=(Math.sin(i*2.1+j*3.7)*.5+.5)*40-20;
    col.push(hex(a[0]+(b[0]-a[0])*t+j2,a[1]+(b[1]-a[1])*t-j2/2,a[2]+(b[2]-a[2])*t+j2/3));
  }
  return {r:R,c:C,col};
}
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p46">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};
const closeM=()=>{try{closeModal();}catch(e){$('modal').classList.remove('show');}};

let M=null; // {mesh,sel,target,box}
function start(){
  const S=getSels();let target=null,box=null;
  if(S.length===1&&S[0].type==='image'&&S[0].mesh){target=S[0];box={x:target.x,y:target.y,w:target.w,h:target.h};}
  else if(S.length){const U=unionBox(S);box={x:U.x,y:U.y,w:U.w,h:U.h};}
  else{const w=doc.w*.7,h=doc.h*.7;box={x:doc.ax+(doc.w-w)/2,y:doc.ay+(doc.h-h)/2,w,h};}
  M={mesh:target?JSON.parse(JSON.stringify(target.mesh)):seed(3,3),sel:0,target,box};
  draw(true);
}
function draw(full){
  const m=M.mesh,asp=M.box.h/M.box.w;
  if(full){
    open(`<h3>🕸 Gradient Mesh <button class="mini" data-p46="x">✕</button></h3>
    <div class="lb">রঙের বিন্দুতে ট্যাপ করে রং বদলান। ${M.target?'(এডিট মোড)':'(নতুন মেশ — '+(getSels().length?'সিলেক্ট করা জায়গার মাপে':'আর্টবোর্ডের মাঝে')+')'}</div>
    <div class="cvw" id="mw"><canvas id="mc"></canvas><div id="mn"></div></div>
    <div class="rw"><span class="lb">নির্বাচিত বিন্দু</span><input type="color" id="mcol"><button class="b" data-p46="rand">🎲 র‍্যান্ডম</button></div>
    <div class="rw"><span class="lb">সারি</span><button class="b" data-p46="r-">−</button><b id="mrv"></b><button class="b" data-p46="r+">＋</button>
      <span class="lb" style="margin-left:10px">কলাম</span><button class="b" data-p46="c-">−</button><b id="mcv"></b><button class="b" data-p46="c+">＋</button></div>
    <div class="rw"><button class="b" data-p46="x">বাতিল</button><button class="b pri" data-p46="ok">✓ ${M.target?'আপডেট':'তৈরি করুন'}</button></div>
    <div class="lb" style="margin-top:8px;font-size:12px">মেশ একটা ছবি হিসেবে তৈরি হয় (ভেক্টর নয়) — সাইজ বদলালে মসৃণই থাকে, তবে অনেক বড় করলে সামান্য ঝাপসা হতে পারে।</div>`);
  }
  const cv=$('mc');if(!cv)return;
  const W=Math.min(200,Math.max(60,Math.round(200)));paint(cv,m,W,Math.max(40,Math.round(W*asp)));
  $('mn').innerHTML=m.col.map((c,k)=>{const i=Math.floor(k/m.c),j=k%m.c;return `<button class="nd${k===M.sel?' on':''}" data-p46="nd" data-k="${k}" style="left:${m.c>1?j/(m.c-1)*100:50}%;top:${m.r>1?i/(m.r-1)*100:50}%;background:${c}"></button>`;}).join('');
  $('mcol').value=m.col[M.sel];$('mrv').textContent=m.r;$('mcv').textContent=m.c;
}
function commitMesh(){
  const m=M.mesh,asp=M.box.h/M.box.w,W=384,H=Math.max(48,Math.round(W*asp)),cv=document.createElement('canvas');
  paint(cv,m,W,H);const aid=addAsset(cv.toDataURL('image/png'));
  if(M.target){M.target.aid=aid;M.target.mesh=JSON.parse(JSON.stringify(m));}
  else{const s=base('image',{aid,x:M.box.x,y:M.box.y,w:M.box.w,h:M.box.h,op:1,mesh:JSON.parse(JSON.stringify(m))});s.name='Mesh '+s.id;doc.shapes.push(s);selIds=[s.id];}
  commit();fullRender();try{renderProps();updateBars();}catch(e){}
}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p46]');if(!t||!M)return;
  e.stopPropagation();const k=t.dataset.p46,m=M.mesh;
  if(k==='x'){M=null;closeM();return;}
  if(k==='ok'){commitMesh();M=null;closeM();toast('Mesh তৈরি হয়েছে',1600);return;}
  if(k==='nd'){M.sel=+t.dataset.k;draw();return;}
  if(k==='rand'){M.mesh={r:m.r,c:m.c,col:m.col.map(()=>hex(Math.random()*255,Math.random()*255,Math.random()*255))};draw();return;}
  const R=m.r+(k==='r+'?1:k==='r-'?-1:0),C=m.c+(k==='c+'?1:k==='c-'?-1:0);
  if(R<2||C<2||R>6||C>6)return;
  M.mesh=resample(m,R,C);M.sel=0;draw();
},true);
document.addEventListener('input',e=>{
  if(e.target.id==='mcol'&&M){M.mesh.col[M.sel]=e.target.value;draw();}
},true);
const pop=$('more-pop');
const b=document.createElement('button');b.className='btn sm';b.id='sb-mesh';b.textContent='🕸 Gradient Mesh';b.addEventListener('click',start);(pop||$('selbar')).appendChild(b);
window.__p46={start};
})();

;
/* ==== pro47.js ==== */
/* pro47 (ধাপ ৬ক): Image Adjust — Brightness, Contrast, Saturation, Hue, Blur, Sharpen, Gray/Invert/Sepia, Curves (SVG ফিল্টার; নন-ডিস্ট্রাকটিভ) */
(function(){
const $=id=>document.getElementById(id);
const st=document.createElement('style');
st.textContent=`.p47 h3{display:flex;justify-content:space-between;align-items:center;margin:0 0 8px;font-size:16px}
.p47 label{display:flex;align-items:center;gap:8px;margin:8px 0;font-size:13px}.p47 label span{width:82px;flex:none;color:#b8b8d0}.p47 input[type=range]{flex:1}.p47 label b{width:40px;text-align:right}
.p47 .rw{display:flex;gap:6px;flex-wrap:wrap;margin:8px 0}.p47 button.b{min-height:44px;padding:0 12px;border-radius:10px;border:1px solid #fff3;background:#2a2a40;color:#fff;font-size:14px}
.p47 button.on{background:#6c5ce7}.p47 button.pri{background:#00a37a}
.p47 canvas{display:block;width:100%;max-width:300px;aspect-ratio:1;margin:6px auto;background:#12121f;border:1px solid #fff3;border-radius:10px;touch-action:none}`;
document.head.appendChild(st);

const DEF=()=>({b:0,c:0,s:0,h:0,bl:0,sh:0,gray:false,inv:false,sep:false,cv:{m:[[0,0],[1,1]]}});
const isDefCurve=p=>!p||(p.length===2&&p[0][0]===0&&p[0][1]===0&&p[1][0]===1&&p[1][1]===1);
function active(a){
  if(!a)return false;
  return a.b||a.c||a.s||a.h||a.bl||a.sh||a.gray||a.inv||a.sep||(a.cv&&['m','r','g','b'].some(k=>!isDefCurve(a.cv[k])));
}
/* মনোটোন কিউবিক ইন্টারপোলেশন (ওভারশুট ছাড়া) */
function curveFn(pts){
  const P=pts.slice().sort((p,q)=>p[0]-q[0]),n=P.length;
  if(n<2)return x=>x;
  const dx=[],m=[],c=[];
  for(let i=0;i<n-1;i++){dx.push(Math.max(1e-6,P[i+1][0]-P[i][0]));m.push((P[i+1][1]-P[i][1])/dx[i]);}
  c.push(m[0]);
  for(let i=1;i<n-1;i++)c.push(m[i-1]*m[i]<=0?0:(m[i-1]+m[i])/2);
  c.push(m[n-2]);
  for(let i=0;i<n-1;i++){
    if(m[i]===0){c[i]=0;c[i+1]=0;continue;}
    const a=c[i]/m[i],b=c[i+1]/m[i],h=Math.hypot(a,b);
    if(h>3){const t=3/h;c[i]=t*a*m[i];c[i+1]=t*b*m[i];}
  }
  return x=>{
    if(x<=P[0][0])return P[0][1];if(x>=P[n-1][0])return P[n-1][1];
    let i=0;while(i<n-2&&x>P[i+1][0])i++;
    const h=dx[i],t=(x-P[i][0])/h,t2=t*t,t3=t2*t;
    return (2*t3-3*t2+1)*P[i][1]+(t3-2*t2+t)*h*c[i]+(-2*t3+3*t2)*P[i+1][1]+(t3-t2)*h*c[i+1];
  };
}
const table=(fns)=>{const N=33,o=[];for(let i=0;i<N;i++){let v=i/(N-1);fns.forEach(f=>{v=f(v);});o.push(Math.max(0,Math.min(1,v)).toFixed(4));}return o.join(' ');};
function filterFor(s){
  const a=s.adj,id='ia'+s.id;let f='';
  const k=1+a.c/100*(a.c>0?1.5:1),ic=.5-.5*k+a.b/200;
  if(a.b||a.c)f+=`<feComponentTransfer><feFuncR type="linear" slope="${k.toFixed(3)}" intercept="${ic.toFixed(3)}"/><feFuncG type="linear" slope="${k.toFixed(3)}" intercept="${ic.toFixed(3)}"/><feFuncB type="linear" slope="${k.toFixed(3)}" intercept="${ic.toFixed(3)}"/></feComponentTransfer>`;
  const cv=a.cv||{};
  if(['m','r','g','b'].some(q=>!isDefCurve(cv[q]))){
    const M=isDefCurve(cv.m)?null:curveFn(cv.m);
    const ch=q=>{const fs=[];if(M)fs.push(M);if(!isDefCurve(cv[q]))fs.push(curveFn(cv[q]));return fs.length?table(fs):'0 1';};
    f+=`<feComponentTransfer><feFuncR type="table" tableValues="${ch('r')}"/><feFuncG type="table" tableValues="${ch('g')}"/><feFuncB type="table" tableValues="${ch('b')}"/></feComponentTransfer>`;
  }
  if(a.s)f+=`<feColorMatrix type="saturate" values="${Math.max(0,1+a.s/100).toFixed(3)}"/>`;
  if(a.h)f+=`<feColorMatrix type="hueRotate" values="${a.h}"/>`;
  if(a.gray)f+=`<feColorMatrix type="saturate" values="0"/>`;
  if(a.sep)f+=`<feColorMatrix type="matrix" values="0.393 0.769 0.189 0 0  0.349 0.686 0.168 0 0  0.272 0.534 0.131 0 0  0 0 0 1 0"/>`;
  if(a.inv)f+=`<feComponentTransfer><feFuncR type="table" tableValues="1 0"/><feFuncG type="table" tableValues="1 0"/><feFuncB type="table" tableValues="1 0"/></feComponentTransfer>`;
  if(a.sh){const q=a.sh/100*1.5;f+=`<feConvolveMatrix order="3" kernelMatrix="0 ${-q} 0 ${-q} ${1+4*q} ${-q} 0 ${-q} 0" divisor="1" preserveAlpha="true"/>`;}
  if(a.bl)f+=`<feGaussianBlur stdDeviation="${a.bl}"/>`;
  return `<filter id="${id}" x="-15%" y="-15%" width="130%" height="130%" color-interpolation-filters="sRGB">${f}</filter>`;
}
const oad=window.allDefs;
window.allDefs=function(list){
  let r=oad(list);
  try{r+=(list||[]).filter(s=>s.type==='image'&&active(s.adj)).map(filterFor).join('');}catch(e){}
  return r;
};
const og=window.geom;
window.geom=function(s,a,ex){
  const r=og(s,a,ex);
  return (s.type==='image'&&active(s.adj))?`<g filter="url(#ia${s.id})">${r}</g>`:r;
};

/* ---------- ডায়ালগ ---------- */
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p47">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};
const closeM=()=>{try{closeModal();}catch(e){$('modal').classList.remove('show');}};
const targets=()=>getSels().filter(s=>s.type==='image');
let ch='m',curveOpen=false,sel=-1,drag=false;
const SL=[['b','Brightness',-100,100],['c','Contrast',-100,100],['s','Saturation',-100,100],['h','Hue',-180,180],['bl','Blur',0,30],['sh','Sharpen',0,100]];
function A(){const T=targets();if(!T.length)return null;if(!T[0].adj)T[0].adj=DEF();return T[0].adj;}
function dlg(){
  const T=targets();if(!T.length){toast('আগে একটা ছবি সিলেক্ট করুন',2200);return;}
  const a=A();
  open(`<h3>🖼 Image Adjust <button class="mini" data-p47="x">✕</button></h3>
  ${SL.map(([k,l,mn,mx])=>`<label><span>${l}</span><input type="range" data-p47r="${k}" min="${mn}" max="${mx}" value="${a[k]||0}"><b id="p47v-${k}">${a[k]||0}</b></label>`).join('')}
  <div class="rw"><button class="b${a.gray?' on':''}" data-p47="tg" data-k="gray">Gray</button><button class="b${a.inv?' on':''}" data-p47="tg" data-k="inv">Invert</button><button class="b${a.sep?' on':''}" data-p47="tg" data-k="sep">Sepia</button>
   <button class="b${curveOpen?' on':''}" data-p47="curves">📈 Curves</button><button class="b" data-p47="reset">↺ রিসেট</button></div>
  ${curveOpen?`<div class="rw">${[['m','RGB'],['r','R'],['g','G'],['b','B']].map(([k,l])=>`<button class="b${ch===k?' on':''}" data-p47="ch" data-k="${k}">${l}</button>`).join('')}<button class="b" data-p47="delpt">পয়েন্ট মুছুন</button></div><canvas id="p47cv" width="256" height="256"></canvas><div class="muted" style="font-size:12px;color:#8a8aa8;text-align:center">ফাঁকা জায়গায় ট্যাপ = নতুন পয়েন্ট, টেনে বদলান</div>`:''}
  <div class="rw"><button class="b pri" data-p47="x" style="flex:1">✓ হয়েছে</button></div>`);
  if(curveOpen)drawCurve();
}
function apply(fn){targets().forEach(s=>{if(!s.adj)s.adj=DEF();fn(s.adj);});render();}
function pts(){const a=A();a.cv=a.cv||{};if(!a.cv[ch])a.cv[ch]=[[0,0],[1,1]];return a.cv[ch];}
function drawCurve(){
  const cv=$('p47cv');if(!cv)return;const g=cv.getContext('2d'),p=pts();
  g.clearRect(0,0,256,256);g.strokeStyle='#ffffff22';g.lineWidth=1;
  for(let i=1;i<4;i++){g.beginPath();g.moveTo(i*64,0);g.lineTo(i*64,256);g.moveTo(0,i*64);g.lineTo(256,i*64);g.stroke();}
  g.strokeStyle='#ffffff55';g.beginPath();g.moveTo(0,256);g.lineTo(256,0);g.stroke();
  const col={m:'#ffffff',r:'#ff5252',g:'#4cd964',b:'#4aa3ff'}[ch];
  const f=curveFn(p);g.strokeStyle=col;g.lineWidth=2.5;g.beginPath();
  for(let x=0;x<=256;x+=2){const y=Math.max(0,Math.min(1,f(x/256)));x?g.lineTo(x,256-y*256):g.moveTo(x,256-y*256);}g.stroke();
  p.forEach((q,i)=>{g.beginPath();g.arc(q[0]*256,256-q[1]*256,i===sel?9:7,0,7);g.fillStyle=i===sel?'#ffd400':col;g.fill();g.strokeStyle='#000';g.lineWidth=1.5;g.stroke();});
}
function cpos(e){const r=$('p47cv').getBoundingClientRect();return [Math.max(0,Math.min(1,(e.clientX-r.left)/r.width)),Math.max(0,Math.min(1,1-(e.clientY-r.top)/r.height))];}
document.addEventListener('pointerdown',e=>{
  if(e.target.id!=='p47cv')return;e.preventDefault();
  const p=pts(),[x,y]=cpos(e);let bi=-1,bd=.085;
  p.forEach((q,i)=>{const d=Math.hypot(q[0]-x,q[1]-y);if(d<bd){bd=d;bi=i;}});
  if(bi<0){p.push([x,y]);p.sort((a,b)=>a[0]-b[0]);bi=p.findIndex(q=>q[0]===x&&q[1]===y);}
  sel=bi;drag=true;e.target.setPointerCapture&&e.target.setPointerCapture(e.pointerId);drawCurve();
},true);
document.addEventListener('pointermove',e=>{
  if(!drag||e.target.id!=='p47cv')return;e.preventDefault();
  const p=pts(),[x,y]=cpos(e),q=p[sel];if(!q)return;
  const end=sel===0||sel===p.length-1;
  if(!end){const lo=p[sel-1][0]+.02,hi=p[sel+1][0]-.02;q[0]=Math.max(lo,Math.min(hi,x));}
  q[1]=y;drawCurve();apply(()=>{});
},true);
const endD=()=>{if(drag){drag=false;commit();}};
document.addEventListener('pointerup',endD,true);document.addEventListener('pointercancel',endD,true);

document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p47]');if(!t)return;
  e.stopPropagation();const k=t.dataset.p47;
  if(k==='x'){closeM();return;}
  if(k==='tg'){apply(a=>{a[t.dataset.k]=!a[t.dataset.k];});commit();dlg();}
  else if(k==='reset'){targets().forEach(s=>{s.adj=DEF();});commit();render();dlg();}
  else if(k==='curves'){curveOpen=!curveOpen;sel=-1;dlg();}
  else if(k==='ch'){ch=t.dataset.k;sel=-1;dlg();}
  else if(k==='delpt'){const p=pts();if(sel>0&&sel<p.length-1){p.splice(sel,1);sel=-1;drawCurve();apply(()=>{});commit();}}
},true);
document.addEventListener('input',e=>{
  const t=e.target;if(!(t.dataset&&t.dataset.p47r))return;
  const k=t.dataset.p47r,v=parseFloat(t.value);const o=$('p47v-'+k);if(o)o.textContent=v;
  apply(a=>{a[k]=v;});
},true);
document.addEventListener('change',e=>{if(e.target.dataset&&e.target.dataset.p47r)commit();},true);

const pop=$('more-pop');
const b=document.createElement('button');b.className='btn sm';b.id='sb-imgadj';b.textContent='🖼 Image Adjust';b.addEventListener('click',dlg);(pop||$('selbar')).appendChild(b);
window.__p47={dlg,filterFor,curveFn};
})();

;
/* ==== pro48.js ==== */
/* pro48 (ধাপ ৬খ): Export Pro — সিলেকশন এক্সপোর্ট, Slices (ZIP), Bleed, Crop Marks */
(function(){
const $=id=>document.getElementById(id);
const st=document.createElement('style');
st.textContent=`.p48 h3{display:flex;justify-content:space-between;align-items:center;margin:0 0 8px;font-size:16px}
.p48 .rw{display:flex;gap:6px;flex-wrap:wrap;align-items:center;margin:8px 0}.p48 button.b{min-height:44px;padding:0 12px;border-radius:10px;border:1px solid #fff3;background:#2a2a40;color:#fff;font-size:14px}
.p48 button.on{background:#6c5ce7}.p48 button.pri{background:#00a37a}.p48 .lb{font-size:13px;color:#b8b8d0}
.p48 input[type=number]{width:70px;height:44px;background:#12121f;color:#fff;border:1px solid #555;border-radius:10px;text-align:center;font-size:16px}
.p48 .sl{display:flex;align-items:center;gap:8px;background:#12121f;border-radius:10px;padding:6px 10px;margin:4px 0;font-size:13px}.p48 .sl span{flex:1}`;
document.head.appendChild(st);

const MM=96/25.4;
const E=window.__ex2=window.__ex2||{mode:'art',fmt:'png',scale:1,pad:0,marks:false,trans:false,showSl:false};
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p48">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};
const closeM=()=>{try{closeModal();}catch(e){$('modal').classList.remove('show');}};
const bleedPx=()=>Math.max(0,(doc.bleedMM||0)*MM);

/* ---------- সাময়িকভাবে doc বদলে চালানো ---------- */
async function withDoc(box,shapes,bgOn,fn){
  const keep={ax:doc.ax,ay:doc.ay,w:doc.w,h:doc.h,shapes:doc.shapes,bgOn:doc.bgOn,next:doc.next};
  doc.ax=box.x;doc.ay=box.y;doc.w=box.w;doc.h=box.h;doc.shapes=shapes;if(bgOn!=null)doc.bgOn=bgOn;
  try{return await fn();}finally{Object.assign(doc,keep);}
}
const mkRect=(x,y,w,h,fill)=>{const s=base('rect',{x,y,w,h,r:0,fill,fillOn:true,grad:false,sw:0});s.stroke='none';return s;};
const nd=(x,y)=>({x,y,ix:x,iy:y,ox:x,oy:y});
function frameShape(O,I,fill){ // O বাইরের বক্স, I ভেতরের বক্স (evenodd) 
  const sub=B=>[nd(B.x,B.y),nd(B.x+B.w,B.y),nd(B.x+B.w,B.y+B.h),nd(B.x,B.y+B.h)];
  const s=base('path',{nodes:sub(O),closed:true,more:[{nodes:sub(I),closed:true}],fill,fillOn:true,grad:false,sw:0});s.stroke='none';return s;
}
function artboardJob(){
  const A={x:doc.ax,y:doc.ay,w:doc.w,h:doc.h},b=bleedPx(),len=16,gap=6;
  const m=b+(E.marks?gap+len+2:0);
  const box={x:A.x-m,y:A.y-m,w:A.w+2*m,h:A.h+2*m};
  const bl={x:A.x-b,y:A.y-b,w:A.w+2*b,h:A.h+2*b};
  const list=[];
  if(doc.bgOn)list.push(mkRect(bl.x,bl.y,bl.w,bl.h,doc.bg));
  doc.shapes.filter(s=>s.vis).forEach(s=>list.push(s));
  if(m>b){list.push(frameShape(box,bl,'#ffffff'));}
  if(E.marks){
    const L=(x1,y1,x2,y2)=>{const s=base('line',{x1,y1,x2,y2,sw:1,stroke:'#000000',fillOn:false});return s;};
    [[A.x,A.y,-1,-1],[A.x+A.w,A.y,1,-1],[A.x,A.y+A.h,-1,1],[A.x+A.w,A.y+A.h,1,1]].forEach(([cx,cy,dx,dy])=>{
      const off=b+gap;
      list.push(L(cx+dx*off,cy,cx+dx*(off+len),cy),L(cx,cy+dy*off,cx,cy+dy*(off+len)));
    });
  }
  return {box,list,solid:true};
}
function selJob(){
  const S=getSels();if(!S.length)return null;
  const set=new Set(S);S.forEach(s=>{if(s.gid)doc.shapes.forEach(o=>{if(o.gid===s.gid)set.add(o);});});
  const L=doc.shapes.filter(s=>set.has(s)&&s.vis),U=unionBox(L),p=E.pad||0;
  return {box:{x:U.x-p,y:U.y-p,w:U.w+2*p,h:U.h+2*p},list:L,solid:false};
}
/* ---------- ফাইল তৈরি ---------- */
async function render1(job,fmt,bgOn){
  return withDoc(job.box,job.list,bgOn,async()=>{
    if(fmt==='svg')return new Blob([buildSVG({transparent:E.trans})],{type:'image/svg+xml'});
    const jpgLike=(fmt==='jpg'||fmt==='pdf');
    const c=await svgToCanvas(E.scale,jpgLike||job.solid,E.trans&&fmt==='png'&&!job.solid);
    if(fmt==='png')return await new Promise(r=>c.toBlob(r,'image/png'));
    if(fmt==='jpg')return await new Promise(r=>c.toBlob(r,'image/jpeg',.93));
    const b64=c.toDataURL('image/jpeg',.93).split(',')[1],bin=atob(b64),u=new Uint8Array(bin.length);for(let k=0;k<bin.length;k++)u[k]=bin.charCodeAt(k);
    return makePDFn([{jpg:u,wpx:c.width,hpx:c.height,W:Math.round(job.box.w*.75),H:Math.round(job.box.h*.75)}]);
  });
}
/* ---------- ZIP (STORE) ---------- */
const CT=(()=>{const t=[];for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=c&1?0xEDB88320^(c>>>1):c>>>1;t.push(c>>>0);}return t;})();
const crc=u=>{let c=0xFFFFFFFF;for(let i=0;i<u.length;i++)c=CT[(c^u[i])&255]^(c>>>8);return (c^0xFFFFFFFF)>>>0;};
async function zip(files){
  const enc=new TextEncoder(),parts=[],cen=[];let off=0;
  const w16=v=>new Uint8Array([v&255,v>>8&255]),w32=v=>new Uint8Array([v&255,v>>8&255,v>>16&255,v>>24&255]);
  const cat=(...a)=>{const n=a.reduce((s,x)=>s+x.length,0),o=new Uint8Array(n);let p=0;a.forEach(x=>{o.set(x,p);p+=x.length;});return o;};
  for(const f of files){
    const data=new Uint8Array(await f.blob.arrayBuffer()),nm=enc.encode(f.name),cr=crc(data);
    const lh=cat(w32(0x04034b50),w16(20),w16(0x0800),w16(0),w16(0),w16(0x21),w32(cr),w32(data.length),w32(data.length),w16(nm.length),w16(0),nm);
    parts.push(lh,data);
    cen.push(cat(w32(0x02014b50),w16(20),w16(20),w16(0x0800),w16(0),w16(0),w16(0x21),w32(cr),w32(data.length),w32(data.length),w16(nm.length),w16(0),w16(0),w16(0),w16(0),w32(0),w32(off),nm));
    off+=lh.length+data.length;
  }
  const cd=cat(...cen);
  parts.push(cd,cat(w32(0x06054b50),w16(0),w16(0),w16(files.length),w16(files.length),w32(cd.length),w32(off),w16(0)));
  return new Blob(parts,{type:'application/zip'});
}
window.__zip=zip;
const slug=s=>String(s).replace(/[^\wঀ-৿\- ]/g,'').trim().replace(/\s+/g,'-')||'slice';

async function doExport2(){
  const name=(typeof projName==='function'?projName():'illustra');
  try{
    toast('তৈরি হচ্ছে…',1500);
    if(E.mode==='art'){
      const j=artboardJob(),ext=E.fmt;
      const b=await render1(j,E.fmt,false);saveFile(b,name+(E.marks||bleedPx()?'-print':'')+'.'+ext,'pic');
    }else if(E.mode==='sel'){
      const j=selJob();if(!j){toast('আগে কিছু সিলেক্ট করুন',2500);return;}
      const b=await render1(j,E.fmt,false);saveFile(b,name+'-selection.'+E.fmt,'pic');
    }else{
      const S=doc.slices||[];if(!S.length){toast('কোনো slice নেই',2500);return;}
      const files=[];
      for(let i=0;i<S.length;i++){
        const s=S[i],ext=E.fmt==='pdf'?'png':E.fmt;
        const b=await render1({box:{x:s.x,y:s.y,w:s.w,h:s.h},list:doc.shapes.filter(q=>q.vis),solid:false},ext,null);
        files.push({name:String(i+1).padStart(2,'0')+'-'+slug(s.n)+'.'+ext,blob:b});
      }
      saveFile(await zip(files),name+'-slices.zip','pic');
    }
  }catch(e){console.warn(e);toast('এক্সপোর্ট ব্যর্থ: '+(e.message||e),4000);}
}

/* ---------- ডায়ালগ ---------- */
function dlg(){
  const S=doc.slices||[],b=bleedPx();
  open(`<h3>📤 Export Pro <button class="mini" data-p48="x">✕</button></h3>
  <div class="rw">${[['art','আর্টবোর্ড (Bleed/Marks)'],['sel','সিলেকশন'],['sl','Slices (ZIP)']].map(([k,l])=>`<button class="b${E.mode===k?' on':''}" data-p48="mode" data-k="${k}">${l}</button>`).join('')}</div>
  <div class="rw"><span class="lb">ফরম্যাট</span>${['png','jpg','pdf','svg'].map(f=>`<button class="b${E.fmt===f?' on':''}" data-p48="fmt" data-k="${f}">${f.toUpperCase()}</button>`).join('')}</div>
  <div class="rw"><span class="lb">স্কেল</span>${[1,2,3,4].map(v=>`<button class="b${E.scale===v?' on':''}" data-p48="sc" data-k="${v}">${v}x</button>`).join('')}</div>
  ${E.mode==='art'?`<div class="rw"><span class="lb">Bleed (mm)</span><input type="number" id="p48-bl" min="0" max="20" step="0.5" value="${doc.bleedMM||0}"><span class="lb" id="p48-blpx">${b?Math.round(b)+' px':''}</span></div>
  <div class="rw"><button class="b${E.marks?' on':''}" data-p48="marks">✚ Crop Marks ${E.marks?'চালু':'বন্ধ'}</button></div>
  <div class="lb" style="font-size:12px">Bleed চালু থাকলে ক্যানভাসে লাল ড্যাশ লাইনে দেখা যায়। শেপ আর্টবোর্ডের বাইরে বাড়িয়ে রাখলে সেটা Bleed এ ছাপা হবে।</div>`:''}
  ${E.mode==='sel'?`<div class="rw"><span class="lb">চারপাশে ফাঁক (px)</span><input type="number" id="p48-pad" min="0" max="500" value="${E.pad}"></div><div class="lb" style="font-size:12px">${getSels().length?getSels().length+'টি শেপ সিলেক্ট করা':'<span style="color:#f1c40f">আগে কিছু সিলেক্ট করুন</span>'}</div>`:''}
  ${E.mode==='sl'?`<div class="rw"><button class="b" data-p48="sladd">＋ সিলেকশন থেকে</button><input type="number" id="p48-r" min="1" max="12" value="2"><span class="lb">×</span><input type="number" id="p48-c" min="1" max="12" value="2"><button class="b" data-p48="slgrid">▦ গ্রিড</button><button class="b${E.showSl?' on':''}" data-p48="slshow">👁</button></div>
  ${S.length?S.map((s,i)=>`<div class="sl"><span>${i+1}. ${s.n} — ${Math.round(s.w)}×${Math.round(s.h)}</span><button class="b" data-p48="sldel" data-i="${i}" style="min-height:36px">✕</button></div>`).join(''):'<div class="lb">এখনো কোনো slice নেই</div>'}`:''}
  ${(E.fmt==='png'&&E.mode!=='art')?`<div class="rw"><button class="b${E.trans?' on':''}" data-p48="trans">ব্যাকগ্রাউন্ড ছাড়া (Transparent) ${E.trans?'✓':''}</button></div>`:''}
  <div class="rw"><button class="b pri" data-p48="go" style="flex:1">⬇ এক্সপোর্ট</button></div>
  ${E.fmt==='pdf'?'<div class="lb" style="font-size:12px">PDF এ ছবি (raster) থাকে, ভেক্টর নয়।</div>':''}`);
}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p48]');if(!t)return;
  e.stopPropagation();const k=t.dataset.p48;
  if(k==='x')closeM();
  else if(k==='mode'){E.mode=t.dataset.k;dlg();}
  else if(k==='fmt'){E.fmt=t.dataset.k;dlg();}
  else if(k==='sc'){E.scale=+t.dataset.k;dlg();}
  else if(k==='marks'){E.marks=!E.marks;dlg();}
  else if(k==='trans'){E.trans=!E.trans;dlg();}
  else if(k==='slshow'){E.showSl=!E.showSl;dlg();render();}
  else if(k==='sladd'){const S=getSels();if(!S.length){toast('আগে কিছু সিলেক্ট করুন',2200);return;}const U=unionBox(S);(doc.slices=doc.slices||[]).push({n:'Slice '+(doc.slices.length+1),x:Math.round(U.x),y:Math.round(U.y),w:Math.round(U.w),h:Math.round(U.h)});E.showSl=true;commit();dlg();render();}
  else if(k==='slgrid'){const R=Math.max(1,Math.min(12,+$('p48-r').value||1)),C=Math.max(1,Math.min(12,+$('p48-c').value||1));
    const w=doc.w/C,h=doc.h/R;doc.slices=doc.slices||[];
    for(let i=0;i<R;i++)for(let j=0;j<C;j++)doc.slices.push({n:'Slice '+(doc.slices.length+1),x:Math.round(doc.ax+j*w),y:Math.round(doc.ay+i*h),w:Math.round(w),h:Math.round(h)});
    E.showSl=true;commit();dlg();render();}
  else if(k==='sldel'){doc.slices.splice(+t.dataset.i,1);commit();dlg();render();}
  else if(k==='go')doExport2();
},true);
document.addEventListener('input',e=>{
  const t=e.target;
  if(t.id==='p48-bl'){doc.bleedMM=Math.max(0,Math.min(20,parseFloat(t.value)||0));const o=$('p48-blpx');if(o)o.textContent=bleedPx()?Math.round(bleedPx())+' px':'';render();}
  else if(t.id==='p48-pad')E.pad=Math.max(0,parseFloat(t.value)||0);
},true);
document.addEventListener('change',e=>{if(e.target.id==='p48-bl')commit();},true);

/* ---------- ক্যানভাস ওভারলে: Bleed গাইড ও Slice বক্স ---------- */
const NS='http://www.w3.org/2000/svg',ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  try{
    const z=view.z,g=document.createElementNS(NS,'g');g.setAttribute('pointer-events','none');let h='';
    const b=bleedPx();
    if(b>0)h+=`<rect x="${doc.ax-b}" y="${doc.ay-b}" width="${doc.w+2*b}" height="${doc.h+2*b}" fill="none" stroke="#ff3b30" stroke-width="${1.2/z}" stroke-dasharray="${6/z} ${4/z}"/>`;
    if(E.showSl)(doc.slices||[]).forEach((s,i)=>{h+=`<rect x="${s.x}" y="${s.y}" width="${s.w}" height="${s.h}" fill="#00e5ff14" stroke="#00e5ff" stroke-width="${1.2/z}"/><text x="${s.x+4/z}" y="${s.y+14/z}" font-size="${12/z}" fill="#00e5ff" font-family="sans-serif">${i+1}</text>`;});
    if(h){g.innerHTML=h;over.appendChild(g);}
  }catch(e){}
};

/* বাটন: আরও-মেনু + বিদ্যমান Export শিটে */
const pop=$('more-pop'),bb=document.createElement('button');bb.className='btn sm';bb.id='sb-expro';bb.textContent='📤 Export Pro';bb.addEventListener('click',dlg);(pop||$('selbar')).appendChild(bb);
new MutationObserver(()=>{
  const sh=$('sheet');if(!sh||!sh.querySelector('#x-dl')||sh.querySelector('#x-pro'))return;
  const b=document.createElement('button');b.className='btn';b.id='x-pro';b.textContent='📤 Export Pro: Selection · Slices · Bleed · Crop Marks';b.style.cssText='width:100%;min-height:46px;margin-top:8px';b.addEventListener('click',dlg);sh.appendChild(b);
}).observe($('sheet'),{childList:true});
window.__p48={dlg,withDoc,artboardJob,zip};
})();

;
/* ==== pro49.js ==== */
/* pro49 (ধাপ ৬গ): Pixel Preview — আর্টবোর্ড ১ পিক্সেল = ১ ইউনিটে র‍্যাস্টার করে দেখায়; বেশি জুম করলে পিক্সেল গ্রিড */
(function(){
const $=id=>document.getElementById(id);
const NS='http://www.w3.org/2000/svg';
let on=false,timer=null,img=null,busy=0;
const shapesG=$('shapes');
function ensure(){
  if(img&&img.parentNode)return img;
  img=document.createElementNS(NS,'image');img.id='pxprev';img.setAttribute('pointer-events','none');img.style.imageRendering='pixelated';img.style.display='none';
  shapesG.parentNode.insertBefore(img,shapesG.nextSibling);return img;
}
function hide(){if(img)img.style.display='none';shapesG.style.opacity='';}
async function refresh(){
  if(!on)return;const my=++busy;
  try{
    const sc=Math.min(1,4096/Math.max(doc.w,doc.h));
    const c=await svgToCanvas(sc,false,!doc.bgOn);
    if(!on||my!==busy)return;
    const im=ensure();im.setAttribute('x',doc.ax);im.setAttribute('y',doc.ay);im.setAttribute('width',doc.w);im.setAttribute('height',doc.h);im.setAttribute('preserveAspectRatio','none');
    im.setAttribute('href',c.toDataURL('image/png'));im.style.display='';shapesG.style.opacity='0';
  }catch(e){}
}
function schedule(){
  if(!on)return;hide();clearTimeout(timer);timer=setTimeout(refresh,180);
}
const orr=window.render;
window.render=function(){const r=orr.apply(this,arguments);schedule();return r;};
const ofr=window.fullRender;
if(ofr)window.fullRender=function(){const r=ofr.apply(this,arguments);schedule();return r;};

/* জুম বেশি হলে পিক্সেল গ্রিড */
const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  if(!on||view.z<8)return;
  try{
    const z=view.z,r=$('cv').getBoundingClientRect();
    const x0=Math.max(doc.ax,Math.floor((0-view.x)/z)),x1=Math.min(doc.ax+doc.w,Math.ceil((r.width-view.x)/z));
    const y0=Math.max(doc.ay,Math.floor((0-view.y)/z)),y1=Math.min(doc.ay+doc.h,Math.ceil((r.height-view.y)/z));
    if((x1-x0)*(y1-y0)<=0||(x1-x0)>140||(y1-y0)>140)return;
    let d='';for(let x=x0;x<=x1;x++)d+=`M${x} ${y0}V${y1}`;for(let y=y0;y<=y1;y++)d+=`M${x0} ${y}H${x1}`;
    const p=document.createElementNS(NS,'path');p.setAttribute('d',d);p.setAttribute('stroke','#00000030');p.setAttribute('stroke-width',1/z);p.setAttribute('fill','none');p.setAttribute('pointer-events','none');
    over.insertBefore(p,over.firstChild);
  }catch(e){}
};
function toggle(){
  on=!on;const b=$('sb-pixel');if(b)b.classList.toggle('pri',on);
  if(on){toast('Pixel Preview চালু — জুম করে পিক্সেল দেখুন',2500);refresh();}
  else{busy++;hide();toast('Pixel Preview বন্ধ',1500);}
  try{renderOverlay();}catch(e){}
}
const pop=$('more-pop'),b=document.createElement('button');b.className='btn sm';b.id='sb-pixel';b.textContent='🔲 Pixel Preview';b.addEventListener('click',toggle);(pop||$('selbar')).appendChild(b);
window.__p49={toggle,isOn:()=>on};
})();

;
/* ==== pro50.js ==== */
/* pro50 (ধাপ ৬ঘ): PDF ও .ai (PDF-সামঞ্জস্যপূর্ণ) ইম্পোর্ট — ভেক্টর পাথ, রং, স্ট্রোক, ফর্ম, JPEG/RGB ছবি। টেক্সট/শেডিং/ক্লিপ বাদ। */
(function(){
const PT=96/72; // pt → px
/* ---------- বস্তু পার্সার ---------- */
class Ref{constructor(n,g){this.n=n;this.g=g;}}
class Name{constructor(v){this.v=v;}}
const WS=c=>c===32||c===10||c===13||c===9||c===12||c===0;
const DL=c=>c===40||c===41||c===60||c===62||c===91||c===93||c===123||c===125||c===47||c===37;
function parseVal(s,i){
  const n=s.length;
  while(i<n&&(WS(s.charCodeAt(i))||s[i]==='%')){if(s[i]==='%'){while(i<n&&s[i]!=='\n'&&s[i]!=='\r')i++;}else i++;}
  if(i>=n)return [undefined,i];
  const ch=s[i];
  if(ch==='/'){let j=i+1;while(j<n&&!WS(s.charCodeAt(j))&&!DL(s.charCodeAt(j)))j++;return [new Name(s.slice(i+1,j).replace(/#([0-9a-fA-F]{2})/g,(m,h)=>String.fromCharCode(parseInt(h,16)))),j];}
  if(ch==='<'&&s[i+1]==='<'){
    const o={};i+=2;
    for(;;){
      while(i<n&&WS(s.charCodeAt(i)))i++;
      if(i>=n)break;if(s[i]==='>'&&s[i+1]==='>'){i+=2;break;}
      const [k,j]=parseVal(s,i);if(!(k instanceof Name)){i=j+1;continue;}
      const [v,j2]=parseVal(s,j);o[k.v]=v;i=j2;
    }
    return [o,i];
  }
  if(ch==='<'){const j=s.indexOf('>',i);return [{hex:s.slice(i+1,j)},j+1];}
  if(ch==='['){
    const a=[];i++;
    for(;;){while(i<n&&WS(s.charCodeAt(i)))i++;if(i>=n)break;if(s[i]===']'){i++;break;}const [v,j]=parseVal(s,i);if(v===undefined)break;a.push(v);i=j;}
    return [a,i];
  }
  if(ch==='('){let d=1,j=i+1;while(j<n&&d>0){const c=s[j];if(c==='\\')j++;else if(c==='(')d++;else if(c===')')d--;j++;}return [{str:s.slice(i+1,j-1)},j];}
  // সংখ্যা / রেফ / কীওয়ার্ড
  let j=i;while(j<n&&!WS(s.charCodeAt(j))&&!DL(s.charCodeAt(j)))j++;
  const tok=s.slice(i,j);
  if(/^[+-]?(\d+\.?\d*|\.\d+)$/.test(tok)){
    if(/^\d+$/.test(tok)){
      const m=/^\s+(\d+)\s+R(?![\w])/.exec(s.slice(j,j+24));
      if(m)return [new Ref(+tok,+m[1]),j+m[0].length];
    }
    return [parseFloat(tok),j];
  }
  if(tok==='true')return [true,j];if(tok==='false')return [false,j];if(tok==='null')return [null,j];
  return [{kw:tok},j];
}
/* ---------- ডিকম্প্রেস ---------- */
async function inflate(u){
  for(const fmt of ['deflate','deflate-raw']){
    try{
      const src=fmt==='deflate-raw'?u.subarray(2):u;
      const ds=new DecompressionStream(fmt),w=ds.writable.getWriter();w.write(src).catch(()=>{});w.close().catch(()=>{});
      const r=ds.readable.getReader(),parts=[];let tot=0;
      for(;;){const {done,value}=await r.read();if(done)break;parts.push(value);tot+=value.length;if(tot>200e6)throw new Error('big');}
      const o=new Uint8Array(tot);let p=0;parts.forEach(x=>{o.set(x,p);p+=x.length;});return o;
    }catch(e){}
  }
  // আংশিক ক্ষতিগ্রস্ত স্ট্রিম: যতটা পাওয়া গেল
  throw new Error('Flate ডিকম্প্রেস ব্যর্থ');
}
function a85(u){
  let s='';for(let i=0;i<u.length;i++)s+=String.fromCharCode(u[i]);
  s=s.replace(/\s+/g,'');if(s.startsWith('<~'))s=s.slice(2);const e=s.indexOf('~>');if(e>=0)s=s.slice(0,e);
  const out=[];let t=[];
  for(const ch of s){
    if(ch==='z'&&!t.length){out.push(0,0,0,0);continue;}
    t.push(ch.charCodeAt(0)-33);
    if(t.length===5){let v=0;t.forEach(d=>v=v*85+d);out.push(v>>>24&255,v>>>16&255,v>>>8&255,v&255);t=[];}
  }
  if(t.length>1){const k=t.length;while(t.length<5)t.push(84);let v=0;t.forEach(d=>v=v*85+d);const b=[v>>>24&255,v>>>16&255,v>>>8&255,v&255];out.push(...b.slice(0,k-1));}
  return new Uint8Array(out);
}
function unpredict(u,parms){
  const pr=parms&&parms.Predictor;if(!pr||pr<10)return u;
  const col=parms.Colors||1,bpc=parms.BitsPerComponent||8,cols=parms.Columns||1,bpp=Math.max(1,col*bpc>>3),rb=(cols*col*bpc+7>>3);
  const rows=Math.floor(u.length/(rb+1)),out=new Uint8Array(rows*rb);
  for(let r=0;r<rows;r++){
    const f=u[r*(rb+1)],src=r*(rb+1)+1,dst=r*rb;
    for(let i=0;i<rb;i++){
      const x=u[src+i],a=i>=bpp?out[dst+i-bpp]:0,b=r>0?out[dst-rb+i]:0,c=(i>=bpp&&r>0)?out[dst-rb+i-bpp]:0;
      let v=x;
      if(f===1)v=x+a;else if(f===2)v=x+b;else if(f===3)v=x+((a+b)>>1);
      else if(f===4){const p=a+b-c,pa=Math.abs(p-a),pb=Math.abs(p-b),pc=Math.abs(p-c);v=x+(pa<=pb&&pa<=pc?a:pb<=pc?b:c);}
      out[dst+i]=v&255;
    }
  }
  return out;
}
/* ---------- ফাইল লোড ---------- */
async function load(buf){
  const u=new Uint8Array(buf),L=new TextDecoder('latin1');
  const head=L.decode(u.subarray(0,1024));
  const st=head.indexOf('%PDF');if(st<0)throw new Error('এটা PDF-সামঞ্জস্যপূর্ণ ফাইল নয় (পুরনো .ai হলে Illustrator এ "Create PDF Compatible File" অন করে সেভ করুন)');
  const txt=L.decode(u),objs=new Map();
  const re=/(\d+)\s+(\d+)\s+obj\b/g;let m;const found=[];
  while((m=re.exec(txt)))found.push({n:+m[1],pos:m.index+m[0].length});
  for(const f of found){
    const [v,j]=parseVal(txt,f.pos);let data=null;
    if(v&&typeof v==='object'&&!Array.isArray(v)&&!(v instanceof Ref)){
      const sm=/^\s*stream(\r\n|\n|\r)/.exec(txt.slice(j,j+12));
      if(sm){
        const s0=j+sm[0].length;let len=v.Length;
        if(len instanceof Ref){const t=objs.get(len.n);len=typeof t==='number'?t:undefined;}
        let e=(typeof len==='number'&&txt.startsWith('endstream',s0+len)||typeof len==='number'&&/^\s*endstream/.test(txt.slice(s0+len,s0+len+12)))?s0+len:txt.indexOf('endstream',s0);
        if(e<0)e=u.length;
        data=u.subarray(s0,e);
      }
    }
    if(!objs.has(f.n)||data||true)objs.set(f.n,v);
    if(data)objs.set('s'+f.n,data);
  }
  const get=o=>{let k=0;while(o instanceof Ref&&k++<20)o=objs.get(o.n);return o;};
  async function stream(o){
    const d=get(o);let ref=o;if(!(ref instanceof Ref))return null;
    let data=objs.get('s'+ref.n);if(!data)return null;
    let f=d.Filter,pm=d.DecodeParms;f=get(f);pm=get(pm);
    const fs=Array.isArray(f)?f.map(get):f?[f]:[],ps=Array.isArray(pm)?pm.map(get):pm?[pm]:[];
    for(let i=0;i<fs.length;i++){
      const nm=fs[i].v;
      if(nm==='FlateDecode'||nm==='Fl'){data=unpredict(await inflate(data),ps[i]?Object.fromEntries(Object.entries(ps[i]).map(([k,v])=>[k,get(v)])):null);}
      else if(nm==='ASCII85Decode'||nm==='A85')data=a85(data);
      else if(nm==='DCTDecode'||nm==='DCT')return {data,jpeg:true,dict:d};
      else throw new Error('অসমর্থিত ফিল্টার: '+nm);
    }
    return {data,dict:d};
  }
  // ObjStm
  for(const [k,v] of [...objs.entries()]){
    if(typeof k!=='number'||!v||v.Type===undefined||!(v.Type instanceof Name)||v.Type.v!=='ObjStm')continue;
    try{
      const sd=await stream(new Ref(k,0)),txt2=L.decode(sd.data),N=get(v.N),F=get(v.First);
      const hd=txt2.slice(0,F).trim().split(/\s+/).map(Number);
      for(let i=0;i<N;i++){const on=hd[i*2],off=hd[i*2+1];if(!objs.has(on)||objs.get(on)===undefined)objs.set(on,parseVal(txt2,F+off)[0]);}
    }catch(e){}
  }
  return {objs,get,stream};
}
/* ---------- রং ---------- */
const hx=(r,g,b)=>'#'+[r,g,b].map(v=>Math.max(0,Math.min(255,Math.round(v*255))).toString(16).padStart(2,'0')).join('');
const cmyk=(c,m,y,k)=>hx((1-c)*(1-k),(1-m)*(1-k),(1-y)*(1-k));
/* ---------- কনটেন্ট স্ট্রিম টোকেনাইজার ---------- */
function* tokens(s){
  let i=0;const n=s.length;
  while(i<n){
    const c=s.charCodeAt(i);
    if(WS(c)){i++;continue;}
    if(s[i]==='%'){while(i<n&&s[i]!=='\n'&&s[i]!=='\r')i++;continue;}
    if(s[i]==='/'||s[i]==='['||s[i]==='('||(s[i]==='<')){
      if(s[i]==='<'&&s[i+1]==='<'){const [v,j]=parseVal(s,i);yield {v};i=j;continue;}
      const [v,j]=parseVal(s,i);yield {v};i=j;continue;
    }
    let j=i;while(j<n&&!WS(s.charCodeAt(j))&&!DL(s.charCodeAt(j)))j++;
    if(j===i){i++;continue;}
    const tok=s.slice(i,j);i=j;
    if(/^[+-]?(\d+\.?\d*|\.\d+)$/.test(tok)||/^[+-]?\d*\.\d*$/.test(tok)&&tok!=='.'&&tok!=='-'&&tok!=='+')yield {v:parseFloat(tok)};
    else{
      if(tok==='BI'){ // ইনলাইন ছবি: EI পর্যন্ত বাদ
        const e=s.indexOf('EI',i);i=e<0?n:e+2;yield {op:'BI'};continue;}
      yield {op:tok};
    }
  }
}
/* ---------- ইম্পোর্টার ---------- */
async function importPDF(file){
  toast('PDF/AI পড়া হচ্ছে…',60000);
  const buf=await file.arrayBuffer();
  if(buf.byteLength>60e6)throw new Error('ফাইল খুব বড় (৬০MB এর বেশি)');
  const P=await load(buf),{objs,get,stream}=P;
  // পেজ খোঁজা
  let root=null;for(const [k,v] of objs){if(typeof k==='number'&&v&&v.Type instanceof Name&&v.Type.v==='Catalog'){root=v;break;}}
  let page=null,inh={};
  const walk=(node,inherit)=>{
    node=get(node);if(!node||page)return;
    const nh={...inherit};['Resources','MediaBox','CropBox'].forEach(k=>{if(node[k]!==undefined)nh[k]=node[k];});
    if(node.Kids){get(node.Kids).forEach(k=>walk(k,nh));}
    else if(node.Type instanceof Name&&node.Type.v==='Page'){page=node;inh=nh;}
  };
  if(root)walk(root.Pages,{});
  if(!page){for(const [k,v] of objs){if(typeof k==='number'&&v&&v.Type instanceof Name&&v.Type.v==='Page'){page=v;inh={Resources:v.Resources,MediaBox:v.MediaBox,CropBox:v.CropBox};break;}}}
  if(!page)throw new Error('পেজ পাওয়া যায়নি');
  const mb=(get(inh.CropBox)||get(inh.MediaBox)||[0,0,595,842]).map(x=>+get(x)),X0=Math.min(mb[0],mb[2]),Y1=Math.max(mb[1],mb[3]),W=Math.abs(mb[2]-mb[0])*PT,H=Math.abs(mb[3]-mb[1])*PT;
  if(W>16000||H>16000)throw new Error('পেজ খুব বড়');
  // কনটেন্ট
  let cont=get(page.Contents),cs='';
  const arr=Array.isArray(cont)?page.Contents.length!==undefined?(Array.isArray(page.Contents)?page.Contents:[page.Contents]):[]:[page.Contents];
  for(const c of arr){try{const r=await stream(c);if(r&&!r.jpeg)cs+=new TextDecoder('latin1').decode(r.data)+'\n';}catch(e){console.warn('content',e);}}
  if(!cs.trim())throw new Error('কনটেন্ট খালি বা সাপোর্ট করা যায়নি');
  // নতুন ডক
  try{if(doc.shapes.length&&window.__illustraStep2)await window.__illustraStep2.addVersion('অটো (PDF খোলার আগে)',true);}catch(e){}
  const oldF=(doc.fonts||[]).map(f=>({name:f.name,url:assets[f.aid]})).filter(f=>f.url);
  doc={w:Math.round(W),h:Math.round(H),ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:false,shapes:[],next:1,gnext:1,gnames:{},fonts:[],name:(file.name||'PDF').replace(/\.[^.]+$/,'').slice(0,30)};
  assets={};assetN=1;Object.keys(urlCache).forEach(k=>delete urlCache[k]);selIds=[];hist=[];hi=-1;
  oldF.forEach(f=>doc.fonts.push({name:f.name,aid:addAsset(f.url)}));
  const gid=doc.gnext++;doc.gnames[gid]=(file.name||'PDF').replace(/\.[^.]+$/,'').slice(0,24);
  const stats={paths:0,text:0,shade:0,clip:0,img:0,skipImg:0};
  const CAP=20000;
  // ইন্টারপ্রেটার
  const mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3],a[4]*b[0]+a[5]*b[2]+b[4],a[4]*b[1]+a[5]*b[3]+b[5]];
  const ap=(M,x,y)=>[(M[0]*x+M[2]*y+M[4]-X0)*PT,(Y1-(M[1]*x+M[3]*y+M[5]))*PT];
  async function run(content,res,ctm0,depth){
    let gs={ctm:ctm0,fill:'#000000',stroke:'#000000',w:1,ca:1,CA:1,dash:null,cap:1,join:1,fcs:3,scs:3};
    const stack=[];let subs=[],cur=null,pend=null,clipNext=false,opsN=0;
    const ops=[];let args=[];
    const flush=()=>{if(cur&&cur.nodes.length)subs.push(cur);cur=null;};
    const M=(x,y)=>ap(gs.ctm,x,y);
    const node=(x,y)=>({x,y,ix:x,iy:y,ox:x,oy:y});
    const closeSub=()=>{
      if(!cur||!cur.nodes.length)return;
      const a=cur.nodes[0],b=cur.nodes[cur.nodes.length-1];
      if(cur.nodes.length>1&&Math.abs(a.x-b.x)<.01&&Math.abs(a.y-b.y)<.01){a.ix=b.ix;a.iy=b.iy;cur.nodes.pop();}
      cur.closed=true;
    };
    const paint=(fill,stroke,eo,close)=>{
      if(close)closeSub();flush();
      const L=subs.filter(s=>s.nodes.length>=2||(s.nodes.length===1&&false));subs=[];
      if(!L.length||doc.shapes.length>=CAP)return;
      const sc=Math.sqrt(Math.abs(gs.ctm[0]*gs.ctm[3]-gs.ctm[1]*gs.ctm[2]))*PT;
      const s=base('path',{nodes:L[0].nodes,closed:!!L[0].closed,more:L.slice(1).map(q=>({nodes:q.nodes,closed:!!q.closed})),fill:gs.fill,fillOn:!!fill,grad:false,stroke:gs.stroke,sw:stroke?Math.max(.1,gs.w*sc):0,op:Math.max(0,Math.min(1,fill?gs.ca:gs.CA))});
      if(!s.more.length)delete s.more;
      s.join=['miter','round','bevel'][gs.join]||'round';s.cap=['butt','round','square'][gs.cap]||'round';
      if(stroke&&gs.dash&&gs.dash.length)s.dash='dash';
      s.gid=gid;s.name='Path '+s.id;doc.shapes.push(s);stats.paths++;
    };
    const col=(a,kind)=>{
      let c=null;
      if(a.length===1)c=hx(a[0],a[0],a[0]);else if(a.length===3)c=hx(a[0],a[1],a[2]);else if(a.length===4)c=cmyk(a[0],a[1],a[2],a[3]);
      if(c)gs[kind]=c;
    };
    for(const t of tokens(content)){
      if(t.v!==undefined){args.push(t.v);continue;}
      const op=t.op,a=args;args=[];
      if(++opsN>2000000)break;
      switch(op){
        case 'q':stack.push({...gs,ctm:gs.ctm.slice()});break;
        case 'Q':if(stack.length)gs=stack.pop();break;
        case 'cm':if(a.length>=6)gs.ctm=mul(a.slice(0,6),gs.ctm);break;
        case 'w':gs.w=a[0];break;case 'J':gs.cap=a[0];break;case 'j':gs.join=a[0];break;
        case 'd':gs.dash=Array.isArray(a[0])?a[0]:null;break;
        case 'gs':{try{const eg=get(get(res.ExtGState)[a[0].v]);if(eg){if(eg.ca!==undefined)gs.ca=+eg.ca;if(eg.CA!==undefined)gs.CA=+eg.CA;if(eg.LW!==undefined)gs.w=+get(eg.LW);if(eg.LC!==undefined)gs.cap=+get(eg.LC);if(eg.LJ!==undefined)gs.join=+get(eg.LJ);if(eg.D!==undefined){const dd=get(eg.D);if(Array.isArray(dd)){const da=get(dd[0]);gs.dash=Array.isArray(da)?da:null;}}}}catch(e){}break;}
        case 'g':col(a,'fill');break;case 'G':col(a,'stroke');break;
        case 'rg':col(a,'fill');break;case 'RG':col(a,'stroke');break;
        case 'k':col(a,'fill');break;case 'K':col(a,'stroke');break;
        case 'sc':case 'scn':{const nums=a.filter(x=>typeof x==='number');if(nums.length===1||nums.length===3||nums.length===4)col(nums,'fill');else if(a.length&&a[a.length-1] instanceof Name)stats.shade++;break;}
        case 'SC':case 'SCN':{const nums=a.filter(x=>typeof x==='number');if(nums.length===1||nums.length===3||nums.length===4)col(nums,'stroke');break;}
        case 'm':flush();{const p=M(a[0],a[1]);cur={nodes:[node(p[0],p[1])],closed:false};}break;
        case 'l':{if(!cur)break;const p=M(a[0],a[1]);cur.nodes.push(node(p[0],p[1]));}break;
        case 'c':case 'v':case 'y':{
          if(!cur)break;const last=cur.nodes[cur.nodes.length-1];let p1,p2,p3;
          if(op==='c'){p1=M(a[0],a[1]);p2=M(a[2],a[3]);p3=M(a[4],a[5]);}
          else if(op==='v'){p1=[last.x,last.y];p2=M(a[0],a[1]);p3=M(a[2],a[3]);}
          else{p1=M(a[0],a[1]);p3=M(a[2],a[3]);p2=p3;}
          last.ox=p1[0];last.oy=p1[1];
          const nn=node(p3[0],p3[1]);nn.ix=p2[0];nn.iy=p2[1];nn.smooth=false;cur.nodes.push(nn);
        }break;
        case 'h':closeSub();break;
        case 're':{flush();const [x,y,w,h]=a;const P=[M(x,y),M(x+w,y),M(x+w,y+h),M(x,y+h)];cur={nodes:P.map(p=>node(p[0],p[1])),closed:true};flush();}break;
        case 'W':case 'W*':clipNext=true;stats.clip++;break;
        case 'n':flush();subs=[];clipNext=false;break;
        case 'f':case 'F':paint(true,false,false,true);break;case 'f*':paint(true,false,true,true);break;
        case 'S':paint(false,true,false,false);break;case 's':paint(false,true,false,true);break;
        case 'B':case 'B*':paint(true,true,false,false);break;case 'b':case 'b*':paint(true,true,false,true);break;
        case 'sh':stats.shade++;break;
        case 'BT':case 'Tj':case 'TJ':case "'":case '"':stats.text++;break;
        case 'Do':{
          try{
            const xo=get(get(res.XObject)[a[0].v]),d=xo;const ref=get(res.XObject)[a[0].v];
            const sub=d.Subtype&&d.Subtype.v;
            if(sub==='Form'&&depth<8){
              const r=await stream(ref);if(!r)break;
              const fm=get(d.Matrix)?get(d.Matrix).map(x=>+get(x)):[1,0,0,1,0,0];
              await run(new TextDecoder('latin1').decode(r.data),get(d.Resources)||res,mul(fm,gs.ctm),depth+1);
            }else if(sub==='Image'){await addImage(ref,d,gs);}
          }catch(e){console.warn('Do',e);}
        }break;
      }
    }
  }
  async function addImage(ref,d,gs){
    const r=await stream(ref),w=get(d.Width),h=get(d.Height);let url=null;
    if(!r){stats.skipImg++;return;}
    if(r.jpeg){let s='';const u=r.data;for(let i=0;i<u.length;i+=8192)s+=String.fromCharCode.apply(null,u.subarray(i,i+8192));url='data:image/jpeg;base64,'+btoa(s);}
    else{
      const cs=get(d.ColorSpace),nm=cs instanceof Name?cs.v:(Array.isArray(cs)&&cs[0] instanceof Name?cs[0].v:''),bpc=get(d.BitsPerComponent)||8;
      const nch=/RGB/.test(nm)?3:/Gray/.test(nm)?1:0;
      if(!nch||bpc!==8||r.data.length<w*h*nch){stats.skipImg++;return;}
      const c=document.createElement('canvas');c.width=w;c.height=h;const x=c.getContext('2d'),im=x.createImageData(w,h);
      for(let i=0;i<w*h;i++){const o=i*4;if(nch===3){im.data[o]=r.data[i*3];im.data[o+1]=r.data[i*3+1];im.data[o+2]=r.data[i*3+2];}else{im.data[o]=im.data[o+1]=im.data[o+2]=r.data[i];}im.data[o+3]=255;}
      x.putImageData(im,0,0);url=c.toDataURL('image/png');
    }
    // একক বর্গের চার কোণা
    const P=[[0,0],[1,0],[1,1],[0,1]].map(([u,v])=>ap(gs.ctm,u,v)),xs=P.map(p=>p[0]),ys=P.map(p=>p[1]);
    const s=base('image',{x:Math.min(...xs),y:Math.min(...ys),w:Math.max(...xs)-Math.min(...xs),h:Math.max(...ys)-Math.min(...ys),aid:addAsset(url),op:gs.ca});
    s.fillOn=false;s.sw=0;s.gid=gid;s.name='Image '+s.id;doc.shapes.push(s);stats.img++;
  }
  const res=get(inh.Resources)||{};
  await run(cs,res,[1,0,0,1,0,0],0);
  if(!doc.shapes.length)throw new Error('কোনো ভেক্টর পাথ পাওয়া যায়নি'+(stats.text?' (শুধু টেক্সট আছে — Illustrator এ Create Outlines করে আবার সেভ করুন)':''));
  commit();try{closeModal();}catch(e){}fitView();fullRender();
  const hm=document.getElementById('home');if(hm)hm.remove();
  const warn=[stats.text?stats.text+'টি টেক্সট অংশ':'',stats.shade?stats.shade+'টি গ্র্যাডিয়েন্ট/প্যাটার্ন':'',stats.clip?'ক্লিপিং':'',stats.skipImg?stats.skipImg+'টি ছবি':''].filter(Boolean);
  toast('খোলা হয়েছে — '+stats.paths+'টি পাথ'+(stats.img?', '+stats.img+'টি ছবি':'')+(warn.length?' • বাদ গেছে: '+warn.join(', '):''),warn.length?9000:3500);
  return stats;
}
window.openPDF=async function(file){try{return await importPDF(file);}catch(e){console.warn(e);toast('PDF/AI খোলা গেল না: '+(e.message||e),7000);}};
window.__pdfImport={load,importPDF};
/* হোম স্ক্রিনে বাটন */
function addBtn(){
  const home=document.getElementById('home');if(!home||home.querySelector('#hm-pdf'))return;
  const anchor=home.querySelector('#hm-psd')||home.querySelector('#hm-open');if(!anchor)return;
  const lab=anchor.closest('label');if(!lab||!lab.parentNode)return;
  const l=document.createElement('label');l.className='btn filebtn';l.style.cssText='display:inline-block;margin-left:8px';
  l.innerHTML='📄 PDF / AI খুলুন<input type="file" id="hm-pdf" accept=".pdf,.ai,application/pdf,application/illustrator,application/postscript">';
  lab.parentNode.insertBefore(l,lab.nextSibling);
  l.querySelector('input').addEventListener('change',e=>{const f=e.target.files[0];e.target.value='';if(f)window.openPDF(f);});
}
new MutationObserver(addBtn).observe(document.body,{childList:true,subtree:true});addBtn();

const oi=window.importFile;
window.importFile=function(f,k){if(/\.(pdf|ai)$/i.test(f.name||'')||f.type==='application/pdf')return window.openPDF(f);return oi.apply(this,arguments);};
const oc=window.openProject;
window.openProject=function(f){const n=(f&&f.name)||'';if(/\.(pdf|ai)$/i.test(n)||(f&&f.type==='application/pdf'))return window.openPDF(f);return oc.apply(this,arguments);};
})();

;
/* ==== pro51.js ==== */
/* pro51 (ধাপ ৭ক): আরও টেমপ্লেট, লেয়ার সার্চ, কীবোর্ড শর্টকাট + চিটশিট, প্রথমবারের গাইড */
(function(){
const $=id=>document.getElementById(id);
const st=document.createElement('style');
st.textContent=`.hm-card2{background:#1d1d2c;border:1px solid #2e2e44;border-radius:14px;padding:6px;cursor:pointer;text-align:center;font-size:11px;color:#c9c9de}
.hm-card2 img{width:100%;aspect-ratio:1;object-fit:contain;border-radius:9px;background:#0d0d13;display:block;margin-bottom:5px}
#lsrch{width:100%;box-sizing:border-box;height:44px;margin:6px 0;background:#12121f;color:#fff;border:1px solid #555;border-radius:10px;padding:0 12px;font-size:15px}
#tour{position:fixed;inset:0;z-index:95;background:#000c;display:flex;align-items:center;justify-content:center;padding:18px}
#tour .tc{background:#1b1b2f;border:1px solid #fff3;border-radius:18px;max-width:420px;width:100%;padding:18px;color:#fff;box-shadow:0 10px 40px #000a}
#tour .em{font-size:44px;text-align:center}#tour h3{margin:8px 0;font-size:19px;text-align:center}#tour p{font-size:15px;line-height:1.5;color:#d6d6ea;margin:8px 0;white-space:pre-line}
#tour .dots{display:flex;gap:6px;justify-content:center;margin:10px 0}#tour .dots i{width:8px;height:8px;border-radius:50%;background:#fff3}#tour .dots i.on{background:#6c5ce7}
#tour .bt{display:flex;gap:8px}#tour button{flex:1;min-height:48px;border-radius:12px;border:1px solid #fff3;background:#2a2a40;color:#fff;font-size:15px}#tour button.pri{background:#6c5ce7}
.p51 h3{display:flex;justify-content:space-between;align-items:center;margin:0 0 8px;font-size:16px}.p51 table{width:100%;border-collapse:collapse;font-size:14px}.p51 td{padding:6px 4px;border-bottom:1px solid #fff1}.p51 td:first-child{white-space:nowrap;color:#ffd666;font-family:monospace;width:44%}`;
document.head.appendChild(st);
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p51">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};

/* =============== আরও টেমপ্লেট =============== */
const DEFD={ax:0,ay:0,bg:'#ffffff',bgOn:true,abLock:true,next:1,gnext:1,fonts:[]};
function make(w,h,fn,bg){const keep=doc;try{doc=Object.assign({},DEFD,{w,h,bg:bg||'#ffffff',shapes:[]});if(fn)fn(w,h);return doc;}finally{doc=keep;}}
const R=(x,y,w,h,o={})=>{const s=base('rect',{x,y,w,h,r:o.r||0});Object.assign(s,{fillOn:!o.ring,sw:o.sw||0,stroke:o.stroke||'#ffffff',grad:!!o.g,fill:o.c,fill2:o.g||o.c,op:o.op==null?1:o.op});doc.shapes.push(s);return s;};
const E=(cx,cy,rx,ry,o={})=>{const s=base('ellipse',{cx,cy,rx,ry});Object.assign(s,{fillOn:!o.ring,sw:o.sw||0,stroke:o.stroke||'#ffffff',grad:!!o.g,fill:o.c,fill2:o.g||o.c,op:o.op==null?1:o.op});doc.shapes.push(s);return s;};
const T=(x,y,text,size,col,o)=>{const s=base('text',Object.assign({x,y,text,size,font:'sans-serif'},o||{}));Object.assign(s,{fill:col,fillOn:true,grad:false,sw:0});doc.shapes.push(s);return s;};
const TC=(cx,y,text,size,col,o)=>{const s=T(0,y,text,size,col,o);try{s.x=cx-textW(s)/2;}catch(e){s.x=cx-text.length*size*.3;}return s;};
const LN=(x1,y1,x2,y2,c,w)=>{const s=base('line',{x1,y1,x2,y2});Object.assign(s,{stroke:c,sw:w,fillOn:false});doc.shapes.push(s);return s;};
const TPL=[
 {n:'ইউটিউব থাম্বনেইল',w:1280,h:720,f:(w,h)=>{R(0,0,w,h,{c:'#ff3b30',g:'#ff9500'});E(1000,360,420,420,{c:'#000000',op:.18});T(70,300,'বড় শিরোনাম',170,'#ffffff',{fw:'bold'});T(76,460,'এখানে সাবটাইটেল',72,'#fff3b0');R(70,520,300,18,{c:'#ffffff'});}},
 {n:'ফেসবুক কভার',w:1640,h:924,f:(w,h)=>{R(0,0,w,h,{c:'#1e3c72',g:'#2a5298'});E(1400,200,360,360,{c:'#ffffff',op:.1});E(300,820,300,300,{c:'#ffffff',op:.08});T(120,430,'আপনার ব্যবসার নাম',130,'#ffffff',{fw:'bold'});T(124,560,'ট্যাগলাইন এখানে লিখুন',64,'#cfe0ff');}},
 {n:'ঈদ মোবারক',w:1080,h:1350,bg:'#0f5240',f:(w,h)=>{R(0,0,w,h,{c:'#0f5240'});E(540,470,200,200,{c:'#d4af37'});E(610,440,185,185,{c:'#0f5240'});for(let i=0;i<9;i++)E(120+i*105,180+(i%3)*70,6+(i%2)*4,6+(i%2)*4,{c:'#f5e6a8'});TC(540,880,'ঈদ মোবারক',190,'#f5e6a8',{fw:'bold'});TC(540,990,'আপনাকে ও পরিবারকে',64,'#ffffff');TC(540,1070,'ঈদের শুভেচ্ছা',64,'#ffffff');R(300,1130,480,6,{c:'#d4af37'});}},
 {n:'বিবাহের দাওয়াত',w:1080,h:1500,bg:'#fff8ee',f:(w,h)=>{R(0,0,w,h,{c:'#fff8ee'});R(40,40,w-80,h-80,{ring:1,sw:6,stroke:'#c9a24b',c:'#fff8ee'});R(70,70,w-140,h-140,{ring:1,sw:2,stroke:'#c9a24b',c:'#fff8ee'});TC(540,260,'শুভ বিবাহ',160,'#8a5a00',{fw:'bold'});E(540,370,60,3,{c:'#c9a24b'});TC(540,520,'নাম ও নাম',100,'#3d2b1f');TC(540,680,'আপনাকে সাদর আমন্ত্রণ',60,'#6b4f3a');TC(540,860,'তারিখ: ০০ জানুয়ারি ২০২৬',58,'#3d2b1f');TC(540,950,'সময়: বিকাল ৪টা',58,'#3d2b1f');TC(540,1040,'স্থান: এখানে লিখুন',58,'#3d2b1f');}},
 {n:'সেল ব্যানার',w:1080,h:1080,f:(w,h)=>{R(0,0,w,h,{c:'#e63946'});E(540,540,430,430,{c:'#ffd60a'});TC(540,470,'মেগা সেল',170,'#e63946',{fw:'bold'});TC(540,650,'৫০% পর্যন্ত ছাড়',100,'#1d1d1d',{fw:'bold'});R(340,760,400,100,{c:'#1d1d1d',r:50});TC(540,830,'এখনই কিনুন',60,'#ffffff');}},
 {n:'ইভেন্ট পোস্টার',w:1240,h:1754,bg:'#101820',f:(w,h)=>{R(0,0,w,h,{c:'#101820'});E(900,500,520,520,{c:'#6c5ce7',g:'#00cec9',op:.9});E(900,500,380,380,{c:'#101820',op:.25});T(90,1180,'ইভেন্টের নাম',170,'#ffffff',{fw:'bold'});T(94,1300,'এখানে সংক্ষিপ্ত বিবরণ লিখুন',62,'#b8c4d6');R(90,1380,200,8,{c:'#00cec9'});T(90,1480,'তারিখ • সময় • স্থান',66,'#ffffff');}},
 {n:'সার্টিফিকেট',w:1754,h:1240,bg:'#fffdf7',f:(w,h)=>{R(0,0,w,h,{c:'#fffdf7'});R(50,50,w-100,h-100,{ring:1,sw:10,stroke:'#b8860b',c:'#fffdf7'});R(80,80,w-160,h-160,{ring:1,sw:3,stroke:'#b8860b',c:'#fffdf7'});TC(877,300,'সনদপত্র',150,'#8a5a00',{fw:'bold'});TC(877,420,'এই মর্মে প্রত্যয়ন করা যাচ্ছে যে',58,'#444444');TC(877,600,'প্রাপকের নাম',120,'#1b1b27',{fw:'bold'});R(477,640,800,4,{c:'#b8860b'});TC(877,760,'অমুক কাজে অসামান্য অবদানের জন্য',56,'#444444');LN(260,1020,640,1020,'#555555',3);LN(1114,1020,1494,1020,'#555555',3);TC(450,1070,'স্বাক্ষর',44,'#666666');TC(1304,1070,'তারিখ',44,'#666666');}},
 {n:'মেনু কার্ড',w:1080,h:1350,bg:'#1b1209',f:(w,h)=>{R(0,0,w,h,{c:'#1b1209'});E(900,200,300,300,{c:'#e67e22',op:.15});TC(540,170,'মেনু',150,'#f5c16c',{fw:'bold'});R(340,210,400,5,{c:'#e67e22'});[['বিরিয়ানি','২৫০'],['কাবাব','১৮০'],['ভুনা খিচুড়ি','২২০'],['ফিরনি','৮০'],['লাচ্ছি','৭০']].forEach((r,i)=>{const y=380+i*160;T(120,y,r[0],72,'#ffffff');T(820,y,r[1]+' ৳',72,'#f5c16c');LN(120,y+34,960,y+34,'#ffffff44',2);});}},
 {n:'পিন্টারেস্ট পিন',w:1000,h:1500,f:(w,h)=>{R(0,0,w,h,{c:'#ffecd2',g:'#fcb69f'});E(500,420,300,300,{c:'#ffffff',op:.55});TC(500,430,'ছবি',90,'#c0623c');T(80,900,'আকর্ষণীয় শিরোনাম',110,'#3b2418',{fw:'bold'});T(84,1010,'এখানে বিবরণ',60,'#6b4535');R(80,1090,260,70,{c:'#c0623c',r:35});T(120,1140,'আরও পড়ুন',44,'#ffffff');}},
 {n:'মোবাইল ওয়ালপেপার',w:1080,h:2340,f:(w,h)=>{R(0,0,w,h,{c:'#0f0c29',g:'#302b63'});E(300,500,420,420,{c:'#ff6b9d',op:.5});E(820,1400,520,520,{c:'#38e1d3',op:.35});E(500,1900,300,300,{c:'#ffb86b',op:.4});}},
 {n:'বইয়ের কভার',w:1200,h:1800,bg:'#14213d',f:(w,h)=>{R(0,0,w,h,{c:'#14213d'});R(0,1250,w,550,{c:'#fca311'});E(600,560,300,300,{c:'#fca311',ring:1,sw:14});E(600,560,200,200,{c:'#e5e5e5',op:.9});TC(600,1000,'বইয়ের নাম',140,'#ffffff',{fw:'bold'});TC(600,1450,'লেখকের নাম',90,'#14213d',{fw:'bold'});}},
 {n:'ইনস্টা টিপস স্লাইড',w:1080,h:1350,f:(w,h)=>{R(0,0,w,h,{c:'#f7f7fb'});R(0,0,w,200,{c:'#6c5ce7',g:'#a29bfe'});T(70,130,'টিপ ১',90,'#ffffff',{fw:'bold'});T(70,420,'মূল কথা এক লাইনে',100,'#1b1b27',{fw:'bold'});T(70,580,'এখানে ২–৩ লাইনের\nব্যাখ্যা লিখুন।',64,'#555566');E(900,1100,130,130,{c:'#6c5ce7',op:.2});R(70,1180,220,16,{c:'#6c5ce7'});}},
 {n:'ইসলামিক কোট (স্টোরি)',w:1080,h:1920,bg:'#0b3d2e',f:(w,h)=>{R(0,0,w,h,{c:'#0b3d2e',g:'#1e7a4f'});E(540,420,230,230,{c:'#f5e6a8',ring:1,sw:6});E(540,420,170,170,{c:'#f5e6a8',op:.12});TC(540,980,'এখানে আয়াত বা হাদিস',92,'#ffffff',{fw:'bold'});TC(540,1100,'লিখুন',92,'#ffffff',{fw:'bold'});R(440,1180,200,5,{c:'#d4af37'});TC(540,1290,'— সূত্র',54,'#f5e6a8');}},
 {n:'ইভেন্ট টিকিট',w:1500,h:600,bg:'#101820',f:(w,h)=>{R(0,0,w,h,{c:'#101820'});R(1100,0,400,h,{c:'#6c5ce7',g:'#00cec9'});for(let i=0;i<9;i++)E(1100,40+i*65,10,10,{c:'#101820'});T(80,230,'ইভেন্টের নাম',120,'#ffffff',{fw:'bold'});T(84,340,'তারিখ • সময় • স্থান',58,'#b8c4d6');T(84,470,'আসন: A১২',58,'#00cec9');TC(1300,330,'ENTRY',90,'#ffffff',{fw:'bold'});}}
];
async function startDoc(d){
  try{if(doc.shapes.length&&window.__illustraStep2)await window.__illustraStep2.addVersion('অটো (নতুন কাজের আগে)',true);}catch(e){}
  doc=d;doc.ax=0;doc.ay=0;assets={};assetN=1;Object.keys(urlCache).forEach(k=>delete urlCache[k]);selIds=[];hist=[];hi=-1;
  commit();try{closeModal();}catch(e){}fitView();fullRender();const h=$('home');if(h)h.remove();toast('নতুন কাজ তৈরি। আগের কাজ History › সংস্করণে সেভ আছে',2800);
}
const svgUrl=d=>{const keep=doc;try{doc=d;return 'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(buildSVG());}catch(e){return '';}finally{doc=keep;}};
function addTpl(){
  const g=$('hm-tpl');if(!g||g.querySelector('.hm-card2'))return;
  TPL.forEach((t,i)=>{
    const c=document.createElement('div');c.className='hm-card2';c.dataset.t2=i;
    let u='';try{u=svgUrl(make(t.w,t.h,t.f,t.bg));}catch(e){}
    c.innerHTML=`<img src="${u}" alt=""><div>${t.n}</div>`;g.appendChild(c);
  });
}
document.addEventListener('click',e=>{
  const c=e.target.closest&&e.target.closest('.hm-card2');if(!c)return;
  e.stopPropagation();const x=TPL[+c.dataset.t2];startDoc(make(x.w,x.h,x.f,x.bg));
},true);

/* =============== লেয়ার সার্চ =============== */
function addSearch(){
  const sh=$('sheet');if(!sh||!sh.querySelector('.layer')||sh.querySelector('#lsrch'))return;
  const first=sh.querySelector('.layer');
  const inp=document.createElement('input');inp.id='lsrch';inp.type='search';inp.placeholder='🔍 লেয়ার খুঁজুন (নাম বা ধরন)…';
  first.parentNode.insertBefore(inp,first);
  if(window.__lsq){inp.value=window.__lsq;filter(window.__lsq);}
}
function filter(q){
  q=(q||'').trim().toLowerCase();window.__lsq=q;
  const sh=$('sheet');let n=0;
  sh.querySelectorAll('.layer').forEach(r=>{
    const t=(r.textContent||'').toLowerCase(),id=r.dataset.id,s=id?byId(+id):null,ty=s?s.type:'';
    const ok=!q||t.includes(q)||ty.includes(q)||(s&&(s.name||'').toLowerCase().includes(q));
    r.style.display=ok?'':'none';if(ok)n++;
  });
  let m=sh.querySelector('#lsmsg');if(!m){m=document.createElement('div');m.id='lsmsg';m.className='muted';const i=sh.querySelector('#lsrch');if(i)i.after(m);}
  if(m)m.textContent=q?(n+'টি পাওয়া গেছে'):'';
}
document.addEventListener('input',e=>{if(e.target.id==='lsrch')filter(e.target.value);});
document.addEventListener('keydown',e=>{if(e.target.id==='lsrch'&&e.key==='Enter'){
  const ids=[...$('sheet').querySelectorAll('.layer')].filter(r=>r.style.display!=='none'&&r.dataset.id).map(r=>+r.dataset.id);
  if(ids.length){setSel(ids);renderProps();updateBars();toast(ids.length+'টি সিলেক্ট হয়েছে',1500);}
}});

/* =============== কীবোর্ড শর্টকাট =============== */
let clip=null;
const nudge=(dx,dy)=>{const S=getSels().filter(s=>!s.lock);if(!S.length)return;S.forEach(s=>moveS(s,dx,dy));commit();render();};
const z=(f)=>{const r=$('cv').getBoundingClientRect(),cx=r.width/2,cy=r.height/2,nz=Math.max(.02,Math.min(64,view.z*f));view.x=cx-(cx-view.x)*(nz/view.z);view.y=cy-(cy-view.y)*(nz/view.z);view.z=nz;applyView();};
const TOOLK={v:'select',a:'node',p:'pen',r:'rect',e:'ellipse',l:'line',t:'text',b:'brush',n:'pencil',m:'marquee',o:'rotate'};
const SH=[
 ['V / A / M','Select / Node / Marquee'],['P','Pen'],['R / E / L','Rect / Ellipse / Line'],['T','Text'],['B / N','Brush / Pencil'],
 ['Ctrl+Z / Ctrl+Y','Undo / Redo'],['Ctrl+C / Ctrl+V','কপি / পেস্ট'],['Ctrl+X','কাট'],['Ctrl+D','Duplicate'],['Ctrl+A','সব সিলেক্ট'],
 ['Ctrl+G / +Shift','Group / Ungroup'],['Delete','মুছুন'],['তীর','১px সরান (Shift = ১০px)'],['Ctrl+] / [','এক ধাপ উপরে / নিচে'],['Ctrl+Shift+] / [','সবার উপরে / নিচে'],
 ['+ / −','জুম ইন / আউট'],['0','আর্টবোর্ড ফিট'],['1','১০০% জুম'],['Ctrl+E','Export'],['Ctrl+S','সেভ'],['Esc','সিলেকশন বাতিল'],['?','এই তালিকা']
];
function cheat(){open(`<h3>⌨ কীবোর্ড শর্টকাট <button class="mini" id="m-close">✕</button></h3><table>${SH.map(r=>`<tr><td>${r[0]}</td><td>${r[1]}</td></tr>`).join('')}</table><p class="muted" style="margin-top:8px">হার্ডওয়্যার কীবোর্ড (ট্যাবলেট/ক্রোমবুক/ব্লুটুথ) থাকলে কাজ করবে।</p>`);$('modal').classList.add('show');}
document.addEventListener('keydown',e=>{
  const tg=e.target;if(tg&&(tg.tagName==='INPUT'||tg.tagName==='TEXTAREA'||tg.tagName==='SELECT'||tg.isContentEditable))return;
  if($('home')||$('tour'))return;
  const mod=e.ctrlKey||e.metaKey,k=e.key,kl=k.toLowerCase();
  const done=()=>{e.preventDefault();e.stopImmediatePropagation();};
  if(mod){
    if(kl==='a'){done();$('sb-all').click();return;}
    if(kl==='c'||kl==='x'){const S=getSels();if(!S.length)return;done();clip=S.map(s=>clone(s));if(kl==='x')delSel();else toast(S.length+'টি কপি হয়েছে',1200);return;}
    if(kl==='v'){if(!clip||!clip.length)return;done();const news=clip.map(s=>{const c=clone(s);c.id=doc.next++;moveS(c,20,20);return c;});clip=news.map(s=>clone(s));doc.shapes.push(...news);selIds=news.map(s=>s.id);commit();fullRender();return;}
    if(kl==='s'){done();const b=$('b-file');if(b)b.click();return;}
    if(kl==='e'){done();const b=$('b-export');if(b)b.click();return;}
    if(k===']'||k==='['){
      const S=getSels();if(!S.length)return;done();
      const set=new Set(S),a=doc.shapes;
      if(e.shiftKey){const sel=a.filter(s=>set.has(s)),rest=a.filter(s=>!set.has(s));doc.shapes=k===']'?rest.concat(sel):sel.concat(rest);}
      else{
        if(k===']'){for(let i=a.length-2;i>=0;i--)if(set.has(a[i])&&!set.has(a[i+1]))[a[i],a[i+1]]=[a[i+1],a[i]];}
        else{for(let i=1;i<a.length;i++)if(set.has(a[i])&&!set.has(a[i-1]))[a[i],a[i-1]]=[a[i-1],a[i]];}
      }
      commit();fullRender();return;
    }
    return;
  }
  if(k.startsWith('Arrow')&&selIds.length){const d=e.shiftKey?10:1;done();nudge(k==='ArrowLeft'?-d:k==='ArrowRight'?d:0,k==='ArrowUp'?-d:k==='ArrowDown'?d:0);return;}
  if(k==='?'){done();cheat();return;}
  if(k==='+'||k==='='){done();z(1.25);return;}
  if(k==='-'||k==='_'){done();z(.8);return;}
  if(k==='0'){done();fitView();render();return;}
  if(k==='1'){done();view.z=1;applyView();return;}
  if(TOOLK[kl]&&!e.altKey&&!pen&&!sb){done();setTool(TOOLK[kl]);return;}
},true);

/* =============== প্রথমবারের গাইড =============== */
const STEPS_EN=[
 ['🎨','Welcome to Illustra','A mobile vector studio. Draw logos, posters, cards and icons.\n\nThis guide shows the basics in 6 short steps.'],
 ['🛠','Bottom toolbar','Select, Pen, Rect, Text, Brush… are at the bottom. A small ◢ on a tool means more tools (Ellipse, Star…) are hidden inside it.'],
 ['✋','Zoom & pan','Pinch with two fingers to zoom, drag with two fingers to pan. Double-tap empty canvas to fit the artboard.'],
 ['⋯','The "More" menu','Select something and tap "⋯ More" in the middle bar. It holds Recolor, Width/Brush, Image Adjust, Gradient Mesh, Export Pro, Pixel Preview and more.'],
 ['T','Text','Pick the Text tool and tap to place text, or drag to make a text box. Double-tap text to open the editor. Font, size and colour are in the bottom panel.'],
 ['⬇','Save & export','Your work saves automatically. Use 🕘 to go back to older versions. Export PNG/JPG/PDF/SVG from the top bar.\n\nYou can see this guide again in Settings (⚙).']
];
const STEPS_BN=[
 ['🎨','Illustra-তে স্বাগতম','এটা মোবাইলের ভেক্টর স্টুডিও। এখানে লোগো, পোস্টার, কার্ড, আইকন সবই আঁকা যায়।\n\nএই গাইড ৬টা ধাপে মূল জিনিসগুলো দেখাবে।'],
 ['🛠','নিচের টুলবার','নিচে Select, Pen, Rect, Text, Brush… টুল আছে। টুলের কোণায় ছোট ◢ থাকলে চেপে ধরে/ট্যাপ করে আরও টুল (যেমন Ellipse, Star) পাওয়া যায়।'],
 ['✋','জুম ও সরানো','দুই আঙুলে চিমটি দিয়ে জুম, দুই আঙুলে টেনে প্যান করুন। ফাঁকা জায়গায় দুইবার ট্যাপ করলে আর্টবোর্ড পুরো পর্দায় ফিট হয়।'],
 ['⋯','"আরও" মেনু','কিছু সিলেক্ট করলে মাঝের বারে "⋯ আরও" দেখা যায়। এর ভেতরে Recolor, Width/Brush, Image Adjust, Gradient Mesh, Export Pro, Pixel Preview সহ অনেক টুল আছে।'],
 ['T','টেক্সট','Text টুল বেছে ট্যাপ করলে লেখা বসে, আঙুল টেনে ছাড়লে বক্স হয়। লেখায় আবার দুইবার ট্যাপ করলে এডিটর খোলে। ফন্ট, সাইজ, রং নিচের প্যানেলে।'],
 ['⬇','সেভ ও এক্সপোর্ট','কাজ নিজে থেকেই সেভ হয়। 🕘 দিয়ে পুরনো ধাপে ফেরা যায়। ওপরের Export দিয়ে PNG/JPG/PDF/SVG নামান।\n\nসেটিংস (⚙) থেকে এই গাইড আবার দেখতে পারবেন।']
];
const SS=()=>window.__lang==='en'?STEPS_EN:STEPS_BN;
let ti=0;
function tour(i){
  ti=i==null?0:i;let el=$('tour');if(!el){el=document.createElement('div');el.id='tour';document.body.appendChild(el);}
  const S_=SS(),s=S_[ti],last=ti===S_.length-1;
  el.innerHTML=`<div class="tc"><div class="em">${s[0]}</div><h3>${s[1]}</h3><p>${s[2]}</p><div class="dots">${S_.map((_,k)=>`<i class="${k===ti?'on':''}"></i>`).join('')}</div>
  <div class="bt"><button data-tr="skip">${last?'':'বাদ দিন'}</button><button class="pri" data-tr="next">${last?'✓ শুরু করি':'পরের ›'}</button></div></div>`;
  if(last)el.querySelector('[data-tr="skip"]').style.visibility='hidden';
}
function endTour(){const el=$('tour');if(el)el.remove();try{localStorage.setItem('illustra-tour','1');}catch(e){}}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-tr]');if(!t)return;e.stopPropagation();
  if(t.dataset.tr==='skip')endTour();else if(ti>=SS().length-1)endTour();else tour(ti+1);
},true);
window.__tour=()=>tour(0);
let seen=false;try{seen=localStorage.getItem('illustra-tour')==='1';}catch(e){}
if(!seen)setTimeout(()=>{if(!$('tour'))tour(0);},900);

/* =============== সেটিংসে বাটন যোগ + অবজার্ভার =============== */
function settingsExtra(){
  const sh=$('sheet');if(!sh||sh.querySelector('#st-tour'))return;
  const h=sh.querySelector('h3');if(!h||!/সেটিংস|Settings/.test(h.textContent))return;
  const d=document.createElement('div');d.className='row';d.style.cssText='gap:8px;margin:10px 0;flex-wrap:wrap';
  d.innerHTML='<button class="btn" id="st-tour">📖 গাইড আবার দেখুন</button><button class="btn" id="st-keys">⌨ শর্টকাট তালিকা</button>';
  sh.appendChild(d);
}
document.addEventListener('click',e=>{
  if(e.target.id==='st-tour'){e.stopPropagation();try{closeModal();}catch(x){}tour(0);}
  else if(e.target.id==='st-keys'){e.stopPropagation();cheat();}
},true);
new MutationObserver(()=>{addTpl();addSearch();settingsExtra();}).observe(document.body,{childList:true,subtree:true});
addTpl();
window.__p51={cheat,tour,TPL};
})();

;
/* ==== pro52.js ==== */
/* pro52 (ধাপ ৭খ): Perspective Grid — ১/২/৩-পয়েন্ট পারস্পেক্টিভ গাইড (টেনে VP সরানো যায়)। শুধু গাইড; এক্সপোর্টে আসে না */
(function(){
const $=id=>document.getElementById(id);
const NS='http://www.w3.org/2000/svg';
const st=document.createElement('style');
st.textContent=`.p52 h3{display:flex;justify-content:space-between;align-items:center;margin:0 0 8px;font-size:16px}
.p52 .rw{display:flex;gap:6px;flex-wrap:wrap;align-items:center;margin:8px 0}.p52 button.b{min-height:44px;padding:0 12px;border-radius:10px;border:1px solid #fff3;background:#2a2a40;color:#fff;font-size:14px}
.p52 button.on{background:#6c5ce7}.p52 label{display:flex;align-items:center;gap:8px;font-size:13px;margin:8px 0}.p52 label span{width:90px;flex:none;color:#b8b8d0}.p52 input[type=range]{flex:1}.p52 .lb{font-size:12px;color:#8a8aa8}`;
document.head.appendChild(st);

const P=()=>{
  if(!doc.persp)doc.persp={on:false,mode:2,n:14,hz:doc.ay+doc.h*.42,vps:null,op:.6};
  const p=doc.persp;
  if(!p.vps||p.vps.length<3){const cx=doc.ax+doc.w/2;p.vps=[{x:cx,y:p.hz},{x:doc.ax-doc.w*.25,y:p.hz},{x:doc.ax+doc.w*1.25,y:p.hz},{x:cx,y:doc.ay+doc.h*1.6}];}
  return p;
};
const active=p=>p.mode===1?[0]:p.mode===2?[1,2]:[1,2,3];
function rays(vp,p){
  // আর্টবোর্ডের চার কোণা যে কোণ-পরিসরে পড়ে, তার মধ্যে N রশ্মি
  const A=[[doc.ax,doc.ay],[doc.ax+doc.w,doc.ay],[doc.ax+doc.w,doc.ay+doc.h],[doc.ax,doc.ay+doc.h]];
  const inside=vp.x>doc.ax&&vp.x<doc.ax+doc.w&&vp.y>doc.ay&&vp.y<doc.ay+doc.h;
  let a0=0,a1=Math.PI*2;
  if(!inside){
    const ang=A.map(c=>Math.atan2(c[1]-vp.y,c[0]-vp.x)),ref=ang[0];
    const rel=ang.map(a=>{let d=a-ref;while(d>Math.PI)d-=2*Math.PI;while(d<-Math.PI)d+=2*Math.PI;return d;});
    a0=ref+Math.min(...rel);a1=ref+Math.max(...rel);
  }
  const n=Math.max(3,p.n),out=[];
  for(let i=0;i<=n;i++){if(inside&&i===n)break;const a=a0+(a1-a0)*i/n;out.push(a);}
  return out;
}
const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  try{
    const p=doc.persp;if(!p||!p.on)return;P();
    const z=view.z,g=document.createElementNS(NS,'g');
    const L=1e5;let h=`<clipPath id="pvc"><rect x="${doc.ax}" y="${doc.ay}" width="${doc.w}" height="${doc.h}"/></clipPath><g clip-path="url(#pvc)" pointer-events="none" opacity="${p.op}">`;
    const cols=['#ff5252','#4cd964','#4aa3ff','#ffd400'];
    if(p.mode!==1)h+=`<line x1="${doc.ax-L}" y1="${p.hz}" x2="${doc.ax+L}" y2="${p.hz}" stroke="#ffffff" stroke-width="${1.5/z}"/>`;
    else h+=`<line x1="${doc.ax-L}" y1="${p.vps[0].y}" x2="${doc.ax+L}" y2="${p.vps[0].y}" stroke="#ffffff" stroke-width="${1.5/z}"/>`;
    active(p).forEach(i=>{
      const vp=p.vps[i];
      rays(vp,p).forEach(a=>{h+=`<line x1="${vp.x}" y1="${vp.y}" x2="${vp.x+Math.cos(a)*L}" y2="${vp.y+Math.sin(a)*L}" stroke="${cols[i]}" stroke-width="${1/z}"/>`;});
    });
    h+='</g>';
    active(p).forEach(i=>{const vp=p.vps[i];h+=`<circle data-pv="${i}" cx="${vp.x}" cy="${vp.y}" r="${20/z}" fill="transparent" pointer-events="all"/><circle cx="${vp.x}" cy="${vp.y}" r="${9/z}" fill="${cols[i]}" stroke="#fff" stroke-width="${2/z}" pointer-events="none"/>`;});
    g.innerHTML=h;over.appendChild(g);
  }catch(e){console.warn('p52',e);}
};
/* VP টানা */
let drag=null;
const ptOf=e=>{const r=$('cv').getBoundingClientRect();return {x:(e.clientX-r.left-view.x)/view.z,y:(e.clientY-r.top-view.y)/view.z};};
document.addEventListener('pointerdown',e=>{
  const t=e.target;if(!(t&&t.dataset&&t.dataset.pv!==undefined))return;
  e.stopImmediatePropagation();e.preventDefault();drag={i:+t.dataset.pv};
},true);
window.addEventListener('pointermove',e=>{
  if(!drag)return;e.stopImmediatePropagation();e.preventDefault();
  const p=P(),q=ptOf(e),vp=p.vps[drag.i];
  if(drag.i===3){vp.x=q.x;vp.y=q.y;}
  else if(p.mode===1){vp.x=q.x;vp.y=q.y;p.hz=q.y;}
  else{vp.x=q.x;p.hz=q.y;p.vps[1].y=q.y;p.vps[2].y=q.y;p.vps[0].y=q.y;}
  renderOverlay();
},true);
const end=()=>{if(drag){drag=null;commit();}};
window.addEventListener('pointerup',end,true);window.addEventListener('pointercancel',end,true);

/* ডায়ালগ */
const open=html=>{const sh=$('sheet'),md=$('modal');sh.innerHTML='<div class="p52">'+html+'</div>';try{layersOpen=false;}catch(e){}md.classList.add('show');};
function dlg(){
  const p=P();
  open(`<h3>🔲 Perspective Grid <button class="mini" data-p52="x">✕</button></h3>
  <div class="rw"><button class="b${p.on?' on':''}" data-p52="tg">${p.on?'✓ চালু':'বন্ধ'}</button>${[1,2,3].map(m=>`<button class="b${p.mode===m?' on':''}" data-p52="m" data-v="${m}">${m}-Point</button>`).join('')}</div>
  <label><span>রেখা সংখ্যা</span><input type="range" data-p52r="n" min="4" max="40" value="${p.n}"><b id="p52v-n">${p.n}</b></label>
  <label><span>স্বচ্ছতা</span><input type="range" data-p52r="op" min="10" max="100" value="${Math.round(p.op*100)}"><b id="p52v-op">${Math.round(p.op*100)}</b></label>
  <div class="rw"><button class="b" data-p52="reset">↺ জায়গা রিসেট</button></div>
  <div class="lb">রঙিন বিন্দু (VP) আঙুলে টেনে সরান। এটা শুধু আঁকার গাইড — এক্সপোর্টে আসে না, আর শেপ নিজে থেকে এতে স্ন্যাপ হয় না।</div>`);
}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p52]');if(!t)return;e.stopPropagation();
  const p=P(),k=t.dataset.p52;
  if(k==='x'){try{closeModal();}catch(x){$('modal').classList.remove('show');}return;}
  if(k==='tg')p.on=!p.on;else if(k==='m'){p.mode=+t.dataset.v;p.on=true;}
  else if(k==='reset'){doc.persp=null;const q=P();q.on=true;}
  commit();dlg();renderOverlay();
},true);
document.addEventListener('input',e=>{
  const t=e.target;if(!(t.dataset&&t.dataset.p52r))return;
  const p=P(),k=t.dataset.p52r,v=parseFloat(t.value);p[k]=k==='op'?v/100:v;const o=$('p52v-'+k);if(o)o.textContent=v;p.on=true;renderOverlay();
},true);
document.addEventListener('change',e=>{if(e.target.dataset&&e.target.dataset.p52r)commit();},true);
const pop=$('more-pop'),b=document.createElement('button');b.className='btn sm';b.id='sb-persp';b.textContent='🔲 Perspective Grid';b.addEventListener('click',dlg);(pop||$('selbar')).appendChild(b);
window.__p52={dlg};
})();

;
/* ==== pro53.js ==== */
/* pro53 (ধাপ ৭গ): বাংলা ↔ English ভাষা বদল। ইংরেজি মোডে পরিচিত UI লেখাগুলো (বাটন, ডায়ালগ, টোস্ট) ইংরেজিতে দেখায়।
   সীমা: সব বাংলা লেখা অনুবাদ করা নেই — অনুবাদ না থাকলে বাংলাই থাকে। আপনার নিজের লেখা (টেক্সট শেপ) কখনো বদলায় না। */
(function(){
const $=id=>document.getElementById(id);
const D={
/* হোম / সেটিংস */
'মোবাইলের ভেক্টর স্টুডিও':'Mobile vector studio','চালিয়ে যান':'Continue','শেষ কাজ':'Last project','নতুন কাজ তৈরি। আগের কাজ History › সংস্করণে সেভ আছে':'New project created. Your previous work is saved in History › Versions',
'নতুন কাজ':'New project','টেমপ্লেট':'Templates','ফাইল':'Files','.illustra ফাইল খুলুন':'Open .illustra file','স্কোয়ার':'Square','পোস্ট':'Post','স্টোরি':'Story','ওয়াইড':'Wide','আইকন':'Icon','তৈরি করুন':'Create',
'টিপস: দুই আঙুলে জুম/প্যান':'Tips: two fingers to zoom/pan','দিয়ে গাইড':'for guides','দিয়ে পুরনো ধাপ বা সংস্করণে ফেরা':'to go back to older steps or versions',
'সেটিংস':'Settings','থিম':'Theme','গাঢ় (ডিফল্ট)':'Dark (default)','অ্যাকসেন্ট রং':'Accent colour','কম্পন (বাটনে হালকা হ্যাপটিক)':'Vibration (light haptics on buttons)','অ্যাপ খুললে স্টার্ট স্ক্রিন দেখান':'Show start screen on launch','কম্পন শুধু ফোনে (Android Chrome) কাজ করে।':'Vibration works only on phones (Android Chrome).',
'ভাষা':'Language','গাইড আবার দেখুন':'Show guide again','শর্টকাট তালিকা':'Shortcut list','কীবোর্ড শর্টকাট':'Keyboard shortcuts',
'📖 গাইড আবার দেখুন':'📖 Show guide again','⌨ শর্টকাট তালিকা':'⌨ Shortcut list',
/* টেমপ্লেট নাম */
'সোশ্যাল পোস্ট':'Social post','লোগো ব্যাজ':'Logo badge','ভিজিটিং কার্ড':'Business card','কোট কার্ড':'Quote card','অ্যাপ আইকন':'App icon','ইউটিউব থাম্বনেইল':'YouTube thumbnail','ফেসবুক কভার':'Facebook cover','ঈদ মোবারক':'Eid Mubarak','বিবাহের দাওয়াত':'Wedding invitation','সেল ব্যানার':'Sale banner','ইভেন্ট পোস্টার':'Event poster','সার্টিফিকেট':'Certificate','মেনু কার্ড':'Menu card','পিন্টারেস্ট পিন':'Pinterest pin','মোবাইল ওয়ালপেপার':'Mobile wallpaper','বইয়ের কভার':'Book cover','ইনস্টা টিপস স্লাইড':'Insta tips slide','ইসলামিক কোট (স্টোরি)':'Islamic quote (story)','ইভেন্ট টিকিট':'Event ticket',
/* সাধারণ বার্তা */
'আগে কিছু সিলেক্ট করুন':'Select something first','আগে একটি ছবি সিলেক্ট করুন।':'Select an image first.','আগে একটি ছবি সিলেক্ট করুন':'Select an image first','আগে শেপ সিলেক্ট করুন':'Select a shape first','আগে টেক্সট সিলেক্ট করুন':'Select a text first','আগে shape সিলেক্ট করুন':'Select a shape first','আগে একটা পাথ সিলেক্ট করুন':'Select a path first','আগে একটা গ্রুপ সিলেক্ট করুন':'Select a group first','আগে একটা ছবি সিলেক্ট করুন':'Select an image first','২+ shape সিলেক্ট করুন':'Select 2+ shapes',
'তৈরি হচ্ছে…':'Working…','পড়া হচ্ছে…':'Reading…','এক্সপোর্ট ব্যর্থ':'Export failed','খোলা গেল না':'Could not open','খোলা হয়েছে':'Opened','তৈরি হয়েছে':'Created','প্রয়োগ করুন':'Apply','প্রয়োগ':'Apply','বাতিল':'Cancel','ঠিক আছে':'OK','মুছুন':'Delete','সরান':'Remove','খুলুন':'Open','বন্ধ':'Off','চালু':'On','নতুন':'New','কপি':'Copy','রিসেট':'Reset','রঙ বাছুন':'Pick colour','সিলেক্ট করা':'selected','সিলেক্ট হয়েছে':'selected','টি পাওয়া গেছে':' found','হয়েছে':'done','নেই':'none',
'কোনো লেয়ার নেই। নিচের টুল দিয়ে আঁকা শুরু করুন।':'No layers yet. Start drawing with the tools below.',
'🔍 লেয়ার খুঁজুন (নাম বা ধরন)…':'🔍 Search layers (name or type)…','লেয়ার খুঁজুন':'Search layers',
'আকার ধরে টানুন/সরান':'Drag to resize/move','উপরের বিন্দু দিয়ে রোটেট':'Top dot rotates','খালি জায়গায় টেনে প্যান':'Drag empty space to pan','দুই আঙুলে জুম':'Two fingers to zoom',
/* ধাপ ৪: টেক্সট */
'এখানে লিখুন…':'Type here…','ঠিক আছে':'OK','Box চওড়া':'Box width','⤢ ফিট':'⤢ Fit','🗑':'🗑','✓ ঠিক আছে':'✓ Done','লেখা বদলান':'Edit text','কপি / পেস্ট':'Copy / Paste','কাট':'Cut','সব সিলেক্ট':'Select all','সিলেকশন বাতিল':'Deselect','এই তালিকা':'This list','জুম ইন / আউট':'Zoom in / out','আর্টবোর্ড ফিট':'Fit artboard','১০০% জুম':'100% zoom','সেভ':'Save','এক ধাপ উপরে / নিচে':'Forward / Backward','সবার উপরে / নিচে':'To front / back','১px সরান (Shift = ১০px)':'Nudge 1px (Shift = 10px)','তীর':'Arrows',
'হার্ডওয়্যার কীবোর্ড (ট্যাবলেট/ক্রোমবুক/ব্লুটুথ) থাকলে কাজ করবে।':'Works with a hardware keyboard (tablet / Chromebook / Bluetooth).',
'📐 বক্স করুন (বর্তমান মাপে)':'📐 Make box (current size)','✖ বক্স বন্ধ':'✖ Box off','লেখা বড় হলে অটো লাইন-ভাঙা':'Auto line-break when text grows','অন্য ফিচার: ss03, cv01, -calt':'Other features: ss03, cv01, -calt','Justify (বক্স থাকলে)':'Justify (with box)','Kerning চালু':'Kerning on',
/* ধাপ ৫ */
'Width ও Brush':'Width & Brush','আগে একটা পাথ (Pen / Brush দিয়ে আঁকা লাইন) সিলেক্ট করুন':'Select a path first (a line drawn with Pen / Brush)','Width প্রোফাইল (স্ট্রোকের মোটা-সরু)':'Width profile (stroke thickness)','সমান':'Uniform','শেষে সরু':'Taper end','শুরুতে সরু':'Taper start','দুই মাথা সরু':'Taper both','প্রেসার':'Pressure','ঢেউ':'Wave','মোটা':'Weight','প্রান্ত %':'End %',
'Brush Library (ট্যাপ করলে সিলেক্ট করা পাথে বসবে)':'Brush Library (tap to apply to the selected path)','রং = Stroke রং। প্রান্ত % = সরু মাথার ন্যূনতম মোটা।':'Colour = stroke colour. End % = minimum width at the thin ends.',
'সাধারণ':'Plain','কালির কলম':'Ink pen','ক্যালিগ্রাফি ৪৫°':'Calligraphy 45°','ক্যালিগ্রাফি ১৩৫°':'Calligraphy 135°','মার্কার':'Marker','পেনসিল':'Pencil','খসখসে কালি':'Rough ink','শুকনো ব্রাশ':'Dry brush','ফোঁটা':'Dots','বড় ফোঁটা':'Big dots','সূঁচালো':'Spike',
'রঙে ট্যাপ = সিলেক্ট করা শেপের ফিল (কিছু সিলেক্ট না থাকলে নতুন শেপের রং)':'Tap a colour = fill of the selected shape (or the default colour if nothing is selected)','＋ Swatches-এ যোগ':'＋ Add to Swatches','🔄 এই রঙে Recolor':'🔄 Recolor with this','টি নতুন রং যোগ হয়েছে':' new colours added','সবুজ-সোনালি':'Green-gold',
'সিলেক্ট করা':'Selection','পুরো আর্টবোর্ড':'Whole artboard','টি শেপ,':' shapes,','টি আলাদা রং':' distinct colours','মূল রং':'Original','বাতিল':'Cancel','✓ প্রয়োগ':'✓ Apply','Recolor হয়েছে':'Recolored','রিকালার করার মতো রং পাওয়া যায়নি':'No colours found to recolor',
'রঙের বিন্দুতে ট্যাপ করে রং বদলান।':'Tap a colour point to change it.','(নতুন মেশ —':'(new mesh —','সিলেক্ট করা জায়গার মাপে':'sized to your selection','আর্টবোর্ডের মাঝে':'in the artboard centre','(এডিট মোড)':'(edit mode)','নির্বাচিত বিন্দু':'Selected point','🎲 র‍্যান্ডম':'🎲 Random','সারি':'Rows','কলাম':'Columns','✓ তৈরি করুন':'✓ Create','✓ আপডেট':'✓ Update','Mesh তৈরি হয়েছে':'Mesh created',
'মেশ একটা ছবি হিসেবে তৈরি হয় (ভেক্টর নয়) — সাইজ বদলালে মসৃণই থাকে, তবে অনেক বড় করলে সামান্য ঝাপসা হতে পারে।':'A mesh is created as an image (not vector). It stays smooth when resized, but may blur slightly if enlarged a lot.',
/* ধাপ ৬ */
'আগে একটা ছবি সিলেক্ট করুন':'Select an image first','রিসেট':'Reset','✓ হয়েছে':'✓ Done','পয়েন্ট মুছুন':'Delete point','ফাঁকা জায়গায় ট্যাপ = নতুন পয়েন্ট, টেনে বদলান':'Tap empty space = new point, drag to change',
'আর্টবোর্ড (Bleed/Marks)':'Artboard (Bleed/Marks)','সিলেকশন':'Selection','ফরম্যাট':'Format','স্কেল':'Scale','চারপাশে ফাঁক (px)':'Padding (px)','আগে কিছু সিলেক্ট করুন':'Select something first','সিলেকশন থেকে':'From selection','▦ গ্রিড':'▦ Grid','এখনো কোনো slice নেই':'No slices yet','ব্যাকগ্রাউন্ড ছাড়া (Transparent)':'Transparent background','⬇ এক্সপোর্ট':'⬇ Export','তৈরি হচ্ছে…':'Working…','কোনো slice নেই':'No slices',
'Bleed চালু থাকলে ক্যানভাসে লাল ড্যাশ লাইনে দেখা যায়। শেপ আর্টবোর্ডের বাইরে বাড়িয়ে রাখলে সেটা Bleed এ ছাপা হবে।':'When Bleed is on it shows as a red dashed line. Shapes extended past the artboard will print in the bleed.','PDF এ ছবি (raster) থাকে, ভেক্টর নয়।':'The PDF contains a raster image, not vectors.',
'Pixel Preview চালু — জুম করে পিক্সেল দেখুন':'Pixel Preview on — zoom in to see pixels','Pixel Preview বন্ধ':'Pixel Preview off','PDF/AI পড়া হচ্ছে…':'Reading PDF/AI…','PDF/AI খোলা গেল না:':'Could not open PDF/AI:','খোলা হয়েছে —':'Opened —','টি পাথ':' paths','টি ছবি':' images','বাদ গেছে:':'skipped:','টি টেক্সট অংশ':' text parts','টি গ্র্যাডিয়েন্ট/প্যাটার্ন':' gradients/patterns','ক্লিপিং':'clipping','📄 PDF / AI খুলুন':'📄 Open PDF / AI','🎨 PSD খুলুন':'🎨 Open PSD',
/* Perspective */
'রেখা সংখ্যা':'Line count','স্বচ্ছতা':'Opacity','↺ জায়গা রিসেট':'↺ Reset positions','✓ চালু':'✓ On','রঙিন বিন্দু (VP) আঙুলে টেনে সরান। এটা শুধু আঁকার গাইড — এক্সপোর্টে আসে না, আর শেপ নিজে থেকে এতে স্ন্যাপ হয় না।':'Drag the coloured vanishing points (VP). This is only a drawing guide — it is not exported and shapes do not snap to it.',
/* গাইড বোতাম */
'বাদ দিন':'Skip','পরের ›':'Next ›','✓ শুরু করি':'✓ Get started',
/* প্যানেল / টুল সম্পর্কিত শব্দ */
'আর্টবোর্ড':'Artboard','লেয়ার':'Layer','ছবি':'Image','টেক্সট':'Text','পাথ':'Path','ব্যাকগ্রাউন্ড':'Background','ফন্ট':'Font','রঙ':'Colour','ব্রাশ':'Brush','ফাইল':'File','সংস্করণ':'Version','এক্সপোর্ট':'Export',
/* ক্রিয়া শব্দ (টুকরো) */
'অবজেক্ট':'objects','সিলেক্ট করুন':'select','চাপুন':'tap','করুন':'','বদলান':'change','অনুপাত ঠিক রাখুন':'Keep proportions'
};
const KEYS=Object.keys(D).sort((a,b)=>b.length-a.length);
const BN=/[ঀ-৿]/,DIG='০১২৩৪৫৬৭৮৯';
let lang='bn';try{lang=localStorage.getItem('illustra-lang')||'bn';}catch(e){}
window.__lang=lang;
const touched=new Set(),origT=new WeakMap(),origA=new WeakMap();
function tr(s){
  if(!BN.test(s))return s;let o=s;
  for(const k of KEYS){if(o.indexOf(k)>=0)o=o.split(k).join(D[k]);}
  return o.replace(/[০-৯]/g,c=>DIG.indexOf(c));
}
const skip=n=>{const p=n.parentElement;if(!p)return true;if(p.closest('svg,textarea,script,style,#txp textarea,.code'))return true;return false;};
function doNode(n){
  if(n.nodeType===3){
    if(skip(n))return;const v=n.nodeValue;
    if(!origT.has(n)&&BN.test(v)){const t=tr(v);if(t!==v){origT.set(n,v);touched.add(n);n.nodeValue=t;}}
    else if(origT.has(n)&&BN.test(v)&&v!==origT.get(n)){/* বিষয়বস্তু বদলেছে */const t=tr(v);origT.set(n,v);if(t!==v)n.nodeValue=t;}
    return;
  }
  if(n.nodeType!==1)return;
  if(n.closest&&n.closest('svg'))return;
  ['placeholder','title','aria-label'].forEach(a=>{const v=n.getAttribute&&n.getAttribute(a);if(v&&BN.test(v)){const t=tr(v);if(t!==v){const m=origA.get(n)||{};if(!(a in m))m[a]=v;origA.set(n,m);touched.add(n);n.setAttribute(a,t);}}});
  n.childNodes.forEach(doNode);
}
function sweep(){doNode(document.body);}
function revert(){
  touched.forEach(n=>{
    if(!n.isConnected)return;
    if(n.nodeType===3&&origT.has(n))n.nodeValue=origT.get(n);
    else if(n.nodeType===1&&origA.has(n)){const m=origA.get(n);Object.keys(m).forEach(a=>n.setAttribute(a,m[a]));}
  });touched.clear();
}
let busy=false;
const mo=new MutationObserver(ms=>{
  if(lang!=='en'||busy)return;busy=true;
  try{ms.forEach(m=>{if(m.type==='characterData')doNode(m.target);else m.addedNodes.forEach(doNode);if(m.type==='attributes')doNode(m.target);});}finally{busy=false;}
});
mo.observe(document.body,{childList:true,subtree:true,characterData:true});
function setLang(l){
  lang=l;window.__lang=l;try{localStorage.setItem('illustra-lang',l);}catch(e){}
  busy=true;try{if(l==='en')sweep();else revert();}finally{busy=false;}
  document.documentElement.lang=l==='en'?'en':'bn';
  try{renderProps();}catch(e){}
}
/* সেটিংসে ভাষা বাছাই */
function addLang(){
  const sh=$('sheet');if(!sh||sh.querySelector('#st-lang'))return;
  const h=sh.querySelector('h3');if(!h||!/সেটিংস|Settings/.test(h.textContent))return;
  const d=document.createElement('div');d.id='st-lang';
  d.innerHTML=`<div class="muted" style="margin:10px 0 6px">${lang==='en'?'Language':'ভাষা'}</div><div class="row" style="gap:8px"><button class="btn ${lang==='bn'?'pri':''}" data-lg="bn">বাংলা</button><button class="btn ${lang==='en'?'pri':''}" data-lg="en">English</button></div>`;
  sh.appendChild(d);
}
document.addEventListener('click',e=>{
  const b=e.target.closest&&e.target.closest('[data-lg]');if(!b)return;e.stopPropagation();
  setLang(b.dataset.lg);const sh=$('sheet');const x=sh&&sh.querySelector('#st-lang');if(x)x.remove();
  // সেটিংস আবার আঁকা: বাটনের রং আপডেট
  addLang();
},true);
new MutationObserver(addLang).observe($('sheet'),{childList:true});
if(lang==='en')setTimeout(sweep,50);
window.__p53={setLang,tr,D};
})();

;
/* ==== pro54.js ==== */
/* pro54: native (Capacitor) save/share glue. Browser behaviour unchanged. */
(function(){
  const C=window.Capacitor;
  const native=!!(C&&C.isNativePlatform&&C.isNativePlatform());
  window.__native=native;
  if(!native)return;
  const P=()=>C.Plugins||{};
  function b64(blob){return new Promise((ok,no)=>{const r=new FileReader();r.onload=()=>ok(String(r.result).split(',')[1]||'');r.onerror=no;r.readAsDataURL(blob);});}
  const safe=n=>String(n).replace(/[\\/:*?"<>|]/g,'_');
  async function writeTmp(blob,name){
    const FS=P().Filesystem;
    await FS.writeFile({path:safe(name),data:await b64(blob),directory:'CACHE'});
    return (await FS.getUri({path:safe(name),directory:'CACHE'})).uri;
  }
  async function shareBlob(blob,name){
    try{const uri=await writeTmp(blob,name);await P().Share.share({title:name,files:[uri],dialogTitle:'Illustra'});}
    catch(e){if(!(e&&/cancel/i.test(String(e.message||e))))toast('শেয়ার হয়নি: '+(e&&e.message||e),3500);}
  }
  const oldSave=window.saveFile;
  window.saveFile=async function(blob,name,kind){
    try{
      const FS=P().Filesystem;if(!FS)throw 0;
      const sub=kind==='proj'?'Projects':'Pictures';
      await FS.writeFile({path:'Illustra/'+sub+'/'+safe(name),data:await b64(blob),directory:'DOCUMENTS',recursive:true});
      toast('সেভ হয়েছে: Documents/Illustra/'+sub+'/'+name,3500);
    }catch(e){return oldSave?oldSave(blob,name,kind):0;}
  };
  window.toPhotos=function(b,n){if(P().Share&&P().Filesystem)return shareBlob(b,n);return window.saveFile(b,n,'pic');};
})();

;
/* ==== pro55.js ==== */
/* pro55: টেক্সট সিলেক্ট করলে হ্যান্ডেল — ⧉ কপি (বাঁ-ওপর), ✕ ডিলিট (ডান-ওপর), ⤡ সাইজ (ডান-নিচ), ↔ বক্স-ওয়াইডথ (ডান-মাঝ) */
(function(){
const $=id=>document.getElementById(id);
const NS='http://www.w3.org/2000/svg';
const tgt=()=>{if(typeof tool==='undefined'||tool!=='select'||selIds.length!==1)return null;const s=byId(selIds[0]);return s&&s.type==='text'&&!s.tp&&!s.lock&&s.vis?s:null;};
const BLUE='#3ea6f0',RED='#ef5350';
const sel1=()=>typeof tool!=='undefined'&&tool==='select'&&selIds.length>=1;
const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  try{
    if(!sel1())return;const over=$('over');if(!over||!over.querySelector('[data-h="rot"]'))return;
    const z=view.z,U=curBox;if(!U)return;
    // ফ্রেম: সলিড নীল
    const fr=over.querySelector('rect[stroke-dasharray]');if(fr){fr.setAttribute('stroke',BLUE);fr.removeAttribute('stroke-dasharray');}
    over.querySelectorAll('circle[data-h]').forEach(c=>{c.setAttribute('stroke',BLUE);c.setAttribute('fill','#fff');c.setAttribute('fill-opacity','1');c.setAttribute('r',4.2/z);c.setAttribute('stroke-width',1.2/z);
      const h=document.createElementNS(NS,'circle');h.setAttribute('cx',c.getAttribute('cx'));h.setAttribute('cy',c.getAttribute('cy'));h.setAttribute('r',12/z);h.setAttribute('fill','transparent');h.setAttribute('stroke','none');h.setAttribute('data-h',c.getAttribute('data-h'));c.after(h);});
    const R0=7/z,RS=7/z,RR=5/z,H=14/z,o=4/z;
    const btn=(cx,cy,sym,bg,attr,val,Rv)=>{const R=Rv||R0;
      const g=document.createElementNS(NS,'g');
      const c=document.createElementNS(NS,'circle');
      c.setAttribute('cx',cx);c.setAttribute('cy',cy);c.setAttribute('r',R);c.setAttribute('fill',bg);c.setAttribute('stroke','#fff');c.setAttribute('stroke-width',1.5/z);c.setAttribute(attr,val);
      const t=document.createElementNS(NS,'text');
      t.setAttribute('x',cx);t.setAttribute('y',cy);t.setAttribute('font-size',R*1.2);t.setAttribute('fill','#fff');t.setAttribute('text-anchor','middle');t.setAttribute('dominant-baseline','central');t.setAttribute('pointer-events','none');t.textContent=sym;
      const hit=document.createElementNS(NS,'circle');hit.setAttribute('cx',cx);hit.setAttribute('cy',cy);hit.setAttribute('r',H);hit.setAttribute('fill','transparent');hit.setAttribute('stroke','none');hit.setAttribute(attr,val);
      g.appendChild(c);g.appendChild(t);g.appendChild(hit);return g;
    };
    const rm=k=>{const c=over.querySelector('[data-h="'+k+'"]');if(c)c.remove();};
    ['nw','ne','se','rot'].forEach(rm);
    over.querySelectorAll('line[stroke="#7c6cff"]').forEach(l=>{ // পুরনো ঘোরানোর লাইন
      const x1=+l.getAttribute('x1'),y1=+l.getAttribute('y1');if(Math.abs(x1-(U.x+U.w/2))<1e-6&&Math.abs(y1-U.y)<1e-6){l.setAttribute('stroke',BLUE);const y=U.y+U.h,cy=U.y+U.h+20/z;l.setAttribute('y1',y);l.setAttribute('y2',cy);}});
    over.appendChild(btn(U.x-o,U.y-o,'⧉',BLUE,'data-act','dup',RS));
    over.appendChild(btn(U.x+U.w+o,U.y-o,'✕',RED,'data-act','del',RS));
    over.appendChild(btn(U.x+U.w+o,U.y+U.h+o,'⤡',BLUE,'data-h','se'));
    over.appendChild(btn(U.x+U.w/2,U.y+U.h+20/z,'↻',BLUE,'data-h','rot',RR));
    // টেক্সট: ডান-মাঝের ডটে ↔ (বক্স-ওয়াইডথ)
    if(tgt()){
      let e=over.querySelector('[data-h="e"]');
      if(!e){e=document.createElementNS(NS,'circle');e.setAttribute('data-h','e');e.setAttribute('cx',U.x+U.w);e.setAttribute('cy',U.y+U.h/2);e.setAttribute('stroke',BLUE);e.setAttribute('stroke-width',2/z);e.setAttribute('fill','#fff');over.appendChild(e);}
      e.setAttribute('r',6/z);e.setAttribute('stroke-width',1.5/z);
      if(!over.querySelector('circle[data-h="e"][fill="transparent"]')){const eh=document.createElementNS(NS,'circle');eh.setAttribute('cx',e.getAttribute('cx'));eh.setAttribute('cy',e.getAttribute('cy'));eh.setAttribute('r',12/z);eh.setAttribute('fill','transparent');eh.setAttribute('stroke','none');eh.setAttribute('data-h','e');e.after(eh);}
      const t=document.createElementNS(NS,'text');t.setAttribute('x',e.getAttribute('cx'));t.setAttribute('y',e.getAttribute('cy'));t.setAttribute('font-size',8/z);t.setAttribute('fill',BLUE);t.setAttribute('text-anchor','middle');t.setAttribute('dominant-baseline','central');t.setAttribute('pointer-events','none');t.textContent='↔';over.appendChild(t);
    }
  }catch(x){console.warn('p55',x);}
};

/* ⤡ দিয়ে টানলে শুধু ছোট-বড়: সাইজের সাথে বক্স/স্পেসিং/রান-সাইজও একই অনুপাতে — লাইন-ভাঙা বদলায় না */
const omg=window.mapGeom;
window.mapGeom=function(s,M){
  if(s&&s.type==='text'&&!s.tp){
    const o=s.size;omg.apply(this,arguments);
    const k=o>0?s.size/o:1;
    if(Math.abs(k-1)>1e-6){
      ['bw','ps','ind','ls','bs','pd'].forEach(f=>{if(s[f])s[f]=s[f]*k;});
      if(s.cf)Object.keys(s.cf).forEach(i=>{if(s.cf[i].size)s.cf[i]={...s.cf[i],size:s.cf[i].size*k};});
    }
    return;
  }
  return omg.apply(this,arguments);
};
const ptOf=e=>{const r=$('cv').getBoundingClientRect();return {x:(e.clientX-r.left-view.x)/view.z,y:(e.clientY-r.top-view.y)/view.z};};
let tap=null,wd=null;
document.addEventListener('pointerdown',e=>{
  const el=e.target;if(!el||!el.getAttribute)return;
  const act=el.getAttribute('data-act');
  if(act&&sel1()){e.stopImmediatePropagation();e.preventDefault();tap={act,id:e.pointerId,x:e.clientX,y:e.clientY};return;}
  if(el.getAttribute('data-h')==='e'){
    const s=tgt();if(!s)return;
    e.stopImmediatePropagation();e.preventDefault();
    const bb=bboxOf(s),orig=String(s.text);
    wd={s,id:e.pointerId,moved:false,orig,joined:orig.replace(/([^\n])\n(?!\n)/g,'$1 '),bw0:s.bw>0?s.bw:(bb?bb.w:200),bk:s.bk};window.__wdS=s;
  }
},true);
let pend=null,raf=0;
function step(){
  raf=0;if(!wd||!pend)return;
  const p=pend;pend=null;
  const nb=Math.max(40,Math.round(p.x-wd.s.x));
  if(nb===wd.last)return;wd.last=nb;
  wd.s.bw=nb;
  if(wd.s.bw>wd.bw0+4&&wd.joined!==wd.orig){wd.s.text=wd.joined;delete wd.s.bk;}else{wd.s.text=wd.orig;if(wd.bk)wd.s.bk=wd.bk;}
  render();try{renderOverlay();}catch(x){}
}
window.addEventListener('pointermove',e=>{
  if(!wd||e.pointerId!==wd.id)return;
  e.stopImmediatePropagation();e.preventDefault();wd.moved=true;
  pend=ptOf(e);if(!raf)raf=requestAnimationFrame(step);
},true);
function up(e){
  if(tap&&e.pointerId===tap.id){
    const t=tap;tap=null;e.stopImmediatePropagation();
    if(e.type==='pointerup'&&Math.hypot(e.clientX-t.x,e.clientY-t.y)<14){if(t.act==='dup')dupSel();else if(t.act==='del')delSel();}
    return;
  }
  if(wd&&e.pointerId===wd.id){e.stopImmediatePropagation();const m=wd.moved;if(pend)step();wd=null;window.__wdS=null;if(m){commit();try{renderOverlay();}catch(x){}try{renderProps();}catch(x){}}}
}
window.addEventListener('pointerup',up,true);window.addEventListener('pointercancel',up,true);
})();

;
/* ==== pro56.js ==== */
/* pro56: Illustrator-style Type Tool — আর্টবোর্ডে সরাসরি টাইপ (contenteditable), কয়েকটা অক্ষর বেছে ফরম্যাট (s.cf), বার নেই — ফরম্যাট নিচের Properties-এ */
(function(){
const $=id=>document.getElementById(id);
const NS='http://www.w3.org/2000/svg';
const st=document.createElement('style');
st.textContent=`#txed{position:fixed;z-index:55;display:none;margin:0;padding:0;border:0;outline:1.5px dashed #4aa3ff;outline-offset:3px;caret-color:#4aa3ff;-webkit-user-select:text;user-select:text;touch-action:manipulation;box-sizing:content-box;width:max-content;max-width:none;min-width:8px;min-height:1em;-webkit-text-size-adjust:none}
#txed.show{display:block}#txed::selection,#txed *::selection{background:#4aa3ff88}
body.txing #over{display:none}
.p56row{display:flex;gap:6px;flex-wrap:wrap;align-items:center;margin:4px 0}
.p56row .btn{min-width:44px;min-height:40px}
.p56row input[type=color]{width:46px;height:40px;padding:2px;border-radius:8px;border:1px solid #fff4;background:none}
.p56row input[type=number]{width:64px;height:40px;background:#12121f;color:#fff;border:1px solid #555;border-radius:8px;text-align:center}
.p56hint{font-size:12px;color:#b8b8d0;margin:2px 0 4px}`;
document.head.appendChild(st);
const box=document.createElement('div');box.id='txed';box.contentEditable='true';box.spellcheck=false;
box.setAttribute('autocapitalize','off');box.setAttribute('autocorrect','off');
document.body.appendChild(box);
const hid=document.createElement('style');document.head.appendChild(hid);
['hs','vs','pd'].forEach(k=>{if(!TEXT_KEYS.includes(k))TEXT_KEYS.push(k);});
let ed=null,lastR=[0,0];
window.__txing=false;

/* ---------- মডেল: DOM <-> s.text + s.cf ---------- */
function scan(T){
  let text='',cf={},pos=null;
  const mark=(n,o)=>{if(T&&pos===null&&n===T.node&&o===T.off)pos=text.length;};
  function walk(n,stl){
    if(n.nodeType===3){const t=n.nodeValue;
      for(let k=0;k<t.length;k++){mark(n,k);const c=t[k]===' '?' ':t[k];if(stl)cf[text.length]=stl;text+=c;}
      mark(n,t.length);return;}
    if(n.nodeType!==1)return;
    if(n.nodeName==='BR'){
      if(n.parentNode===box&&n===box.lastChild)return;
      if(n.parentNode!==box&&n.parentNode.childNodes.length===1)return;
      text+='\n';return;}
    let s2=stl;if(n.dataset&&n.dataset.st){try{s2=JSON.parse(n.dataset.st);}catch(e){}}
    if(n.nodeName==='DIV'&&n.parentNode===box&&n.previousSibling)text+='\n';
    for(let k=0;k<n.childNodes.length;k++){mark(n,k);walk(n.childNodes[k],s2);}
    mark(n,n.childNodes.length);
  }
  for(let k=0;k<box.childNodes.length;k++){mark(box,k);walk(box.childNodes[k],null);}
  mark(box,box.childNodes.length);
  return {text,cf,pos};
}
function curRange(){
  const sel=getSelection();if(!sel||!sel.anchorNode||!box.contains(sel.anchorNode)||!box.contains(sel.focusNode))return null;
  const a=scan({node:sel.anchorNode,off:sel.anchorOffset}).pos,b=scan({node:sel.focusNode,off:sel.focusOffset}).pos;
  if(a==null||b==null)return null;return [Math.min(a,b),Math.max(a,b)];
}
document.addEventListener('selectionchange',()=>{if(!ed)return;const r=curRange();if(r)lastR=r;});
function locate(idx){
  const w=document.createTreeWalker(box,NodeFilter.SHOW_TEXT);let acc=0,n,last=null;
  while((n=w.nextNode())){const l=n.nodeValue.length;if(idx<=acc+l)return [n,idx-acc];acc+=l;last=n;}
  return last?[last,last.nodeValue.length]:[box,0];
}
function setSelIdx(a,b){
  try{const s=getSelection(),r=document.createRange(),A=locate(a),B=locate(b);r.setStart(A[0],A[1]);r.setEnd(B[0],B[1]);s.removeAllRanges();s.addRange(r);}catch(e){}
}
const key=o=>o?JSON.stringify(o):'';
function runCss(o,s,z){
  let c='';
  if(o.fill)c+=`color:${o.fill};`;
  if(o.fw)c+=`font-weight:${o.fw};`;
  if(o.fi)c+=`font-style:italic;`;
  if(o.ul)c+=`text-decoration:underline;`;
  if(o.sv)c+=`vertical-align:${o.sv==='sup'?'super':'sub'};font-size:${(o.size||s.size)*.65*z}px;`;else if(o.size)c+=`font-size:${o.size*z}px;`;
  if(o.font)c+=`font-family:'${o.font}',sans-serif;`;
  return c;
}
function renderDOM(){
  const s=ed.s,z=view.z,text=String(s.text),cf=s.cf||{};
  box.textContent='';
  let i=0;
  while(i<text.length){
    const k=key(cf[i]);let j=i+1;while(j<text.length&&key(cf[j])===k)j++;
    const t=text.slice(i,j);
    if(cf[i]){const sp=document.createElement('span');sp.dataset.st=k;sp.style.cssText=runCss(cf[i],s,z);sp.textContent=t;box.appendChild(sp);}
    else box.appendChild(document.createTextNode(t));
    i=j;
  }
  if(text.endsWith('\n'))box.appendChild(document.createElement('br'));
}
function readModel(){
  const m=scan(null),s=ed.s;
  if(s.text!==m.text)delete s.bk;
  s.text=m.text;
  const ks=Object.keys(m.cf);
  if(ks.length)s.cf=m.cf;else delete s.cf;
}

/* ---------- পজিশন ---------- */
function metrics(s){
  try{const c=document.createElement('canvas').getContext('2d');c.font=`${s.fi?'italic ':''}${s.fw&&s.fw!=='normal'?s.fw+' ':''}100px '${s.font}',sans-serif`;
    const m=c.measureText('Hg');if(m.fontBoundingBoxAscent)return {a:m.fontBoundingBoxAscent/100,d:m.fontBoundingBoxDescent/100};}catch(e){}
  return {a:.9,d:.25};
}
function place(){
  if(!ed)return;const s=ed.s,z=view.z,r=$('cv').getBoundingClientRect(),M=metrics(s);
  const lh=s.size*(s.lh||1.2),off=(lh-s.size*(M.a+M.d))/2+s.size*M.a;
  const area=s.bw>0,al=s.ta||'start';
  const bl=s.y-(s.bs||0);
  const pd=area?(s.pd||0):0,ax=r.left+view.x+(s.x+pd)*z;
  box.style.top=(r.top+view.y+(bl-off)*z)+'px';
  box.style.left=ax+'px';
  box.style.transform='none';
  box.style.width=area?(Math.max(20,s.bw-2*pd)*z)+'px':'max-content';
  box.style.minWidth=(s.size*.6*z)+'px';
  box.style.font=`${s.fi?'italic ':''}${s.fw&&s.fw!=='normal'?s.fw+' ':''}${s.size*z}px/${lh*z}px '${s.font}',sans-serif`;
  box.style.letterSpacing=((s.ls||0)*z)+'px';
  box.style.textAlign=al==='middle'?'center':al==='end'?'right':(s.jf&&area?'justify':'left');
  box.style.whiteSpace=area?'pre-wrap':'pre';
  box.style.textDecoration=[s.ul&&'underline',s.st&&'line-through'].filter(Boolean).join(' ')||'none';
  const f=s.fill&&/^#[0-9a-f]{6}$/i.test(s.fill)?s.fill:'#000000';
  box.style.color=f;
  const lum=(parseInt(f.slice(1,3),16)*.3+parseInt(f.slice(3,5),16)*.59+parseInt(f.slice(5,7),16)*.11);
  box.style.background=lum>170?'#222a':'#ffffffd8';
}
let lastV='';
setInterval(()=>{if(!ed)return;const v=view.x+'|'+view.y+'|'+view.z;if(v!==lastV){lastV=v;renderDOM();place();}},80);

/* ---------- খোলা / বন্ধ ---------- */
function open(s,isNew){
  if(ed)close();
  ed={s,isNew};selIds=[s.id];lastV='';lastR=[0,0];
  hid.textContent=`#shapes [data-id="${s.id}"]{visibility:hidden}`;
  if(isNew)s.text='';
  try{renderProps();updateBars();}catch(e){}
  fullRender();
  document.body.classList.add('txing');window.__txing=true;
  box.classList.add('show');renderDOM();place();
  try{renderProps();}catch(e){}
  const tb=document.getElementById('tbar');if(tb)tb.classList.remove('show');
  setTimeout(()=>{box.focus({preventScroll:true});const n=String(s.text).length;setSelIdx(n,n);keepVisible();},60);
}
function keepVisible(){
  if(!ed)return;
  try{
    const vv=window.visualViewport,vh=vv?vv.height:innerHeight,top0=vv?vv.offsetTop:0;
    const cvr=$('cv').getBoundingClientRect(),tr=box.getBoundingClientRect();
    const minT=cvr.top+10,maxB=top0+vh-14;let dy=0;
    if(tr.bottom>maxB)dy=maxB-tr.bottom;
    if(tr.top+dy<minT)dy=minT-tr.top;
    if(Math.abs(dy)>1){view.y+=dy;applyView();place();}
  }catch(e){}
}
if(window.visualViewport)visualViewport.addEventListener('resize',()=>setTimeout(()=>{place();keepVisible();},120));
function close(){
  if(!ed)return;const s=ed.s;readModel();ed=null;
  box.classList.remove('show');box.blur();hid.textContent='';document.body.classList.remove('txing');window.__txing=false;
  if(!String(s.text).trim()){doc.shapes=doc.shapes.filter(x=>x!==s);selIds=[];}
  commit();fullRender();try{renderProps();updateBars();}catch(e){}
}
window.__openTextEditor=open;window.__closeTextEditor=close;
window.__txApplyFmt=p=>applyFmt(p);window.__txHasRange=()=>{if(!ed)return false;const r=rangeNow();return r[0]!==r[1];};window.__txRefresh=()=>{if(!ed)return;renderDOM();place();render();};

box.addEventListener('input',()=>{if(!ed)return;readModel();render();place();keepVisible();});
box.addEventListener('keydown',e=>{e.stopPropagation();});
document.addEventListener('keydown',e=>{if(ed&&e.key==='Escape'){e.preventDefault();e.stopImmediatePropagation();close();}},true);
box.addEventListener('paste',e=>{e.preventDefault();const t=(e.clipboardData||window.clipboardData).getData('text/plain');if(t)document.execCommand('insertText',false,t);});
box.addEventListener('pointerdown',e=>e.stopPropagation());

/* ---------- নির্বাচিত অংশে ফরম্যাট ---------- */
const styleAt=(s,cf,i)=>Object.assign({},{fill:s.fill,fw:s.fw||'normal',fi:!!s.fi,ul:!!s.ul,size:s.size},cf[i]||{});
function rangeNow(){const r=curRange()||lastR;return r;}
function applyFmt(patch){
  if(!ed)return;const s=ed.s;
  const m=scan(null);const cf=m.cf;let [a,b]=rangeNow();
  const L=m.text.length;a=Math.min(a,L);b=Math.min(b,L);
  if(a!==b&&window.Intl&&Intl.Segmenter){try{ // বাংলা যুক্তাক্ষর/কার-চিহ্ন যেন মাঝখানে না ভাঙে
    let a2=a,b2=b;for(const g of new Intl.Segmenter(undefined,{granularity:'grapheme'}).segment(m.text)){const e=g.index+g.segment.length;if(g.index<a&&a<e)a2=g.index;if(g.index<b&&b<e)b2=e;}
    a=a2;b=b2;}catch(e){}}
  s.text=m.text;
  if(a===b){ // সিলেকশন নেই = পুরো লেখা
    for(const k in patch){const v=patch[k];
      if(k==='sv'){for(let i=0;i<m.text.length;i++){if(m.text[i]==='\n')continue;const o={...(cf[i]||{})};if(v==null)delete o.sv;else o.sv=v;if(Object.keys(o).length)cf[i]=o;else delete cf[i];}continue;}
      if(k==='fill'){s.fill=v;s.fillOn=true;s.grad=false;}else if(k==='size'){s.size=v;cur.tsize=v;}else s[k]=v;
      for(const i in cf){if(cf[i][k]!==undefined){const o={...cf[i]};delete o[k];if(Object.keys(o).length)cf[i]=o;else delete cf[i];}}
    }
  }else{
    for(let i=a;i<b;i++){if(m.text[i]==='\n')continue;const o={...(cf[i]||{})};
      for(const k in patch){if(patch[k]==null)delete o[k];else o[k]=patch[k];}
      if(Object.keys(o).length)cf[i]=o;else delete cf[i];}
  }
  if(Object.keys(cf).length)s.cf=cf;else delete s.cf;
  renderDOM();place();setSelIdx(a,b);lastR=[a,b];render();
  refreshSection();
}
function stateOf(){
  const s=ed.s,m=scan(null),[a,b]=rangeNow(),i=Math.min(a,Math.max(0,m.text.length-1));
  const rng=a===b?[0,m.text.length]:[a,b];let allB=true,allI=true,allU=true,any=false;
  for(let k=rng[0];k<rng[1];k++){if(m.text[k]==='\n')continue;any=true;const o=styleAt(s,m.cf,k);
    if(!(o.fw==='bold'||+o.fw>=600))allB=false;if(!o.fi)allI=false;if(!o.ul)allU=false;}
  const o=styleAt(s,m.cf,i);
  let allP=true,allS=true;for(let k=rng[0];k<rng[1];k++){if(m.text[k]==='\n')continue;const sv=(m.cf[k]||{}).sv;if(sv!=='sup')allP=false;if(sv!=='sub')allS=false;}
  return {p:any&&allP,sb:any&&allS,b:any&&allB,i:any&&allI,u:any&&allU,fill:/^#[0-9a-f]{6}$/i.test(o.fill||'')?o.fill:'#000000',size:Math.round(o.size||s.size),has:a!==b};
}
function secHTML(){
  const t=stateOf();
  return `<div class="sec">✎ নির্বাচিত অংশের ফরম্যাট</div>
<div class="p56hint">${t.has?'শুধু নির্বাচিত অক্ষরে প্রযোজ্য':'অক্ষর নির্বাচন না থাকলে পুরো লেখায় প্রযোজ্য'} (কীবোর্ড নামিয়ে বা লেখা ধরে টেনে নির্বাচন করুন)</div>
<div class="p56row"><button class="btn${t.b?' pri':''}" data-p56="b"><b>B</b></button><button class="btn${t.i?' pri':''}" data-p56="i"><i>I</i></button><button class="btn${t.u?' pri':''}" data-p56="u"><u>U</u></button>
<input type="color" data-p56c="1" value="${t.fill}"><button class="btn" data-p56="sm">−</button><input type="number" data-p56n="1" value="${t.size}" min="4" max="1000"><button class="btn" data-p56="sp">＋</button><button class="btn${t.p?' pri':''}" data-p56="sup" title="Superscript">x²</button><button class="btn${t.sb?' pri':''}" data-p56="sub" title="Subscript">x₂</button><button class="btn" data-p56="clr" title="ফরম্যাট মুছুন">⌫</button></div>`;
}
function refreshSection(){
  const el=document.getElementById('p56sec');if(!el||!ed)return;
  const a=document.activeElement;if(a&&el.contains(a)&&(a.type==='color'||a.type==='number'))return;
  el.innerHTML=secHTML();
}
/* প্যানেল বাটনে ফোকাস/সিলেকশন যেন না হারায় */
document.addEventListener('pointerdown',e=>{const t=e.target;if(ed&&t.closest&&t.closest('[data-p56]'))e.preventDefault();},true);
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p56]');if(!t||!ed)return;
  e.stopPropagation();const k=t.dataset.p56,st=stateOf(),s=ed.s;
  if(k==='b')applyFmt({fw:st.b?'normal':'bold'});
  else if(k==='i')applyFmt({fi:!st.i});
  else if(k==='u')applyFmt({ul:!st.u});
  else if(k==='sm'||k==='sp')applyFmt({size:Math.max(4,Math.round(st.size+(k==='sp'?1:-1)*Math.max(1,Math.round(st.size*.08))))});
  else if(k==='sup')applyFmt({sv:st.p?null:'sup'});
  else if(k==='sub')applyFmt({sv:st.sb?null:'sub'});
  else if(k==='clr')applyFmt({fill:null,fw:null,fi:null,ul:null,size:null,font:null,sv:null});
},true);
document.addEventListener('input',e=>{
  if(!ed)return;const t=e.target;
  if(t.dataset&&t.dataset.p56c){e.stopPropagation();applyFmt({fill:t.value});}
  else if(t.dataset&&t.dataset.p56n){e.stopPropagation();const v=parseFloat(t.value);if(v>=4)applyFmt({size:v});}
},true);

/* ---------- প্রপার্টি প্যানেল: Character + Paragraph (Illustrator-এর মতো) ---------- */
const oldTypo=window.typoUI;
const FEATS=[['onum','১২৩ old'],['tnum','tab'],['frac','½'],['smcp','small caps'],['ss01','ss01'],['ss02','ss02'],['-liga','liga off']];
window.typoUI=function(s){
  if(s.tp)return oldTypo(s);
  const sel=(k,lab,opts,val)=>`<div class="row"><label>${lab}</label><select data-k="${k}">${opts.map(([v,l])=>`<option value="${v}" ${val===v?'selected':''}>${l}</option>`).join('')}</select></div>`;
  const ck=(k,l,on)=>`<label class="chip" style="display:inline-flex;align-items:center;gap:4px;margin:2px 6px 2px 0"><input type="checkbox" data-k="${k}" ${on?'checked':''}>${l}</label>`;
  const has=t=>String(s.ff||'').split(/[\s,]+/).includes(t);
  const al=s.ta||'start';
  let h=(window.__txing&&ed&&ed.s===s)?'<div id="p56sec">'+secHTML()+'</div>':'';
  h+=`<div class="sec">Character</div>`
   +sel('fw','Weight',[['100','Thin'],['200','Extra light'],['300','Light'],['normal','Regular'],['500','Medium'],['600','Semi bold'],['bold','Bold'],['800','Extra bold'],['900','Black']],s.fw||'normal')
   +`<div class="row full" style="flex-wrap:wrap">${ck('fi','<i>I</i>talic',s.fi)}${ck('ul','<u>U</u>nderline',s.ul)}${ck('st','<s>S</s>trike',s.st)}${ck('sc','Small caps',s.sc)}</div>`
   +rng('Tracking','ls',-10,60,0.5,s.ls||0)+rng('Leading','lh',.6,3,.05,s.lh||1.2,v=>Number(v).toFixed(2))
   +rng('Horizontal scale','hs',.25,3,.01,s.hs||1,v=>Math.round(v*100)+'%')+rng('Vertical scale','vs',.25,3,.01,s.vs||1,v=>Math.round(v*100)+'%')
   +rng('Baseline shift','bs',-80,80,1,s.bs||0)
   +`<div class="p56row"><button class="btn" data-p56o="sup">x² Superscript</button><button class="btn" data-p56o="sub">x₂ Subscript</button><button class="btn" data-p56o="nosv">x Normal</button></div>`
   +`<div class="row full">${ck('kern','Kerning',s.kern!==false)}</div>`
   +`<div class="row full" style="flex-wrap:wrap;gap:6px">${FEATS.map(([t,l])=>`<button class="btn sm${has(t)?' pri':''}" data-p41ff="${t}">${l}</button>`).join('')}</div>`
   +`<div class="sec">Paragraph</div>`
   +`<div class="p56row"><button class="btn${al==='start'?' pri':''}" data-p56a="start">⇤ Left</button><button class="btn${al==='middle'?' pri':''}" data-p56a="middle">↔ Center</button><button class="btn${al==='end'?' pri':''}" data-p56a="end">⇥ Right</button></div>`
   +`<div class="row full">${ck('jf','Justify (বক্স থাকলে)',s.jf)}</div>`
   +rng('First-line indent','ind',0,300,1,s.ind||0)+rng('Space after para','ps',0,80,1,s.ps||0)
   +rng('Box width (Area Type)','bw',0,1600,10,s.bw||0,v=>+v?v:'off')+(s.bw>0?rng('Box padding','pd',0,120,1,s.pd||0):'')
   +`<div class="row full"><button class="btn sm" data-p41="fit">📐 বক্স করুন</button> <button class="btn sm" data-p41="off">✖ বক্স বন্ধ</button></div>`
   +`<div class="sec">Change case</div><div class="acts full"><button class="btn" data-tcase="up">AB</button><button class="btn" data-tcase="low">ab</button><button class="btn" data-tcase="title">Ab</button></div>`
   +`<div class="sec">Convert</div><div class="acts full"><button class="btn pri" data-tout="1">⬡ Create Outlines</button></div>`;
  return h;
};
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p56a]');if(!t)return;
  const sels=getSels().filter(x=>x.type==='text'&&!x.tp);if(!sels.length)return;
  e.stopPropagation();sels.forEach(s=>{s.ta=t.dataset.p56a;});
  commit();render();if(ed)place();try{renderProps();}catch(x){}
},true);

document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-p56o]');if(!t||ed)return;
  const sels=getSels().filter(x=>x.type==='text'&&!x.tp);if(!sels.length)return;
  e.stopPropagation();const k=t.dataset.p56o;
  sels.forEach(s=>{const cf=Object.assign({},s.cf||{});const T=String(s.text);
    for(let i=0;i<T.length;i++){if(T[i]==='\n')continue;const o={...(cf[i]||{})};if(k==='nosv')delete o.sv;else o.sv=k;if(Object.keys(o).length)cf[i]=o;else delete cf[i];}
    if(Object.keys(cf).length)s.cf=cf;else delete s.cf;});
  commit();render();try{renderProps();}catch(x){}
},true);

/* ---------- ক্যানভাসে টেক্সট টুল ---------- */
const ptOf=e=>{const r=$('cv').getBoundingClientRect();return {x:(e.clientX-r.left-view.x)/view.z,y:(e.clientY-r.top-view.y)/view.z};};
const snapv=v=>{try{return snap(v);}catch(x){return v;}};
let g=null,prev=null;
const fingers=new Set();
document.addEventListener('pointerdown',e=>{if(e.pointerType==='touch'){fingers.add(e.pointerId);
  /* Phase01 fix: টেক্সট টুলে দ্বিতীয় আঙুল নামলে প্রথম আঙুলের ড্র্যাগ বাতিল + প্রথম আঙুলকে জুম/প্যান-এ যোগ করি */
  if(g&&e.pointerId!==g.pid){try{ptrs.set(g.pid,{x:g.sx,y:g.sy});}catch(x){}g=null;if(prev){prev.remove();prev=null;}}}},true);
['pointerup','pointercancel'].forEach(n=>window.addEventListener(n,e=>fingers.delete(e.pointerId),true)); // window-এ, যাতে নিচের endG-র stopImmediatePropagation-এর আগে চলে
document.addEventListener('pointerdown',e=>{
  const cv=$('cv');if(!cv||!cv.contains(e.target))return;
  if(tool!=='text'||!e.isPrimary||fingers.size>1)return;
  if(e.target.dataset&&(e.target.dataset.h||e.target.dataset.tw||e.target.dataset.lc))return;
  e.stopImmediatePropagation();e.preventDefault();
  if(ed){close();return;}
  const hit=e.target.closest&&e.target.closest('[data-id]');
  if(hit){const sh=byId(+hit.dataset.id);if(sh&&sh.type==='text'&&!sh.lock){open(sh,false);return;}}
  const p=ptOf(e);
  g={x0:p.x,y0:p.y,sx:e.clientX,sy:e.clientY,moved:false,pid:e.pointerId};
},true);
window.addEventListener('pointermove',e=>{
  if(!g||e.pointerId!==g.pid)return;
  e.stopImmediatePropagation();
  if(!g.moved&&Math.hypot(e.clientX-g.sx,e.clientY-g.sy)>10)g.moved=true;
  if(g.moved){
    const p=ptOf(e);const x=Math.min(g.x0,p.x),y=Math.min(g.y0,p.y),w=Math.abs(p.x-g.x0),h=Math.abs(p.y-g.y0),z=view.z;
    if(!prev){prev=document.createElementNS(NS,'rect');prev.setAttribute('fill','#4aa3ff22');prev.setAttribute('stroke','#4aa3ff');prev.setAttribute('pointer-events','none');$('over').appendChild(prev);}
    prev.setAttribute('x',x);prev.setAttribute('y',y);prev.setAttribute('width',w);prev.setAttribute('height',h);prev.setAttribute('stroke-width',1.5/z);prev.setAttribute('stroke-dasharray',`${5/z} ${4/z}`);
  }
},true);
function endG(e){
  if(!g||(e&&e.pointerId!==g.pid))return;
  e&&e.stopImmediatePropagation();
  const gg=g;g=null;if(prev){prev.remove();prev=null;}
  if(e&&e.type==='pointercancel')return;
  const p=ptOf(e);
  const size=Math.max(24,Math.min(cur.tsize||80,Math.round(doc.w/6)));
  let s;
  if(gg.moved&&Math.abs(p.x-gg.x0)>40){
    const x=Math.min(gg.x0,p.x),y=Math.min(gg.y0,p.y),w=Math.abs(p.x-gg.x0),h=Math.abs(p.y-gg.y0);
    const sz=Math.max(12,Math.min(size,Math.round(h>20?h*.6:size)));
    s=base('text',{x:snapv(x),y:snapv(y)+sz*.85,text:'',size:sz,font:cur.font,bw:Math.round(w)});
  }else{
    s=base('text',{x:snapv(gg.x0),y:snapv(gg.y0)+size*.85,text:'',size:size,font:cur.font});
  }
  s.sw=0;s.fillOn=true;s.grad=cur.grad;
  doc.shapes.push(s);
  open(s,true);
}
window.addEventListener('pointerup',endG,true);
window.addEventListener('pointercancel',endG,true);

/* ---------- সিলেক্ট টুলে টেক্সটে ডাবল-ট্যাপ = এডিট ---------- */
let lastTap=null,dn=null;
document.addEventListener('pointerdown',e=>{if(tool==='select'&&$('cv')&&$('cv').contains(e.target))dn={x:e.clientX,y:e.clientY,t:Date.now(),el:e.target};},true);
window.addEventListener('pointerup',e=>{
  if(!dn||tool!=='select'){dn=null;return;}
  const d=dn;dn=null;
  if(Math.hypot(e.clientX-d.x,e.clientY-d.y)>10||Date.now()-d.t>350)return;
  const hit=d.el.closest&&d.el.closest('[data-id]');if(!hit)return;
  const sh=byId(+hit.dataset.id);if(!sh||sh.type!=='text'||sh.lock)return;
  const now=Date.now();
  if(lastTap&&lastTap.id===sh.id&&now-lastTap.t<450){lastTap=null;open(sh,false);}
  else lastTap={id:sh.id,t:now};
},false);

/* পুরনো ফাংশনও নতুন টুলে যাক */
window.textDown=function(p,t){
  const gg=t&&t.closest&&t.closest('[data-id]');
  if(gg){const sh=byId(+gg.dataset.id);if(sh&&sh.type==='text'){open(sh,false);return;}}
};
/* সিলেক্ট/অন্য টুলে ক্যানভাসে ট্যাপ = এডিট শেষ */
let od=null;
document.addEventListener('pointerdown',e=>{if(ed&&$('cv')&&$('cv').contains(e.target)&&tool!=='text')od={x:e.clientX,y:e.clientY,t:Date.now()};},true);
window.addEventListener('pointerup',e=>{if(!od)return;const d=od;od=null;if(ed&&Math.hypot(e.clientX-d.x,e.clientY-d.y)<10&&Date.now()-d.t<500)close();},false);
})();

;
/* ==== pro57.js ==== */
/* pro57: Character / Paragraph Styles — সেভ, প্রয়োগ, আপডেট, নাম বদল, মুছা (doc.tstyles, প্রজেক্টের সাথে সেভ হয়) */
(function(){
const $=id=>document.getElementById(id);
const CK=['font','size','lh','fw','fi','ul','st','sc','ls','bs','fill','kern','ff','hs','vs'];
const PK=['ta','jf','ind','ps','pd'];
const esc=t=>String(t).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
function styles(){
  if(!Array.isArray(doc.tstyles)){
    doc.tstyles=[
      {id:1,k:'c',name:'Heading',p:{size:96,fw:'bold',ls:0,lh:1.1}},
      {id:2,k:'c',name:'Body',p:{size:40,fw:'normal',ls:0,lh:1.5}},
      {id:3,k:'c',name:'Caption',p:{size:26,fw:'normal',fi:true,ls:1}},
      {id:4,k:'p',name:'Left',p:{ta:'start',jf:false}},
      {id:5,k:'p',name:'Center',p:{ta:'middle',jf:false}},
      {id:6,k:'p',name:'Justify (বক্সে)',p:{ta:'start',jf:true,ps:12}}];
  }
  return doc.tstyles;
}
const nextId=()=>styles().reduce((m,x)=>Math.max(m,x.id||0),0)+1;
const textSel=()=>getSels().filter(s=>s.type==='text'&&!s.tp);
function capture(s,keys){const p={};keys.forEach(k=>{if(s[k]!==undefined&&s[k]!==null)p[k]=s[k];});return p;}
function chipStyle(x){
  const p=x.p||{};let c='';
  if(x.k==='c'){if(p.font)c+=`font-family:'${p.font}',sans-serif;`;if(p.fw&&p.fw!=='normal')c+=`font-weight:${p.fw};`;if(p.fi)c+=`font-style:italic;`;if(p.ul)c+=`text-decoration:underline;`;if(/^#[0-9a-f]{6}$/i.test(p.fill||''))c+=`color:${p.fill};`;}
  return c;
}
function section(){
  const L=styles();
  const grp=(k,title)=>{
    const rows=L.filter(x=>x.k===k).map(x=>`<div class="p56row" style="flex-wrap:nowrap"><button class="btn" style="flex:1;text-align:left;overflow:hidden;white-space:nowrap;text-overflow:ellipsis;${chipStyle(x)}" data-ts="apply" data-id="${x.id}">${esc(x.name)}</button><button class="btn" data-ts="upd" data-id="${x.id}" title="এই লেখা থেকে আপডেট">🔄</button><button class="btn" data-ts="ren" data-id="${x.id}" title="নাম বদল">✎</button><button class="btn" data-ts="del" data-id="${x.id}" title="মুছুন">🗑</button></div>`).join('')||'<div class="p56hint">এখনো কিছু নেই</div>';
    return `<div class="p56hint" style="font-weight:600;margin-top:8px">${title}</div>${rows}<div class="p56row"><button class="btn" data-ts="new" data-k="${k}">＋ এই লেখা থেকে ${k==='c'?'Character':'Paragraph'} Style সেভ</button></div>`;
  };
  return `<div class="sec">Styles</div><div class="p56hint">স্টাইলে চাপলে সিলেক্ট করা লেখায় বসে। এডিটের সময় অক্ষর বাছা থাকলে শুধু ওই অংশে (রং, B, I, U, সাইজ) বসে।</div>`+grp('c','Character Styles')+grp('p','Paragraph Styles');
}
const prev=window.typoUI;
window.typoUI=function(s){
  const h=prev(s);if(s.tp)return h;
  const m='<div class="sec">Character</div>',i=h.indexOf(m);
  return i<0?h+section():h.slice(0,i)+section()+h.slice(i);
};
function applyStyle(x){
  const p=x.p||{},sh=textSel();if(!sh.length)return toast('আগে একটা লেখা সিলেক্ট করুন');
  const editing=window.__txing&&window.__txApplyFmt;
  if(editing&&x.k==='c'&&window.__txHasRange()){
    const o={};['fill','fw','fi','ul','size'].forEach(k=>{if(p[k]!==undefined)o[k]=p[k];});
    window.__txApplyFmt(o);try{commit();}catch(e){}return;
  }
  sh.forEach(s=>{
    const keys=x.k==='c'?CK:PK;
    keys.forEach(k=>{if(p[k]!==undefined)s[k]=p[k];});
    if(x.k==='c'){if(p.fill)s.fillOn=true,s.grad=false;if(s.cf){const cf={};Object.keys(s.cf).forEach(i=>{const o={...s.cf[i]};['fill','fw','fi','ul','size','font'].forEach(k=>{if(p[k]!==undefined)delete o[k];});if(Object.keys(o).length)cf[i]=o;});if(Object.keys(cf).length)s.cf=cf;else delete s.cf;}}
    if(p.size)cur.tsize=p.size;
  });
  commit();render();if(window.__txing&&window.__txRefresh)window.__txRefresh();try{renderProps();}catch(e){}
}
function nameSheet(title,val,ok){
  const sh=$('sheet'),md=$('modal');if(!sh||!md)return;
  sh.innerHTML=`<div class="txset"><h3 style="margin:0">${esc(title)}</h3><input id="ts-name" type="text" value="${esc(val)}" style="width:100%;margin-top:10px;height:44px;background:#12121f;color:#fff;border:1px solid #555;border-radius:10px;padding:0 10px;font-size:16px"><div class="rw" style="display:flex;gap:6px;margin-top:12px"><button class="btn pri" id="ts-ok" style="flex:1;min-height:44px">ঠিক আছে</button><button class="btn" id="ts-no" style="flex:1;min-height:44px">বাতিল</button></div></div>`;
  md.classList.add('show');const inp=$('ts-name');setTimeout(()=>{try{inp.focus();inp.select();}catch(e){}},50);
  const done=v=>{md.classList.remove('show');if(v!=null){const t=String(v).trim().slice(0,40);if(t)ok(t);}};
  $('ts-ok').onclick=()=>done(inp.value);$('ts-no').onclick=()=>done(null);
  inp.onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();done(inp.value);}};
}
document.addEventListener('pointerdown',e=>{if(window.__txing&&e.target.closest&&e.target.closest('[data-ts]'))e.preventDefault();},true);
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-ts]');if(!t)return;
  e.stopPropagation();e.preventDefault();
  const L=styles(),id=+t.dataset.id,x=L.find(v=>v.id===id),act=t.dataset.ts;
  if(act==='apply'&&x)applyStyle(x);
  else if(act==='new'){
    const k=t.dataset.k,sh=textSel()[0];if(!sh)return toast('আগে একটা লেখা সিলেক্ট করুন');
    const n=L.filter(v=>v.k===k).length+1;
    nameSheet((k==='c'?'Character':'Paragraph')+' Style-এর নাম',(k==='c'?'Character ':'Paragraph ')+n,name=>{
      L.push({id:nextId(),k,name,p:capture(sh,k==='c'?CK:PK)});commit();try{renderProps();}catch(e){}toast('স্টাইল সেভ হয়েছে');});
  }
  else if(act==='upd'&&x){const sh=textSel()[0];if(!sh)return toast('আগে একটা লেখা সিলেক্ট করুন');x.p=capture(sh,x.k==='c'?CK:PK);commit();try{renderProps();}catch(e){}toast('"'+x.name+'" আপডেট হয়েছে');}
  else if(act==='ren'&&x)nameSheet('নতুন নাম',x.name,name=>{x.name=name;commit();try{renderProps();}catch(e){}});
  else if(act==='del'&&x){doc.tstyles=L.filter(v=>v!==x);commit();try{renderProps();}catch(e){}toast('মুছে গেছে');}
},true);
})();

;
/* ==== pro58.js ==== */
/* pro58: Free Transform — Distort / Perspective (৪ কোণা টেনে আকার বিকৃত করা) */
(function(){
const $=id=>document.getElementById(id);
const NS='http://www.w3.org/2000/svg';
const OK=['rect','ellipse','poly','line','path'];
const BLUE='#3ea6f0';
let ft=null; // {orig:[clones], box, q0, q, mode, drag}
const cl=o=>JSON.parse(JSON.stringify(o));

/* ---- projective map: unit square -> quad (tl,tr,br,bl) ---- */
function coef(q){
  const [x0,y0]=q[0],[x1,y1]=q[1],[x2,y2]=q[2],[x3,y3]=q[3];
  const sx=x0-x1+x2-x3,sy=y0-y1+y2-y3;
  if(Math.abs(sx)<1e-9&&Math.abs(sy)<1e-9)return {a:x1-x0,b:x2-x1,c:x0,d:y1-y0,e:y2-y1,f:y0,g:0,h:0};
  const dx1=x1-x2,dx2=x3-x2,dy1=y1-y2,dy2=y3-y2,del=dx1*dy2-dx2*dy1;
  const g=(sx*dy2-dx2*sy)/del,h=(dx1*sy-sx*dy1)/del;
  return {a:x1-x0+g*x1,b:x3-x0+h*x3,c:x0,d:y1-y0+g*y1,e:y3-y0+h*y3,f:y0,g,h};
}
function mapper(box,q){
  const k=coef(q);
  return (x,y)=>{
    const u=box.w?(x-box.x)/box.w:0,v=box.h?(y-box.y)/box.h:0,w=k.g*u+k.h*v+1;
    return [(k.a*u+k.b*v+k.c)/w,(k.d*u+k.e*v+k.f)/w];
  };
}
window.__ftMapper=mapper;

/* ---- bezier subdivision ---- */
const lerp=(a,b,t)=>[a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t];
function split(P,t){
  const a=lerp(P[0],P[1],t),b=lerp(P[1],P[2],t),c=lerp(P[2],P[3],t),d=lerp(a,b,t),e=lerp(b,c,t),f=lerp(d,e,t);
  return [[P[0],a,d,f],[f,e,c,P[3]]];
}
function pieces(P,n){ // n=4
  if(n<=1)return [P];
  const [l,r]=split(P,.5);const h=n/2;
  return pieces(l,h).concat(pieces(r,h));
}
const same=(x1,y1,x2,y2)=>Math.abs(x1-x2)<1e-9&&Math.abs(y1-y2)<1e-9;
function warpNodes(nodes,closed,M){
  const n=nodes.length;if(!n)return nodes;
  const segs=closed?n:n-1;
  const r=[Object.assign({},nodes[0])];
  for(let i=0;i<segs;i++){
    const a=nodes[i],b=nodes[(i+1)%n];
    const P=[[a.x,a.y],[a.ox,a.oy],[b.ix,b.iy],[b.x,b.y]];
    const straight=same(a.x,a.y,a.ox,a.oy)&&same(b.x,b.y,b.ix,b.iy);
    const pc=pieces(P,straight?1:4);
    r[r.length-1].ox=pc[0][1][0];r[r.length-1].oy=pc[0][1][1];
    for(let k=0;k<pc.length-1;k++){
      r.push({x:pc[k][3][0],y:pc[k][3][1],ix:pc[k][2][0],iy:pc[k][2][1],ox:pc[k+1][1][0],oy:pc[k+1][1][1],smooth:false});
    }
    const last=pc[pc.length-1];
    if(closed&&i===segs-1){r[0].ix=last[2][0];r[0].iy=last[2][1];}
    else r.push(Object.assign({},b,{ix:last[2][0],iy:last[2][1]}));
  }
  r.forEach(p=>{
    [p.x,p.y]=M(p.x,p.y);[p.ix,p.iy]=M(p.ix,p.iy);[p.ox,p.oy]=M(p.ox,p.oy);
  });
  return r;
}
function warpShape(o,M){
  const s=cl(o);
  if(s.type!=='path')toPath(s);
  s.nodes=warpNodes(s.nodes,s.closed!==false,M);
  if(s.cp){
    s.cp.nodes=warpNodes(s.cp.nodes,s.cp.closed!==false,M);
    (s.cp.more||[]).forEach(m=>{m.nodes=warpNodes(m.nodes,m.closed!==false,M);});
  }
  return s;
}
window.__ftWarp=warpShape;

/* ---- state ---- */
function put(list){
  list.forEach(s=>{const i=doc.shapes.findIndex(x=>x.id===s.id);if(i>=0)doc.shapes[i]=s;});
}
function preview(){
  const M=mapper(ft.box,ft.q);
  put(ft.orig.map(o=>warpShape(o,M)));
  render();
}
function start(){
  const sels=getSels().filter(s=>s&&s.vis);
  if(!sels.length){toast('আগে একটা অবজেক্ট সিলেক্ট করুন');return;}
  if(sels.some(s=>!OK.includes(s.type))){toast('টেক্সট/ছবি/সিম্বলে Free Transform চলে না — আগে Create Outline করুন');return;}
  if(sels.some(s=>s.lock)){toast('লক করা অবজেক্ট');return;}
  const box=unionBox(sels);if(!box||box.w<1||box.h<1){toast('অবজেক্ট খুব ছোট');return;}
  const pop=$('more-pop');if(pop)pop.classList.remove('show');
  const q=[[box.x,box.y],[box.x+box.w,box.y],[box.x+box.w,box.y+box.h],[box.x,box.y+box.h]];
  ft={orig:sels.map(cl),box:{x:box.x,y:box.y,w:box.w,h:box.h},q0:cl(q),q:cl(q),mode:'distort',drag:-1};
  document.body.classList.add('ftmode');
  bar();render();
}
function end(apply){
  if(!ft)return;
  const f=ft;ft=null;
  if(apply&&JSON.stringify(f.q)!==JSON.stringify(f.q0)){
    commit();
  }else{
    put(f.orig.map(cl));
  }
  const b=$('ft-bar');if(b)b.remove();
  document.body.classList.remove('ftmode');
  fullRender();
}
window.__ftEnd=end;
window.__ftActive=()=>!!ft;
window.__ftState=()=>ft;
window.__ftStart=start;

/* ---- floating mini bar ---- */
function bar(){
  let b=$('ft-bar');if(b)b.remove();
  b=document.createElement('div');b.id='ft-bar';
  b.style.cssText='position:fixed;left:50%;transform:translateX(-50%);bottom:84px;z-index:60;display:flex;gap:6px;background:#1c1c24;border:1px solid #3a3a48;border-radius:20px;padding:6px 8px;box-shadow:0 4px 14px #0008;font:13px sans-serif';
  const mk=(t,act,on,col)=>`<button data-ft="${act}" style="border:0;border-radius:14px;padding:7px 11px;font:inherit;color:#fff;background:${on?BLUE:(col||'#33333f')}">${t}</button>`;
  b.innerHTML=mk('Distort','distort',ft.mode==='distort')+mk('Perspective','persp',ft.mode==='persp')+mk('↺','reset',false)+mk('✓','ok',false,'#2e9e5b')+mk('✕','no',false,'#c0392b');
  document.body.appendChild(b);
}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-ft]');if(!t||!ft)return;
  e.preventDefault();e.stopPropagation();
  const a=t.dataset.ft;
  if(a==='ok')end(true);else if(a==='no')end(false);
  else if(a==='reset'){ft.q=cl(ft.q0);preview();}
  else{ft.mode=a==='persp'?'persp':'distort';bar();}
},true);

/* ---- overlay ---- */
const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  if(!ft)return;
  const over=$('over');if(!over)return;
  const z=view.z,q=ft.q;
  let h=`<polygon points="${q.map(p=>p[0]+','+p[1]).join(' ')}" fill="none" stroke="${BLUE}" stroke-width="${1.5/z}" pointer-events="none"/>`;
  // গ্রিড লাইন (৩x৩) — আকার বোঝার জন্য
  const M=mapper(ft.box,q);
  for(let i=1;i<3;i++){
    const t=i/3,a=M(ft.box.x+ft.box.w*t,ft.box.y),b=M(ft.box.x+ft.box.w*t,ft.box.y+ft.box.h);
    const c=M(ft.box.x,ft.box.y+ft.box.h*t),d=M(ft.box.x+ft.box.w,ft.box.y+ft.box.h*t);
    h+=`<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="${BLUE}" stroke-opacity=".45" stroke-width="${1/z}" stroke-dasharray="${4/z} ${3/z}" pointer-events="none"/>`;
    h+=`<line x1="${c[0]}" y1="${c[1]}" x2="${d[0]}" y2="${d[1]}" stroke="${BLUE}" stroke-opacity=".45" stroke-width="${1/z}" stroke-dasharray="${4/z} ${3/z}" pointer-events="none"/>`;
  }
  q.forEach((p,i)=>{h+=`<circle data-ftc="${i}" cx="${p[0]}" cy="${p[1]}" r="${9/z}" fill="#fff" stroke="${BLUE}" stroke-width="${2/z}"/>`;});
  over.innerHTML=h;
};

/* ---- dragging ---- */
const ptOf=e=>{const r=$('cv').getBoundingClientRect();return {x:(e.clientX-r.left-view.x)/view.z,y:(e.clientY-r.top-view.y)/view.z};};
const PAIR=[1,0,3,2]; // একই অনুভূমিক ধারের জোড়া কোণ
function onDown(e){
  if(!ft)return;
  if(e.target.closest&&e.target.closest('#ft-bar'))return;
  const cv=$('cv');if(!cv||!cv.contains(e.target)&&e.target!==cv)return;
  e.stopImmediatePropagation();e.preventDefault();
  const p=ptOf(e),R=26/view.z;let best=-1,bd=1e9;
  ft.q.forEach((c,i)=>{const d=Math.hypot(c[0]-p.x,c[1]-p.y);if(d<bd){bd=d;best=i;}});
  if(bd<=R){ft.drag=best;ft.last=p;ft.pid=e.pointerId;}
}
function onMove(e){
  if(!ft||ft.drag<0||e.pointerId!==ft.pid)return;
  e.stopImmediatePropagation();e.preventDefault();
  const p=ptOf(e),dx=p.x-ft.last.x,dy=p.y-ft.last.y;ft.last=p;
  const i=ft.drag,q=ft.q;
  if(ft.mode==='persp'){
    const j=PAIR[i];
    q[i][0]+=dx;q[j][0]-=dx; // সমান্তরাল ভাবে উল্টো দিকে — ট্র্যাপিজয়েড
    q[i][1]+=dy;q[j][1]+=dy; // ওপরের/নিচের ধার একসাথে ওঠানামা
  }else{q[i][0]+=dx;q[i][1]+=dy;}
  preview();
}
function onUp(e){
  if(!ft||ft.drag<0||e.pointerId!==ft.pid)return;
  e.stopImmediatePropagation();ft.drag=-1;
}
['pointerdown'].forEach(t=>window.addEventListener(t,onDown,true));
window.addEventListener('pointermove',onMove,true);
window.addEventListener('pointerup',onUp,true);
window.addEventListener('pointercancel',onUp,true);

/* অন্য টুলে গেলে বাতিল */
const st=window.setTool;
if(st)window.setTool=function(){if(ft)end(false);return st.apply(this,arguments);};

/* ---- entry button ---- */
function addBtn(){
  const pop=$('more-pop'),b=document.createElement('button');
  b.className='btn sm';b.id='sb-ft';b.textContent='⬡ Free Transform';
  b.addEventListener('click',start);(pop||$('selbar')).appendChild(b);
}
addBtn();
})();

;
/* ==== pro59.js ==== */
/* pro59: Knife — টেনে সোজা লাইন আঁকলে shape দুই (বা বেশি) টুকরো হয় */
(function(){
const RED='#ef5350';
TOOLINFO.knife=['Knife','টেনে একটা সোজা লাইন আঁকুন — লাইনের ওপরের shape কেটে ভাগ হবে (সিলেক্ট থাকলে শুধু সেগুলো)'];
ICONS.knife='<path d="M4 20L16 4l4 3L9 20z"/><path d="M13 9l3 2"/>';
const grp=id=>GROUPS.find(g=>g[0]===id);
grp('pen')[2].push('knife');
if(typeof NOBOX_TOOLS!=='undefined'&&!NOBOX_TOOLS.includes('knife'))NOBOX_TOOLS.push('knife');
const OKT=['rect','ellipse','poly','line','path'];
const EPS=1e-7;

const side=(A,B,p)=>(B[0]-A[0])*(p[1]-A[1])-(B[1]-A[1])*(p[0]-A[0]);
const near=(p,q)=>Math.abs(p[0]-q[0])<1e-6&&Math.abs(p[1]-q[1])<1e-6;
function dedupe(r){
  const o=[];r.forEach(p=>{if(!o.length||!near(o[o.length-1],p))o.push(p);});
  while(o.length>1&&near(o[0],o[o.length-1]))o.pop();
  return o;
}
function clipHalf(poly,A,B,sg){
  const out=[],n=poly.length;
  for(let i=0;i<n;i++){
    const c=poly[i],p=poly[(i+n-1)%n],dc=sg*side(A,B,c),dp=sg*side(A,B,p);
    const inter=()=>{const t=dp/(dp-dc);return [p[0]+(c[0]-p[0])*t,p[1]+(c[1]-p[1])*t];};
    if(dc>=0){if(dp<0)out.push(inter());out.push(c);}
    else if(dp>0)out.push(inter());
  }
  return dedupe(out);
}
function inside(poly,x,y){
  let c=false;
  for(let i=0,j=poly.length-1;i<poly.length;j=i++){
    const xi=poly[i][0],yi=poly[i][1],xj=poly[j][0],yj=poly[j][1];
    if((yi>y)!==(yj>y)&&x<(xj-xi)*(y-yi)/(yj-yi)+xi)c=!c;
  }
  return c;
}
const area=r=>{let a=0;for(let i=0;i<r.length;i++){const p=r[i],q=r[(i+1)%r.length];a+=p[0]*q[1]-q[0]*p[1];}return a/2;};
// একটা অর্ধ-তল থেকে পাওয়া রিং-কে "ব্রিজ" ধার ধরে আলাদা আলাদা বন্ধ পলিগনে ভাঙা
function splitBridges(ring,orig,A,B){
  const n=ring.length;if(n<3)return [];
  const onL=p=>Math.abs(side(A,B,p))/Math.hypot(B[0]-A[0],B[1]-A[1])<1e-5;
  const bridge=[];
  for(let i=0;i<n;i++){
    const p=ring[i],q=ring[(i+1)%n];
    bridge[i]=onL(p)&&onL(q)&&!inside(orig,(p[0]+q[0])/2,(p[1]+q[1])/2);
  }
  const first=bridge.indexOf(true);
  if(first<0)return [ring];
  const res=[];let cur=[];
  for(let k=1;k<=n;k++){
    const i=(first+k)%n;cur.push(ring[i]);
    if(bridge[i]){if(cur.length>=3)res.push(cur);cur=[];}
  }
  if(cur.length>=3)res.push(cur);
  return res;
}
function cutClosed(pts,A,B){
  const P=clipHalf(pts,A,B,1),N=clipHalf(pts,A,B,-1);
  const out=[];
  [P,N].forEach(r=>{splitBridges(r,pts,A,B).forEach(q=>{if(Math.abs(area(q))>0.5)out.push(q);});});
  return out;
}
function cutOpen(pts,A,B){
  const chains=[];let cur=[pts[0]];
  for(let i=1;i<pts.length;i++){
    const p=pts[i-1],q=pts[i],dp=side(A,B,p),dq=side(A,B,q);
    if((dp<0&&dq>0)||(dp>0&&dq<0)){
      const t=dp/(dp-dq),x=[p[0]+(q[0]-p[0])*t,p[1]+(q[1]-p[1])*t];
      // লাইন A–B এর সীমার বাইরে ছেদ হলেও সোজা লাইনটি অসীম ধরা হয়
      cur.push(x);chains.push(cur);cur=[x];
    }
    cur.push(q);
  }
  chains.push(cur);
  return chains.filter(c=>c.length>=2);
}
function cutShape(s,A,B){
  const c=cloneShape(s);
  if(c.type!=='path')toPath(c);
  if(!c.nodes||c.nodes.length<2)return null;
  if((c.more&&c.more.length)||c.cp||c.om)return 'skip';
  const closed=c.closed!==false&&c.type!=='line';
  const pts=flatNodes(c.nodes,closed);
  if(pts.length<2)return null;
  const parts=closed?cutClosed(pts,A,B):cutOpen(pts,A,B);
  if(parts.length<2)return null;
  return parts.map((q,i)=>{
    const n=cloneShape(c);n.nodes=q.map(p=>mkNode(p[0],p[1]));n.closed=closed;
    if(!closed)n.fillOn=false;
    n.id=doc.next++;n.name=(s.name||'Shape')+' '+(i+1);delete n.more;
    return n;
  });
}
const cloneShape=o=>JSON.parse(JSON.stringify(o));
window.__knifeCut=function(A,B){
  let list=getSels().filter(s=>s&&s.vis&&!s.lock);
  if(!list.length)list=doc.shapes.filter(s=>s.vis&&!s.lock);
  list=list.filter(s=>OKT.includes(s.type));
  let skipped=false,cutN=0;const newSel=[];
  list.forEach(s=>{
    const b=bboxOf(s);if(!b)return;
    // দ্রুত বাদ: bbox লাইনের এক পাশে হলে কাটার দরকার নেই
    const cs=[[b.x,b.y],[b.x+b.w,b.y],[b.x+b.w,b.y+b.h],[b.x,b.y+b.h]].map(p=>side(A,B,p));
    if(cs.every(v=>v>0)||cs.every(v=>v<0))return;
    const r=cutShape(s,A,B);
    if(r==='skip'){skipped=true;return;}
    if(!r)return;
    const i=doc.shapes.findIndex(x=>x.id===s.id);
    if(i<0)return;
    if(s.gid)r.forEach(n=>n.gid=s.gid);
    doc.shapes.splice(i,1,...r);
    cutN++;r.forEach(n=>newSel.push(n.id));
  });
  return {cutN,newSel,skipped};
};

NEWT.knife=(e,p)=>{
  action={type:'knife',a:[p.x,p.y],b:[p.x,p.y],
    cm:(a,q)=>{a.b=[q.x,q.y];renderOverlay();},
    cu:a=>{
      const len=Math.hypot(a.b[0]-a.a[0],a.b[1]-a.a[1])*view.z;
      if(len<12){return;}
      // লাইনকে দুই দিকে অনেক বাড়ালে সমতল ধরা হবে না; আমরা অসীম সোজা লাইনে কাটি, তবে টানা অংশ ছাড়িয়ে গেলে নয়
      const r=window.__knifeCut(extend(a.a,a.b,-1),extend(a.a,a.b,1));
      if(r.cutN){setSel([]);commit();fullRender();toast(r.cutN+'টি shape কাটা হয়েছে',1800);}
      else toast(r.skipped?'কম্পাউন্ড/মাস্ক করা shape কাটা যায় না':'লাইনটি কোনো shape-এর ভেতর দিয়ে যায়নি',2200);
    },
    cr:()=>{}};
  renderOverlay();
};
function extend(A,B,dir){ // লাইনের মাত্র সামান্য বাড়ানো প্রান্ত (সীমাবদ্ধ কাটার বদলে লাইন-ক্লিপ)
  return dir<0?A:B;
}
/* সীমিত সেগমেন্টে কাটা: অসীম লাইনের বদলে টানা অংশ-ই কাজে লাগানো হয় না — Illustrator-এর মতো ওপর-নিচ সম্পূর্ণ লাইন কাটে */

const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  if(!(action&&action.type==='knife'))return;
  const over=document.getElementById('over');if(!over)return;
  const z=view.z,a=action.a,b=action.b;
  over.insertAdjacentHTML('beforeend',`<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="${RED}" stroke-width="${2/z}" stroke-dasharray="${6/z} ${4/z}" pointer-events="none"/><circle cx="${a[0]}" cy="${a[1]}" r="${4/z}" fill="${RED}" pointer-events="none"/>`);
};
})();

;
/* ==== pro60.js ==== */
/* pro60: আসল Vector PDF — পাথ/রং/গ্র্যাডিয়েন্ট/স্ট্রোক ভেক্টর; টেক্সট, ইফেক্ট, ছবি ইত্যাদি shape-by-shape ছবি (raster) হয়ে বসে */
(function(){
const enc=new TextEncoder();
const n3=v=>{v=Math.round(v*1000)/1000;return String(Object.is(v,-0)?0:v);};

/* ---- রং ---- */
let _cc=null;
function rgb(c){
  if(!_cc)_cc=document.createElement('canvas').getContext('2d');
  _cc.fillStyle='#000000';_cc.fillStyle=String(c||'#000000');
  const v=_cc.fillStyle;
  if(v[0]==='#')return [parseInt(v.slice(1,3),16)/255,parseInt(v.slice(3,5),16)/255,parseInt(v.slice(5,7),16)/255,1];
  const m=v.match(/[\d.]+/g)||[0,0,0];
  return [m[0]/255,m[1]/255,m[2]/255,m[3]!=null?+m[3]:1];
}
const col3=c=>c.slice(0,3).map(n3).join(' ');

/* ---- SVG path d → PDF অপারেটর ---- */
function pdfPath(d){
  const t=d.match(/[MCZ]|-?\d*\.?\d+(?:e-?\d+)?/gi);if(!t)return null;
  let o='',i=0,cmd='';
  const nx=()=>n3(+t[i++]);
  while(i<t.length){
    const k=t[i];
    if(/[MCZ]/i.test(k)){cmd=k.toUpperCase();i++;if(cmd==='Z'){o+='h\n';continue;}}
    else if(!cmd)return null;
    if(cmd==='M'){o+=nx()+' '+nx()+' m\n';cmd='L';}
    else if(cmd==='L'){o+=nx()+' '+nx()+' l\n';}
    else if(cmd==='C'){o+=nx()+' '+nx()+' '+nx()+' '+nx()+' '+nx()+' '+nx()+' c\n';}
    else return null;
  }
  return o;
}

/* ---- একটি shape ভেক্টর করা যায় কি? ---- */
const VT=['rect','ellipse','poly','line','path'];
function vectorOK(s){
  if(!VT.includes(s.type))return false;
  if((s.ap&&s.ap.length)||s.om||(s.er&&s.er.length)||s.cr||s.tp||s.shOn||s.bl>0||(s.bm&&s.bm!=='normal')||s.vw||s.pb)return false;
  if(s.pat&&s.pat.t&&s.fillOn&&!s.grad)return false;
  const fo=s.fillOn&&s.type!=='line',so=s.sw>0;
  if(fo&&!s.grad&&rgb(s.fill)[3]<1)return false;
  if(so&&rgb(s.stroke)[3]<1)return false;
  if(s.op<1&&fo&&so)return false; // গ্রুপ-অপাসিটি ভেক্টরে ঠিক হয় না
  if(fo&&s.grad&&s.gs){
    const st=s.gs.stops||[];if(st.length<2||st.some(t=>t.a!=null&&t.a<1||rgb(t.c)[3]<1))return false;
  }
  return true;
}

/* ---- PDF বিল্ডার ---- */
function Builder(){
  const objs=[null]; // 1-based
  const add=b=>{objs.push(b);return objs.length-1;};
  const reserve=()=>{objs.push(null);return objs.length-1;};
  const set=(id,b)=>{objs[id]=b;};
  return {add,reserve,set,objs};
}
async function deflate(u8){
  const cs=new CompressionStream('deflate'),w=cs.writable.getWriter();
  w.write(u8);w.close();
  const r=await new Response(cs.readable).arrayBuffer();return new Uint8Array(r);
}
const cat=arr=>{let n=0;arr.forEach(a=>n+=a.length);const o=new Uint8Array(n);let p=0;arr.forEach(a=>{o.set(a,p);p+=a.length;});return o;};
const strm=(dict,data)=>cat([enc.encode(`<< ${dict} /Length ${data.length} >>\nstream\n`),data,enc.encode('\nendstream')]);

/* ---- গ্র্যাডিয়েন্ট শেডিং ---- */
function shading(B,s){
  const g=s.gs;
  let stops;
  if(!g)stops=[{o:0,c:s.fill},{o:1,c:s.fill2}];
  else stops=g.stops.slice().sort((p,q)=>p.o-q.o);
  stops=stops.map(t=>({o:Math.min(1,Math.max(0,t.o)),c:rgb(t.c)}));
  if(stops[0].o>0)stops.unshift({o:0,c:stops[0].c});
  if(stops[stops.length-1].o<1)stops.push({o:1,c:stops[stops.length-1].c});
  const fns=[],bounds=[],enc2=[];
  for(let i=0;i<stops.length-1;i++){
    fns.push(B.add(`<< /FunctionType 2 /Domain [0 1] /C0 [${col3(stops[i].c)}] /C1 [${col3(stops[i+1].c)}] /N 1 >>`));
    if(i>0)bounds.push(n3(stops[i].o));enc2.push('0 1');
  }
  const fn=fns.length===1?fns[0]:B.add(`<< /FunctionType 3 /Domain [0 1] /Functions [${fns.map(f=>f+' 0 R').join(' ')}] /Bounds [${bounds.join(' ')}] /Encode [${enc2.join(' ')}] >>`);
  if(g&&g.t==='radial')return B.add(`<< /ShadingType 3 /ColorSpace /DeviceRGB /Coords [.5 .5 0 .5 .5 .5] /Function ${fn} 0 R /Extend [true true] >>`);
  let c;
  if(!g)c=[0,0,1,1];
  else{const r=(g.a||0)*Math.PI/180,dx=Math.cos(r)/2,dy=Math.sin(r)/2;c=[.5-dx,.5-dy,.5+dx,.5+dy];}
  return B.add(`<< /ShadingType 2 /ColorSpace /DeviceRGB /Coords [${c.map(n3).join(' ')}] /Function ${fn} 0 R /Extend [true true] >>`);
}

function geomBox(s){ // fill-bbox (স্ট্রোক ছাড়া) — গ্র্যাডিয়েন্টের জন্য
  const subs=[s.nodes].concat((s.more||[]).map(m=>m.nodes));
  let x1=1e18,y1=1e18,x2=-1e18,y2=-1e18;
  subs.forEach((nodes,i)=>{
    if(!nodes||!nodes.length)return;
    const closed=i===0?s.closed!==false:true;
    flatNodes(nodes,closed).forEach(p=>{x1=Math.min(x1,p[0]);y1=Math.min(y1,p[1]);x2=Math.max(x2,p[0]);y2=Math.max(y2,p[1]);});
  });
  return {x:x1,y:y1,w:x2-x1,h:y2-y1};
}

/* ---- একটি shape-এর ভেক্টর কনটেন্ট ---- */
function vectorOps(s,ctx){
  const c=JSON.parse(JSON.stringify(s)),m=c.m;delete c.m;
  if(c.type!=='path')toPath(c);
  const d=pathD(c),P=pdfPath(d);
  if(!P)return null;
  const eo=c.more&&c.more.length;
  const fo=s.fillOn&&s.type!=='line',so=s.sw>0;
  let o='q\n';
  if(s.cp){const cp=pdfPath(pathD(s.cp));if(!cp)return null;o+=cp+(s.cp.more&&s.cp.more.length?'W* n\n':'W n\n');}
  if(m)o+=m.map(n3).join(' ')+' cm\n';
  if(s.op<1){o+=`/${ctx.gs(s.op)} gs\n`;}
  if(fo&&s.grad){
    const b=geomBox(c);if(!(b.w>0&&b.h>0)){o+='Q\n';return o==='q\nQ\n'?'':o;}
    const sh=ctx.sh(s);
    o+='q\n'+P+(eo?'W* n\n':'W n\n')+`${n3(b.w)} 0 0 ${n3(b.h)} ${n3(b.x)} ${n3(b.y)} cm\n/${sh} sh\nQ\n`;
  }
  if((fo&&!s.grad)||so){
    if(fo&&!s.grad)o+=col3(rgb(s.fill))+' rg\n';
    if(so){
      const sw=Math.max(s.sw,1),dot=s.dash==='dot',cap=dot?'round':(s.cap||'round'),jn=s.join||'round';
      o+=col3(rgb(s.stroke))+' RG\n'+n3(s.sw)+' w\n';
      o+=({butt:0,round:1,square:2})[cap]+' J\n'+({miter:0,round:1,bevel:2})[jn]+' j\n4 M\n';
      if(s.dash==='dash')o+=`[${n3(sw*3)} ${n3(sw*2)}] 0 d\n`;else if(dot)o+=`[0.01 ${n3(sw*2)}] 0 d\n`;
    }
    o+=P+((fo&&!s.grad&&so)?(eo?'B*':'B'):(fo&&!s.grad)?(eo?'f*':'f'):'S')+'\n';
  }
  return o+'Q\n';
}

/* ---- raster ফলব্যাক (এক shape = এক ছবি) ---- */
async function rasterShape(s,B,ctx){
  let b=null;try{b=bboxOf(s);}catch(e){}
  if(!b)b={x:doc.ax,y:doc.ay,w:doc.w,h:doc.h}; // DOM-এ নেই (অন্য পেজ) — পুরো আর্টবোর্ড
  if(!(b.w>0||b.h>0))return '';
  const pad=6+(s.sw||0)+(s.bl>0?s.bl*3:0)+(s.shOn?100:0);
  let x1=Math.max(b.x-pad,doc.ax),y1=Math.max(b.y-pad,doc.ay),x2=Math.min(b.x+b.w+pad,doc.ax+doc.w),y2=Math.min(b.y+b.h+pad,doc.ay+doc.h);
  if(x2<=x1||y2<=y1)return '';
  const W=x2-x1,H=y2-y1,sc=Math.min(3,2600/Math.max(W,H));
  const keep={ax:doc.ax,ay:doc.ay,w:doc.w,h:doc.h,bgOn:doc.bgOn},vis=doc.shapes.map(t=>t.vis);
  let code;
  try{
    doc.shapes.forEach(t=>{if(t!==s)t.vis=false;});
    doc.ax=x1;doc.ay=y1;doc.w=W;doc.h=H;doc.bgOn=false;
    code=buildSVG({transparent:true});
  }finally{Object.assign(doc,keep);doc.shapes.forEach((t,i)=>{t.vis=vis[i];});}
  const cw=Math.max(1,Math.round(W*sc)),ch=Math.max(1,Math.round(H*sc));
  const url=URL.createObjectURL(new Blob([code],{type:'image/svg+xml'}));
  const img=await new Promise((res,rej)=>{const im=new Image();im.onload=()=>res(im);im.onerror=()=>rej(new Error('img'));im.src=url;});
  const cv=document.createElement('canvas');cv.width=cw;cv.height=ch;
  const x=cv.getContext('2d');x.drawImage(img,0,0,cw,ch);URL.revokeObjectURL(url);
  const px=x.getImageData(0,0,cw,ch).data,rgbA=new Uint8Array(cw*ch*3),al=new Uint8Array(cw*ch);
  for(let i=0,j=0,k=0;i<px.length;i+=4,k++){const a=px[i+3];al[k]=a;
    if(a>0){rgbA[j++]=Math.min(255,px[i]*255/a);rgbA[j++]=Math.min(255,px[i+1]*255/a);rgbA[j++]=Math.min(255,px[i+2]*255/a);}else{rgbA[j++]=0;rgbA[j++]=0;rgbA[j++]=0;}}
  const [zc,za]=await Promise.all([deflate(rgbA),deflate(al)]);
  const sm=B.add(strm(`/Type /XObject /Subtype /Image /Width ${cw} /Height ${ch} /ColorSpace /DeviceGray /BitsPerComponent 8 /Filter /FlateDecode`,za));
  const im=B.add(strm(`/Type /XObject /Subtype /Image /Width ${cw} /Height ${ch} /ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /FlateDecode /SMask ${sm} 0 R`,zc));
  const nm=ctx.im(im);
  return `q ${n3(W)} 0 0 ${n3(-H)} ${n3(x1)} ${n3(y2)} cm /${nm} Do Q\n`;
}

/* ---- এক পেজের কনটেন্ট ---- */
async function pageContent(B,stats){
  const gss={},shs={},ims={};let gn=0,sn=0,imn=0;
  const ctx={
    gs:op=>{const k=String(op);if(!gss[k])gss[k]={n:'G'+(++gn),id:B.add(`<< /Type /ExtGState /ca ${n3(op)} /CA ${n3(op)} >>`)};return gss[k].n;},
    sh:s=>{const id=shading(B,s),n='S'+(++sn);shs[n]=id;return n;},
    im:id=>{const n='I'+(++imn);ims[n]=id;return n;}
  };
  const W=doc.w*.75,H=doc.h*.75;
  let cs=`${n3(.75)} 0 0 ${n3(-.75)} 0 ${n3(H)} cm\n1 0 0 1 ${n3(-doc.ax)} ${n3(-doc.ay)} cm\n`;
  cs+=`${n3(doc.ax)} ${n3(doc.ay)} ${n3(doc.w)} ${n3(doc.h)} re W n\n`;
  if(doc.bgOn){cs+=col3(rgb(doc.bg))+` rg\n${n3(doc.ax)} ${n3(doc.ay)} ${n3(doc.w)} ${n3(doc.h)} re f\n`;}
  for(const s of doc.shapes.filter(t=>t.vis)){
    let ops=null;
    if(vectorOK(s)){try{ops=vectorOps(s,ctx);}catch(e){ops=null;}}
    if(ops!==null){stats.vec++;cs+=ops;continue;}
    try{cs+=await rasterShape(s,B,ctx);stats.ras++;}catch(e){stats.fail++;}
  }
  const res=`<< /ExtGState << ${Object.values(gss).map(g=>`/${g.n} ${g.id} 0 R`).join(' ')} >> /Shading << ${Object.entries(shs).map(([n,id])=>`/${n} ${id} 0 R`).join(' ')} >> /XObject << ${Object.entries(ims).map(([n,id])=>`/${n} ${id} 0 R`).join(' ')} >> >>`;
  const cid=B.add(strm('',enc.encode(cs)));
  return {W,H,res,cid};
}

function finish(B,pages){
  const parts=[],offs=[];let off=0;
  const push=b=>{const u=typeof b==='string'?enc.encode(b):b;parts.push(u);off+=u.length;};
  const catId=B.add('<< /Type /Catalog /Pages 0 0 R >>');
  const pagesId=B.reserve();
  const kids=pages.map(p=>B.add(`<< /Type /Page /Parent ${pagesId} 0 R /MediaBox [0 0 ${n3(p.W)} ${n3(p.H)}] /Resources ${p.res} /Contents ${p.cid} 0 R >>`));
  B.set(pagesId,`<< /Type /Pages /Kids [${kids.map(k=>k+' 0 R').join(' ')}] /Count ${kids.length} >>`);
  B.set(catId,`<< /Type /Catalog /Pages ${pagesId} 0 R >>`);
  push('%PDF-1.5\n%\xE2\xE3\xCF\xD3\n');
  for(let i=1;i<B.objs.length;i++){offs[i]=off;push(`${i} 0 obj\n`);push(B.objs[i]);push('\nendobj\n');}
  const xr=off,N=B.objs.length;let x=`xref\n0 ${N}\n0000000000 65535 f \n`;
  for(let i=1;i<N;i++)x+=String(offs[i]).padStart(10,'0')+' 00000 n \n';
  push(x+`trailer\n<< /Size ${N} /Root ${catId} 0 R >>\nstartxref\n${xr}\n%%EOF`);
  return new Blob(parts,{type:'application/pdf'});
}

async function buildVectorPDF(idxs){
  const B=Builder(),stats={vec:0,ras:0,fail:0},pages=[];
  for(const i of idxs){
    if(!doc.pages||i===doc.pg){pages.push(await pageContent(B,stats));continue;}
    const keep={w:doc.w,h:doc.h,bg:doc.bg,bgOn:doc.bgOn,shapes:doc.shapes},p=doc.pages[i];
    doc.w=p.w;doc.h=p.h;doc.bg=p.bg;doc.bgOn=p.bgOn;doc.shapes=p.shapes;
    try{pages.push(await pageContent(B,stats));}finally{Object.assign(doc,keep);}
  }
  return {blob:finish(B,pages),stats};
}
window.__buildVectorPDF=buildVectorPDF;

/* ---- Export-এ PDF বেছে নিলে ভেক্টর ---- */
const oldExport=window.doExport;
window.doExport=async function(mode){
  if(typeof exo==='undefined'||exo.fmt!=='pdf'||mode!=='file')return oldExport.apply(this,arguments);
  try{
    toast('ভেক্টর PDF তৈরি হচ্ছে…',2500);
    const idxs=(exo.all&&doc.pages&&doc.pages.length>1)?doc.pages.map((_,i)=>i):[doc.pg||0];
    if(doc.pages)pgSave();
    let r;
    try{r=await buildVectorPDF(idxs);}finally{if(doc.pages)pgLoad(doc.pg);}
    saveFile(r.blob,projName()+(idxs.length>1?'-pages':'')+'.pdf','pic');
    toast(`PDF তৈরি: ${r.stats.vec}টি ভেক্টর, ${r.stats.ras}টি ছবি-ভাবে`,3500);
  }catch(e){
    console.warn(e);toast('ভেক্টর PDF হয়নি — সাধারণ PDF হচ্ছে',2500);
    return oldExport.apply(this,arguments);
  }
};
})();

;
/* ==== pro61.js ==== */
/* pro61: Create Outlines — ইমপোর্ট করা TrueType ফন্টের আসল গ্লিফ আউটলাইন (সাধারণ লেখার জন্য); না পারলে আগের পদ্ধতি */
(function(){
/* ---------- TTF parser (glyf) ---------- */
const cache={};
function parseTTF(buf){
  const dv=new DataView(buf);
  const tag=dv.getUint32(0);
  if(tag!==0x00010000&&tag!==0x74727565)return null; // OTTO(CFF)/woff/ttc নয়
  const nt=dv.getUint16(4),T={};
  for(let i=0;i<nt;i++){const o=12+i*16;T[String.fromCharCode(dv.getUint8(o),dv.getUint8(o+1),dv.getUint8(o+2),dv.getUint8(o+3))]={o:dv.getUint32(o+8),l:dv.getUint32(o+12)};}
  if(!T.glyf||!T.loca||!T.head||!T.cmap||!T.hmtx||!T.hhea||!T.maxp)return null;
  const upm=dv.getUint16(T.head.o+18),locFmt=dv.getInt16(T.head.o+50),nG=dv.getUint16(T.maxp.o+4),nH=dv.getUint16(T.hhea.o+34);
  const loca=g=>locFmt?dv.getUint32(T.loca.o+g*4):dv.getUint16(T.loca.o+g*2)*2;
  const adv=g=>dv.getUint16(T.hmtx.o+Math.min(g,nH-1)*4);
  // cmap
  const nc=dv.getUint16(T.cmap.o+2);let best=null,bs=-1;
  for(let i=0;i<nc;i++){
    const o=T.cmap.o+4+i*8,pl=dv.getUint16(o),en=dv.getUint16(o+2),off=dv.getUint32(o+4),fmt=dv.getUint16(T.cmap.o+off);
    let sc=-1;if(fmt===12&&(pl===3&&en===10||pl===0&&en>=4))sc=4;else if(fmt===4&&(pl===3&&en===1||pl===0))sc=3;else if(fmt===12)sc=2;
    if(sc>bs){bs=sc;best={o:T.cmap.o+off,fmt};}
  }
  if(!best)return null;
  const cmapGet=cp=>{
    const o=best.o;
    if(best.fmt===4){
      const sx=dv.getUint16(o+6)/2,endO=o+14,startO=endO+sx*2+2,deltaO=startO+sx*2,rangeO=deltaO+sx*2;
      for(let i=0;i<sx;i++){
        if(cp<=dv.getUint16(endO+i*2)){
          const st=dv.getUint16(startO+i*2);if(cp<st)return 0;
          const ro=dv.getUint16(rangeO+i*2),dl=dv.getInt16(deltaO+i*2);
          if(!ro)return (cp+dl)&0xFFFF;
          const g=dv.getUint16(rangeO+i*2+ro+(cp-st)*2);return g?((g+dl)&0xFFFF):0;
        }
      }
      return 0;
    }
    const ng=dv.getUint32(o+12);
    for(let i=0;i<ng;i++){const q=o+16+i*12,a=dv.getUint32(q),b=dv.getUint32(q+4);if(cp>=a&&cp<=b)return dv.getUint32(q+8)+(cp-a);if(cp<a)break;}
    return 0;
  };
  // glyph outlines → [[{x,y,on}]]
  const gc={};
  function glyph(g,depth){
    if(g<0||g>=nG||(depth||0)>6)return [];
    if(gc[g])return gc[g];
    const a=loca(g),b=loca(g+1);
    if(a===b)return gc[g]=[];
    let o=T.glyf.o+a;const nCont=dv.getInt16(o);o+=10;
    let res=[];
    if(nCont>=0){
      const ends=[];for(let i=0;i<nCont;i++){ends.push(dv.getUint16(o));o+=2;}
      const np=nCont?ends[nCont-1]+1:0,il=dv.getUint16(o);o+=2+il;
      const fl=[];while(fl.length<np){const f=dv.getUint8(o++);fl.push(f);if(f&8){let r=dv.getUint8(o++);while(r--)fl.push(f);}}
      const xs=[],ys=[];let v=0;
      for(let i=0;i<np;i++){const f=fl[i];if(f&2){const d=dv.getUint8(o++);v+=(f&16)?d:-d;}else if(!(f&16)){v+=dv.getInt16(o);o+=2;}xs.push(v);}
      v=0;
      for(let i=0;i<np;i++){const f=fl[i];if(f&4){const d=dv.getUint8(o++);v+=(f&32)?d:-d;}else if(!(f&32)){v+=dv.getInt16(o);o+=2;}ys.push(v);}
      let s=0;
      for(let c=0;c<nCont;c++){const pts=[];for(let i=s;i<=ends[c];i++)pts.push({x:xs[i],y:ys[i],on:!!(fl[i]&1)});res.push(pts);s=ends[c]+1;}
    }else{
      let more=true;
      while(more){
        const f=dv.getUint16(o),gi=dv.getUint16(o+2);o+=4;
        let dx,dy;
        if(f&1){dx=dv.getInt16(o);dy=dv.getInt16(o+2);o+=4;}else{dx=dv.getInt8(o);dy=dv.getInt8(o+1);o+=2;}
        if(!(f&2))return gc[g]=null; // পয়েন্ট-ম্যাচিং সাপোর্ট নেই
        let a1=1,b1=0,c1=0,d1=1;
        if(f&8){a1=d1=dv.getInt16(o)/16384;o+=2;}
        else if(f&0x40){a1=dv.getInt16(o)/16384;d1=dv.getInt16(o+2)/16384;o+=4;}
        else if(f&0x80){a1=dv.getInt16(o)/16384;b1=dv.getInt16(o+2)/16384;c1=dv.getInt16(o+4)/16384;d1=dv.getInt16(o+6)/16384;o+=8;}
        const sub=glyph(gi,(depth||0)+1);if(sub===null)return gc[g]=null;
        sub.forEach(ct=>res.push(ct.map(p=>({x:a1*p.x+c1*p.y+dx,y:b1*p.x+d1*p.y+dy,on:p.on}))));
        more=!!(f&0x20);
      }
    }
    return gc[g]=res;
  }
  return {upm,cmapGet,glyph,adv,numGlyphs:nG,dv,T};
}
function fontFor(name){
  const f=(doc.fonts||[]).find(x=>x.name===name);if(!f||!assets[f.aid])return null;
  if(cache[f.aid]!==undefined)return cache[f.aid];
  let r=null;
  try{
    const url=assets[f.aid],b64=url.slice(url.indexOf(',')+1),bin=atob(b64),u=new Uint8Array(bin.length);
    for(let i=0;i<bin.length;i++)u[i]=bin.charCodeAt(i);
    r=parseTTF(u.buffer);
  }catch(e){r=null;}
  return cache[f.aid]=r;
}

/* ---------- কনট্যুর → Illustra নোড ---------- */
function toNodes(pts,k,ox,oy){
  const n0=pts.length;if(n0<2)return null;
  let P=pts.slice();
  const s=P.findIndex(p=>p.on);
  if(s<0)P=[{x:(P[0].x+P[n0-1].x)/2,y:(P[0].y+P[n0-1].y)/2,on:true}].concat(P);
  else P=P.slice(s).concat(P.slice(0,s));
  const len=P.length,segs=[];let i=1;
  while(i<=len){
    const p=P[i%len];
    if(p.on){segs.push({c:null,to:p});i++;}
    else{const nx=P[(i+1)%len];
      if(nx.on){segs.push({c:p,to:nx});i+=2;}
      else{segs.push({c:p,to:{x:(p.x+nx.x)/2,y:(p.y+nx.y)/2}});i++;}}
  }
  const m=segs.length;if(m<2)return null;
  const mk=p=>{const x=ox+p.x*k,y=oy-p.y*k;return {x,y,ix:x,iy:y,ox:x,oy:y,smooth:false};};
  const A=[mk(P[0])];for(let j=0;j<m-1;j++)A.push(mk(segs[j].to));
  segs.forEach((sg,j)=>{
    if(!sg.c)return;
    const a=A[j],b=A[(j+1)%m];
    const px=(q,r)=>({x:ox+q*k,y:oy-r*k});
    const A0=px(j===0?P[0].x:segs[j-1].to.x,j===0?P[0].y:segs[j-1].to.y),B0=px(sg.to.x,sg.to.y),C=px(sg.c.x,sg.c.y);
    a.ox=A0.x+2/3*(C.x-A0.x);a.oy=A0.y+2/3*(C.y-A0.y);
    b.ix=B0.x+2/3*(C.x-B0.x);b.iy=B0.y+2/3*(C.y-B0.y);
  });
  return A;
}

/* ---------- টেক্সট → আউটলাইন ---------- */
const COMPLEX=/[̀-ͯ֐-႟ᄀ-ᇿក-᢯‌‍฀-໿]/;
function trueOutline(s){
  if(s.type!=='text'||s.tp)return null;
  if(s.cs&&Object.keys(s.cs).some(k=>Object.keys(s.cs[k]||{}).some(q=>q!=='kn')))return null;
  if(s.cf&&Object.keys(s.cf).length)return null;
  if(s.sc||s.ul||s.st||s.fi||(s.fw&&s.fw!=='normal'&&+s.fw>=600))return null;
  const F=fontFor(s.font);if(!F)return null;
  const text=String(s.text);
  if(COMPLEX.test(text))return window.__shapedOutline?window.__shapedOutline(s,F):null;
  const el=document.getElementById('s'+s.id);if(!el)return null;
  const tx=el.querySelectorAll('text');if(!tx.length)return null;
  const k=s.size/F.upm,made=[];
  for(const T of tx){
    const str=T.textContent,n=T.getNumberOfChars();
    if(n!==str.length)return null; // সারোগেট/লিগেচার ইত্যাদি
    let M=[1,0,0,1,0,0];
    try{const tl=T.transform.baseVal;if(tl&&tl.numberOfItems){const m=tl.consolidate().matrix;M=[m.a,m.b,m.c,m.d,m.e,m.f];}}catch(e){}
    for(let i=0;i<n;i++){
      const ch=str[i];if(/\s/.test(ch))continue;
      const rot=T.getRotationOfChar(i);if(Math.abs(rot)>1e-6)return null;
      const cp=ch.codePointAt(0),gid=F.cmapGet(cp);
      if(!gid)return null; // ফন্টে অক্ষর নেই — ব্রাউজার ফলব্যাক ফন্ট দিয়েছে
      const cts=F.glyph(gid);if(cts===null)return null;
      if(!cts.length)continue;
      const p=T.getStartPositionOfChar(i);
      const subs=cts.map(ct=>toNodes(ct,k,p.x,p.y)).filter(Boolean);
      if(!subs.length)continue;
      const ns=base('path',{nodes:subs[0],closed:true});
      if(subs.length>1)ns.more=subs.slice(1).map(nd=>({nodes:nd,closed:true}));
      ['fill','fill2','fillOn','grad','gs','pat','stroke','sw','op','dash','cap','join','sh','blur','blend'].forEach(q=>{if(s[q]!==undefined)ns[q]=JSON.parse(JSON.stringify(s[q]));});
      // hs/vs ইত্যাদি লোকাল ট্রান্সফর্ম
      if(M[0]!==1||M[1]!==0||M[2]!==0||M[3]!==1||M[4]!==0||M[5]!==0){
        const f=nd=>nd.forEach(q=>{[q.x,q.y]=[M[0]*q.x+M[2]*q.y+M[4],M[1]*q.x+M[3]*q.y+M[5]];[q.ix,q.iy]=[M[0]*q.ix+M[2]*q.iy+M[4],M[1]*q.ix+M[3]*q.iy+M[5]];[q.ox,q.oy]=[M[0]*q.ox+M[2]*q.oy+M[4],M[1]*q.ox+M[3]*q.oy+M[5]];});
        f(ns.nodes);(ns.more||[]).forEach(m=>f(m.nodes));
      }
      if(s.m)ns.m=JSON.parse(JSON.stringify(s.m));
      ns.name=ch;made.push(ns);
    }
  }
  return made.length?made:null;
}
window.__trueOutline=trueOutline;
window.__ttf={fontFor,toNodes};
window.__outlineHook=s=>trueOutline(s);
})();

;
/* ==== pro62.js ==== */
/* pro62: বাংলা আসল আউটলাইন — ফন্টের GSUB/GPOS পড়ে নিজস্ব শেপার; শেষে ব্রাউজারের আসল লেখার সাথে পিক্সেল মিলিয়ে যাচাই (না মিললে আগের পদ্ধতি) */
(function(){
const OKRE=/^[\u0000-ÿ।॥ঀ-৿‌‍‐-‧]*$/;
const lay={}; // fontAid cache

/* ================= OpenType (GSUB/GPOS/GDEF) ================= */
function OT(F){
  const dv=F.dv,T=F.T;
  const u16=o=>dv.getUint16(o),i16=o=>dv.getInt16(o),u32=o=>dv.getUint32(o);
  const tg=o=>String.fromCharCode(dv.getUint8(o),dv.getUint8(o+1),dv.getUint8(o+2),dv.getUint8(o+3));
  const covC={},cdC={};
  function coverage(o){
    if(covC[o])return covC[o];
    const m=new Map(),f=u16(o),n=u16(o+2);
    if(f===1){for(let i=0;i<n;i++)m.set(u16(o+4+i*2),i);}
    else{for(let i=0;i<n;i++){const s=u16(o+4+i*6),e=u16(o+6+i*6),sc=u16(o+8+i*6);for(let g=s;g<=e;g++)m.set(g,sc+g-s);}}
    return covC[o]=m;
  }
  function classDef(o){
    if(!o)return ()=>0;
    if(cdC[o])return cdC[o];
    const f=u16(o),m=new Map();
    if(f===1){const s=u16(o+2),n=u16(o+4);for(let i=0;i<n;i++)m.set(s+i,u16(o+6+i*2));}
    else{const n=u16(o+2);for(let i=0;i<n;i++){const s=u16(o+4+i*6),e=u16(o+6+i*6),c=u16(o+8+i*6);for(let g=s;g<=e;g++)m.set(g,c);}}
    return cdC[o]=g=>m.get(g)||0;
  }
  // GDEF
  let gclass=()=>0,markAtt=()=>0,markSets=[];
  if(T.GDEF){
    const o=T.GDEF.o,gc=u16(o+4),ma=u16(o+10);
    if(gc)gclass=classDef(o+gc);
    if(ma)markAtt=classDef(o+ma);
    const ver=u16(o+2);
    if(ver>=2||(u16(o)===1&&ver>=2)){const ms=u16(o+12);if(ms){const n=u16(o+ms+2);for(let i=0;i<n;i++)markSets.push(coverage(o+ms+u32(o+ms+4+i*4)));}}
  }
  function parseLayout(tab,isGpos){
    if(!T[tab])return null;
    const b=T[tab].o;
    const sl=b+u16(b+4),fl=b+u16(b+6),ll=b+u16(b+8);
    // script
    const ns=u16(sl),scripts={};
    for(let i=0;i<ns;i++)scripts[tg(sl+2+i*6)]=sl+u16(sl+2+i*6+4);
    const sc=scripts.bng2||scripts.beng||scripts.DFLT||scripts.latn||Object.values(scripts)[0];
    const feats=[];
    if(sc){
      const dls=u16(sc);let ls=dls?sc+dls:0;
      if(ls){
        const req=u16(ls+2),n=u16(ls+4);
        if(req!==0xFFFF)feats.push(req);
        for(let i=0;i<n;i++)feats.push(u16(ls+6+i*2));
      }
    }
    const nf=u16(fl),byTag={};
    feats.forEach(fi=>{
      if(fi>=nf)return;
      const t=tg(fl+2+fi*6),fo=fl+u16(fl+2+fi*6+4),n=u16(fo+2);
      (byTag[t]=byTag[t]||new Set());
      for(let i=0;i<n;i++)byTag[t].add(u16(fo+4+i*2));
    });
    const nl=u16(ll),lookups=[];
    for(let i=0;i<nl;i++){
      const lo=ll+u16(ll+2+i*2);let type=u16(lo);const flag=u16(lo+2),n=u16(lo+4),subs=[];
      for(let k=0;k<n;k++){
        let so=lo+u16(lo+6+k*2),t=type;
        if(t===(isGpos?9:7)){t=u16(so+2);so=so+u32(so+4);}
        subs.push({o:so,t});
      }
      const L={type:subs.length?subs[0].t:type,flag,subs,idx:i};
      if(flag&0x10){const ms=u16(lo+6+n*2);L.markSet=g=>!!(markSets[ms]&&markSets[ms].has(g));}
      lookups.push(L);
    }
    return {byTag,lookups};
  }
  return {dv,u16,i16,u32,coverage,classDef,gclass,markAtt,gsub:parseLayout('GSUB',false),gpos:parseLayout('GPOS',true),F};
}
function otFor(F){if(!F.__ot){try{F.__ot=OT(F);}catch(e){F.__ot={err:e};}}return F.__ot;}

/* ================= glyph buffer helpers ================= */
const skipFn=(O,L)=>go=>{
  const f=L.flag,c=O.gclass(go.id);
  if((f&2)&&c===1)return true;if((f&4)&&c===2)return true;if((f&8)&&c===3)return true;
  if(c===3){if((f&0xFF00)&&O.markAtt(go.id)!==(f>>8))return true;if((f&0x10)&&L.markSet&&!L.markSet(go.id))return true;}
  return false;
};
const nextI=(g,j,sk)=>{for(j++;j<g.length;j++)if(!sk(g[j]))return j;return -1;};
const prevI=(g,j,sk)=>{for(j--;j>=0;j--)if(!sk(g[j]))return j;return -1;};

/* ================= GSUB ================= */
function GSUBengine(O){
  const {u16,i16,u32,coverage,classDef}=O,G=O.gsub;
  function recs(o,n){const r=[];for(let i=0;i<n;i++)r.push({seq:u16(o+i*4),lk:u16(o+i*4+2)});return r;}
  function execRecords(g,pos,records,depth){
    const p=pos.slice();
    for(const r of records){
      if(r.seq>=p.length)continue;
      const before=g.length;
      applyAt(r.lk,g,p[r.seq],depth+1);
      const d=g.length-before;
      if(d!==0)for(let k=r.seq+1;k<p.length;k++)p[k]+=d;
    }
    return p[p.length-1]+1;
  }
  function matchSeq(g,i,sk,back,inp,look){
    if(!inp[0](g[i].id))return null;
    const pos=[i];let j=i;
    for(let k=1;k<inp.length;k++){j=nextI(g,j,sk);if(j<0||!inp[k](g[j].id))return null;pos.push(j);}
    let b=i;for(const p of back){b=prevI(g,b,sk);if(b<0||!p(g[b].id))return null;}
    let a=pos[pos.length-1];for(const p of look){a=nextI(g,a,sk);if(a<0||!p(g[a].id))return null;}
    return pos;
  }
  const eq=id=>x=>x===id;
  const inCov=o=>{const c=coverage(o);return x=>c.has(x);};
  // returns consumed (>0) or 0
  function applyAt(li,g,i,depth){
    if(depth>6)return 0;
    const L=G.lookups[li];if(!L||i>=g.length)return 0;
    const sk=skipFn(O,L),gid=g[i].id;
    for(const st of L.subs){
      const o=st.o,t=st.t;
      if(t===1){
        const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
        const f=u16(o);
        g[i]=Object.assign({},g[i],{id:f===1?((gid+i16(o+4))&0xFFFF):u16(o+6+ix*2)});return 1;
      }
      if(t===2){
        const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
        const so=o+u16(o+6+ix*2),n=u16(so);if(!n)continue;
        const arr=[];for(let k=0;k<n;k++)arr.push(Object.assign({},g[i],{id:u16(so+2+k*2)}));
        g.splice(i,1,...arr);return n;
      }
      if(t===3){
        const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
        const so=o+u16(o+6+ix*2);if(!u16(so))continue;
        g[i]=Object.assign({},g[i],{id:u16(so+2)});return 1;
      }
      if(t===4){
        const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
        const ls=o+u16(o+6+ix*2),n=u16(ls);
        for(let k=0;k<n;k++){
          const lo=ls+u16(ls+2+k*2),lg=u16(lo),cn=u16(lo+2);
          const pos=[i];let j=i,ok=true;
          for(let c=1;c<cn;c++){j=nextI(g,j,sk);if(j<0||g[j].id!==u16(lo+4+(c-1)*2)){ok=false;break;}pos.push(j);}
          if(!ok)continue;
          const ch=pos.map(p=>g[p].ch||'').join('');
          const nobj=Object.assign({},g[i],{id:lg,ch,lig:cn});
          for(let q=pos.length-1;q>=1;q--)g.splice(pos[q],1);
          g[i]=nobj;return 1;
        }
        continue;
      }
      if(t===5){
        const f=u16(o);
        if(f===1){
          const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
          const rs=o+u16(o+6+ix*2),n=u16(rs);
          for(let k=0;k<n;k++){
            const ro=rs+u16(rs+2+k*2),gc=u16(ro),sc=u16(ro+2),inp=[eq(gid)];
            for(let c=1;c<gc;c++)inp.push(eq(u16(ro+4+(c-1)*2)));
            const pos=matchSeq(g,i,sk,[],inp,[]);
            if(pos)return execRecords(g,pos,recs(ro+4+(gc-1)*2,sc),depth)-i;
          }
        }else if(f===2){
          const cov=coverage(o+u16(o+2));if(!cov.has(gid))continue;
          const cd=classDef(o+u16(o+4)),cs=u16(o+6),cl=cd(gid);
          if(cl>=cs)continue;const so=u16(o+8+cl*2);if(!so)continue;
          const ss=o+so,n=u16(ss);
          for(let k=0;k<n;k++){
            const ro=ss+u16(ss+2+k*2),gc=u16(ro),sc=u16(ro+2),inp=[x=>cd(x)===cl];
            for(let c=1;c<gc;c++){const cc=u16(ro+4+(c-1)*2);inp.push(x=>cd(x)===cc);}
            const pos=matchSeq(g,i,sk,[],inp,[]);
            if(pos)return execRecords(g,pos,recs(ro+4+(gc-1)*2,sc),depth)-i;
          }
        }else if(f===3){
          const gc=u16(o+2),sc=u16(o+4),inp=[];
          for(let c=0;c<gc;c++)inp.push(inCov(o+u16(o+6+c*2)));
          const pos=matchSeq(g,i,sk,[],inp,[]);
          if(pos)return execRecords(g,pos,recs(o+6+gc*2,sc),depth)-i;
        }
        continue;
      }
      if(t===6){
        const f=u16(o);
        if(f===1){
          const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
          const rs=o+u16(o+6+ix*2),n=u16(rs);
          for(let k=0;k<n;k++){
            let p=rs+u16(rs+2+k*2);
            const bn=u16(p);p+=2;const back=[];for(let c=0;c<bn;c++)back.push(eq(u16(p+c*2)));p+=bn*2;
            const inn=u16(p);p+=2;const inp=[eq(gid)];for(let c=1;c<inn;c++)inp.push(eq(u16(p+(c-1)*2)));p+=(inn-1)*2;
            const ln=u16(p);p+=2;const look=[];for(let c=0;c<ln;c++)look.push(eq(u16(p+c*2)));p+=ln*2;
            const sc=u16(p);p+=2;
            const pos=matchSeq(g,i,sk,back,inp,look);
            if(pos)return execRecords(g,pos,recs(p,sc),depth)-i;
          }
        }else if(f===2){
          const cov=coverage(o+u16(o+2));if(!cov.has(gid))continue;
          const bcd=classDef(u16(o+4)?o+u16(o+4):0),icd=classDef(u16(o+6)?o+u16(o+6):0),lcd=classDef(u16(o+8)?o+u16(o+8):0);
          const cs=u16(o+10),cl=icd(gid);if(cl>=cs)continue;
          const so=u16(o+12+cl*2);if(!so)continue;
          const ss=o+so,n=u16(ss);
          for(let k=0;k<n;k++){
            let p=ss+u16(ss+2+k*2);
            const bn=u16(p);p+=2;const back=[];for(let c=0;c<bn;c++){const cc=u16(p+c*2);back.push(x=>bcd(x)===cc);}p+=bn*2;
            const inn=u16(p);p+=2;const inp=[x=>icd(x)===cl];for(let c=1;c<inn;c++){const cc=u16(p+(c-1)*2);inp.push(x=>icd(x)===cc);}p+=(inn-1)*2;
            const ln=u16(p);p+=2;const look=[];for(let c=0;c<ln;c++){const cc=u16(p+c*2);look.push(x=>lcd(x)===cc);}p+=ln*2;
            const sc=u16(p);p+=2;
            const pos=matchSeq(g,i,sk,back,inp,look);
            if(pos)return execRecords(g,pos,recs(p,sc),depth)-i;
          }
        }else if(f===3){
          let p=o+2;
          const bn=u16(p);p+=2;const back=[];for(let c=0;c<bn;c++)back.push(inCov(o+u16(p+c*2)));p+=bn*2;
          const inn=u16(p);p+=2;const inp=[];for(let c=0;c<inn;c++)inp.push(inCov(o+u16(p+c*2)));p+=inn*2;
          const ln=u16(p);p+=2;const look=[];for(let c=0;c<ln;c++)look.push(inCov(o+u16(p+c*2)));p+=ln*2;
          const sc=u16(p);p+=2;
          const pos=matchSeq(g,i,sk,back,inp,look);
          if(pos)return execRecords(g,pos,recs(p,sc),depth)-i;
        }
        continue;
      }
    }
    return 0;
  }
  // এক-লুকআপ সম্পূর্ণ বাফারে; allow(go) = মাস্ক-চেক
  function run(li,g,allow){
    const L=G.lookups[li];if(!L)return;
    const sk=skipFn(O,L);let i=0,guard=0;
    while(i<g.length&&guard++<20000){
      if(sk(g[i])||(allow&&!allow(g[i],li))){i++;continue;}
      const n=applyAt(li,g,i,0);
      i+=n>0?n:1;
    }
  }
  return {run,applyAt};
}

/* ================= GPOS ================= */
function GPOSrun(O,g){
  const {u16,i16,u32,coverage,classDef}=O,P=O.gpos;
  const anchor=o=>({x:i16(o+2),y:i16(o+4)});
  function valRec(o,fmt){ // → {x,y,ax,ay,size}
    let p=o;const r={x:0,y:0,ax:0,ay:0};
    if(fmt&1){r.x=i16(p);p+=2;}if(fmt&2){r.y=i16(p);p+=2;}if(fmt&4){r.ax=i16(p);p+=2;}if(fmt&8){r.ay=i16(p);p+=2;}
    for(let b=0x10;b<=0x80;b<<=1)if(fmt&b)p+=2;
    r.size=p-o;return r;
  }
  const vsize=fmt=>{let n=0;for(let b=1;b<=0x80;b<<=1)if(fmt&b)n++;return n*2;};
  const add=(go,v)=>{go.dx=(go.dx||0)+v.x;go.dy=(go.dy||0)+v.y;go.ax=(go.ax||0)+v.ax;go.ay=(go.ay||0)+v.ay;};
  function applyLookup(L){
    const sk=skipFn(O,L);
    for(let i=0;i<g.length;i++){
      if(sk(g[i]))continue;
      const gid=g[i].id;
      for(const st of L.subs){
        const o=st.o,t=st.t;let done=false;
        if(t===1){
          const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
          const f=u16(o),vf=u16(o+4);
          const v=f===1?valRec(o+6,vf):valRec(o+8+ix*vsize(vf),vf);add(g[i],v);done=true;
        }else if(t===2){
          const cov=coverage(o+u16(o+2)),ix=cov.get(gid);if(ix===undefined)continue;
          const j=nextI(g,i,sk);if(j<0)continue;
          const f=u16(o),v1=u16(o+4),v2=u16(o+6),s1=vsize(v1),s2=vsize(v2);
          if(f===1){
            const ps=o+u16(o+10+ix*2),n=u16(ps);let p=ps+2;
            for(let k=0;k<n;k++){
              if(u16(p)===g[j].id){add(g[i],valRec(p+2,v1));if(v2)add(g[j],valRec(p+2+s1,v2));done=true;break;}
              p+=2+s1+s2;
            }
          }else{
            const cd1=classDef(o+u16(o+8)),cd2=classDef(o+u16(o+10)),c1n=u16(o+12),c2n=u16(o+14);
            const c1=cd1(gid),c2=cd2(g[j].id);if(c1>=c1n||c2>=c2n)continue;
            const p=o+16+(c1*c2n+c2)*(s1+s2);
            add(g[i],valRec(p,v1));if(v2)add(g[j],valRec(p+s1,v2));done=true;
          }
          if(done&&v2){i=j-1;}
        }else if(t===4||t===5){
          const mcov=coverage(o+u16(o+2)),mix=mcov.get(gid);if(mix===undefined)continue;
          if(O.gclass(gid)!==3&&O.gclass(gid)!==0)continue;
          let j=i-1;while(j>=0&&O.gclass(g[j].id)===3)j--;
          if(j<0)continue;
          const bcov=coverage(o+u16(o+4)),bix=bcov.get(g[j].id);if(bix===undefined)continue;
          const cc=u16(o+6),ma=o+u16(o+8),ba=o+u16(o+10);
          const mo=ma+2+mix*4,mcls=u16(mo),manc=anchor(ma+u16(mo+2));
          if(mcls>=cc)continue;
          let banc;
          if(t===4){const ao=u16(ba+2+bix*cc*2+mcls*2);if(!ao)continue;banc=anchor(ba+ao);}
          else{
            const la=ba+u16(ba+2+bix*2),cn=u16(la),comp=Math.min(cn-1,(g[j].lig||1)-1<0?0:cn-1);
            const ao=u16(la+2+comp*cc*2+mcls*2);if(!ao)continue;banc=anchor(la+ao);
          }
          g[i].att={to:j,dx:banc.x-manc.x,dy:banc.y-manc.y};done=true;
        }else if(t===6){
          const mcov=coverage(o+u16(o+2)),mix=mcov.get(gid);if(mix===undefined)continue;
          const j=i-1;if(j<0||O.gclass(g[j].id)!==3)continue;
          const bcov=coverage(o+u16(o+4)),bix=bcov.get(g[j].id);if(bix===undefined)continue;
          const cc=u16(o+6),ma=o+u16(o+8),ba=o+u16(o+10);
          const mo=ma+2+mix*4,mcls=u16(mo),manc=anchor(ma+u16(mo+2));
          if(mcls>=cc)continue;
          const ao=u16(ba+2+bix*cc*2+mcls*2);if(!ao)continue;
          const banc=anchor(ba+ao);
          g[i].att={to:j,dx:banc.x-manc.x,dy:banc.y-manc.y};done=true;
        }
        if(done)break;
      }
    }
  }
  return applyLookup;
}

/* ================= বাংলা শেপার ================= */
const isC=c=>(c>=0x995&&c<=0x9B9)||c===0x9DC||c===0x9DD||c===0x9DF||c===0x9F0||c===0x9F1;
const isV=c=>(c>=0x985&&c<=0x994)||c===0x9E0||c===0x9E1;
const isRa=c=>c===0x9B0||c===0x9F0;
const H=0x9CD,NUK=0x9BC;
const isMatra=c=>(c>=0x9BE&&c<=0x9C4)||c===0x9C7||c===0x9C8||c===0x9CB||c===0x9CC||c===0x9D7||c===0x9E2||c===0x9E3;
const isSM=c=>c===0x981||c===0x982||c===0x983||c===0x9FE;
const isZ=c=>c===0x200C||c===0x200D;
const PRE=c=>c===0x9BF||c===0x9C7||c===0x9C8;
const BELOWM=c=>c===0x9C1||c===0x9C2||c===0x9C3||c===0x9C4||c===0x9E2||c===0x9E3;

function syllables(cps){
  const out=[];let i=0;const n=cps.length;
  while(i<n){
    const c=cps[i];
    if(isC(c)||isV(c)){
      let j=i+1;
      if(isC(c)||isV(c)){
        for(;;){
          if(cps[j]===NUK)j++;
          if(isZ(cps[j])&&cps[j+1]===H)j++;
          if(cps[j]===H){
            j++;if(isZ(cps[j]))j++;
            if(isC(cps[j])){j++;continue;}
          }
          break;
        }
      }else if(cps[j]===NUK)j++;
      while(j<n&&(isMatra(cps[j])||cps[j]===NUK))j++;
      while(j<n&&isSM(cps[j]))j++;
      if(isZ(cps[j])&&!isC(cps[j+1]))j++;
      out.push({s:i,e:j,t:'C'});i=j;
    }else{out.push({s:i,e:i+1,t:'O'});i++;}
  }
  return out;
}

function shapeLine(F,O,GS,text){
  if(!O.gsub||!O.gpos&&false)return null;
  // codepoints (বিভক্ত স্বর)
  const raw=Array.from(text).map(ch=>ch.codePointAt(0));
  let cps=[];
  raw.forEach(c=>{
    if(c===0x9CB)cps.push(0x9C7,0x9BE);else if(c===0x9CC)cps.push(0x9C7,0x9D7);else cps.push(c);
  });
  const g=[];
  for(const c of cps){const id=F.cmapGet(c);if(!id&&c!==0x200C&&c!==0x200D)return null;g.push({id:id||0,cp:c,ch:String.fromCodePoint(c),m:new Set(),pos:0});}
  const GB=O.gsub;
  const stage=(tags,g2,masked)=>{
    const lk=new Set(),ltags={};
    tags.forEach(t=>{const s=GB.byTag[t];if(s)s.forEach(i=>{lk.add(i);(ltags[i]=ltags[i]||new Set()).add(t);});});
    [...lk].sort((a,b)=>a-b).forEach(li=>{
      const ts=ltags[li],needMask=[...ts].every(t=>masked.has(t));
      GS.run(li,g2,needMask?(go)=>[...ts].some(t=>go.m.has(t)):null);
    });
  };
  const MASKED=new Set(['rphf','blwf','abvf','half','pstf','pref','init']);
  stage(['locl','ccmp'],g,MASKED);
  // সিলেবল ভিত্তিক সজ্জা
  const sy=syllables(g.map(x=>x.cp));
  const wouldSub=(tag,ids)=>{
    const tmp=ids.map(id=>({id,cp:0,ch:'',m:new Set([tag]),pos:0}));
    const before=tmp.map(x=>x.id).join(',');
    stage([tag],tmp,MASKED);
    return tmp.map(x=>x.id).join(',')!==before;
  };
  const posCache={};
  sy.forEach(sl=>{
    if(sl.t!=='C')return;
    const idx=[];for(let k=sl.s;k<sl.e;k++)idx.push(k);
    const cp=k=>g[k]?g[k].cp:0;
    let start=sl.s,hasReph=false;
    if(isC(cp(start))&&isRa(cp(start))&&cp(start+1)===H&&start+2<sl.e&&isC(cp(start+2))&&!isZ(cp(start+2))){hasReph=true;}
    // base খোঁজা
    let base=-1;
    const regionStart=hasReph?start+2:start;
    // শেষ কনসোনেন্ট থেকে পিছনে
    let last=-1;for(let k=sl.e-1;k>=regionStart;k--)if(isC(cp(k))){last=k;break;}
    if(isV(cp(start))){base=start;}
    else if(last<0){base=-1;}
    else{
      base=last;
      for(let k=last;k>=regionStart;k--){
        if(!isC(cp(k)))continue;
        let prevH=k-1;if(prevH>=regionStart&&cp(prevH)===NUK)prevH--;
        let pc='base';
        if(prevH>=regionStart&&cp(prevH)===H&&k>regionStart){
          const key=g[k].id;
          if(posCache['b'+key]===undefined)posCache['b'+key]=wouldSub('blwf',[F.cmapGet(H),g[k].id]);
          if(posCache['p'+key]===undefined)posCache['p'+key]=wouldSub('pstf',[F.cmapGet(H),g[k].id]);
          if(posCache['b'+key])pc='below';else if(posCache['p'+key])pc='post';
        }
        if(pc==='base'){base=k;break;}
      }
    }
    // পজিশন
    for(let k=sl.s;k<sl.e;k++){
      const c=cp(k);let p;
      if(hasReph&&k<start+2)p=1;
      else if(isMatra(c)||c===NUK&&false){
        if(PRE(c))p=2;else if(BELOWM(c))p=8;else p=12;
      }
      else if(isSM(c))p=13;
      else if(base<0)p=4;
      else if(k<base)p=3;
      else if(k===base)p=4;
      else{
        // base-এর পরের কনসোনেন্ট/হসন্ত
        let pc=8;
        if(isC(c)||c===NUK){const key=g[k].id;pc=posCache['p'+key]&&!posCache['b'+key]?11:8;
          if(!isC(c)){pc=g[k-1].pos||8;}}
        else if(c===H){ // পরের কনসোনেন্টের পজিশন
          let n=k+1;while(n<sl.e&&!isC(cp(n)))n++;
          if(n<sl.e){const key=g[n].id;pc=posCache['p'+key]&&!posCache['b'+key]?11:8;}else pc=8;
        }
        p=pc;
      }
      g[k].pos=p;g[k].syl=sl.s;g[k].base=(k===base);g[k].rp=(hasReph&&k<start+2);
    }
    // ZWJ/ZWNJ কে আগের গ্লিফের পজিশন
    for(let k=sl.s;k<sl.e;k++)if(isZ(cp(k))&&k>sl.s)g[k].pos=g[k-1].pos;
    // স্থিতিশীল সর্ট
    const seg=g.slice(sl.s,sl.e).map((o,ix)=>({o,ix}));
    seg.sort((a,b)=>a.o.pos-b.o.pos||a.ix-b.ix);
    seg.forEach((x,ix)=>{g[sl.s+ix]=x.o;});
    // মাস্ক
    let bi=-1;for(let k=sl.s;k<sl.e;k++)if(g[k].base)bi=k;
    for(let k=sl.s;k<sl.e;k++){
      const o=g[k];
      if(o.rp&&k<sl.s+2)o.m.add('rphf');
      if(bi>=0&&k<bi&&!o.rp)o.m.add('half');
      if(bi>=0&&k>bi){o.m.add('blwf');o.m.add('pstf');o.m.add('abvf');}
      if(k===sl.s&&(sl.s===0||/\s/.test(g[sl.s-1].ch||'')))o.m.add('init');
    }
  });
  // বেসিক ফিচার, একটা একটা করে
  ['nukt','akhn','rphf','rkrf','pref','blwf','abvf','half','pstf','vatu','cjct'].forEach(t=>stage([t],g,MASKED));
  // ফাইনাল রিঅর্ডার: রেফ → base/below-র পরে
  for(let k=0;k<g.length;k++){
    if(!g[k].rp)continue;
    let e=k;while(e<g.length&&g[e].rp&&g[e].syl===g[k].syl)e++;
    const grp=g.splice(k,e-k);
    // গন্তব্য: একই সিলেবলের শেষ গ্লিফ যার pos<=9
    let t=k;
    for(let q=k;q<g.length&&g[q].syl===grp[0].syl;q++){if(g[q].pos<=9)t=q+1;}
    g.splice(t,0,...grp);
    k=t+grp.length-1;
  }
  stage(['init','pres','abvs','blws','psts','haln','rlig','calt','clig','liga'],g,MASKED);
  // ZWJ/ZWNJ বাদ
  for(let k=g.length-1;k>=0;k--)if(g[k].cp===0x200C||g[k].cp===0x200D)g.splice(k,1);
  // GPOS
  if(O.gpos){
    const lk=new Set();
    ['kern','dist','abvm','blwm','mark','mkmk'].forEach(t=>{const s=O.gpos.byTag[t];if(s)s.forEach(i=>lk.add(i));});
    const ap=GPOSrun(O,g);
    [...lk].sort((a,b)=>a-b).forEach(li=>{ap(O.gpos.lookups[li]);});
  }
  // অবস্থান (HB-র মতো: GDEF মার্কের অ্যাডভান্স শূন্য, অফসেট থেকে সেটা বিয়োগ)
  let pen=0;const pos=[];
  g.forEach((o,k)=>{
    let adv=F.adv(o.id)+(o.ax||0);o.zadj=0;
    // Indic শেপারে GDEF-মার্কের অ্যাডভান্স শূন্য করা হয় না
    pos.push({px:pen});pen+=adv;
  });
  const fin=new Array(g.length);
  const get=k=>{
    if(fin[k])return fin[k];
    const o=g[k];let r;
    if(o.att&&o.att.to<k){const b=get(o.att.to);r={x:b.x+o.att.dx-o.zadj,y:b.y+o.att.dy};}
    else r={x:pos[k].px+(o.dx||0)-o.zadj,y:(o.dy||0)};
    return fin[k]=r;
  };
  const res=g.map((o,k)=>{const r=get(k);return {id:o.id,ch:o.ch,x:r.x,y:r.y};});
  window.__lastGlyphs=res.map(r=>[r.id,Math.round(r.x),Math.round(r.y)]);
  return {glyphs:res,adv:pen};
}

/* ================= আউটলাইন তৈরি ও যাচাই ================= */
function shapedOutline(s,F){
  const text=String(s.text);
  if(!OKRE.test(text))return null;
  if(s.ls||s.jf||s.ul||s.st||s.sc)return null;
  const O=otFor(F);if(!O||O.err||!O.gsub)return null;
  const GS=GSUBengine(O);
  const el=document.getElementById('s'+s.id);if(!el)return null;
  const tx=[...el.querySelectorAll('text')];if(!tx.length)return null;
  const k=s.size/F.upm,made=[];
  const lines=[];
  for(const T of tx){
    const str=T.textContent;if(!str.length)continue;
    const lineGlyphs=shapeLine(F,O,GS,str);
    if(!lineGlyphs)return null;
    let M=[1,0,0,1,0,0];
    try{const tl=T.transform.baseVal;if(tl&&tl.numberOfItems){const m=tl.consolidate().matrix;M=[m.a,m.b,m.c,m.d,m.e,m.f];}}catch(e){}
    const p0=T.getStartPositionOfChar(0);
    lines.push({str,M,p0,lg:lineGlyphs});
    for(const gl of lineGlyphs.glyphs){
      const cts=F.glyph(gl.id);if(cts===null)return null;
      if(!cts.length)continue;
      const ox=p0.x+gl.x*k,oy=p0.y-gl.y*k;
      const subs=cts.map(ct=>__ttf.toNodes(ct,k,ox,oy)).filter(Boolean);
      if(!subs.length)continue;
      const ns=base('path',{nodes:subs[0],closed:true});
      if(subs.length>1)ns.more=subs.slice(1).map(nd=>({nodes:nd,closed:true}));
      ['fill','fill2','fillOn','grad','gs','pat','stroke','sw','op','dash','cap','join','sh','blur','blend'].forEach(q=>{if(s[q]!==undefined)ns[q]=JSON.parse(JSON.stringify(s[q]));});
      if(M[0]!==1||M[1]!==0||M[2]!==0||M[3]!==1||M[4]!==0||M[5]!==0){
        const f=nd=>nd.forEach(q=>{[q.x,q.y]=[M[0]*q.x+M[2]*q.y+M[4],M[1]*q.x+M[3]*q.y+M[5]];[q.ix,q.iy]=[M[0]*q.ix+M[2]*q.iy+M[4],M[1]*q.ix+M[3]*q.iy+M[5]];[q.ox,q.oy]=[M[0]*q.ox+M[2]*q.oy+M[4],M[1]*q.ox+M[3]*q.oy+M[5]];});
        f(ns.nodes);(ns.more||[]).forEach(m=>f(m.nodes));
      }
      if(s.m)ns.m=JSON.parse(JSON.stringify(s.m));
      ns.name=gl.ch||'glyph';made.push(ns);
    }
  }
  if(!made.length)return null;
  const ok=verify(s,lines,made);
  window.__bnVerify=ok;
  return ok.pass?made:null;
}
// ব্রাউজারের নিজের শেপিং (canvas fillText) বনাম আমাদের পাথ
function verify(s,lines,made){
  try{
    let SC=4;let x1=1e9,y1=1e9,x2=-1e9,y2=-1e9;
    lines.forEach(L=>{
      const w=L.lg.adv*s.size/(__ttf_upm(s));
      const ax=L.p0.x,ay=L.p0.y;
      x1=Math.min(x1,ax-s.size);x2=Math.max(x2,ax+w*(L.M[0]||1)+s.size);y1=Math.min(y1,ay-s.size*1.6);y2=Math.max(y2,ay+s.size*.8);
    });
    // হ্যান্ডেল m থাকলে যাচাই বাদ (ঝুঁকি কম রাখতে)
    if(s.m)return {pass:true,note:'m-skip'};
    while(SC>1&&(x2-x1)*SC*(y2-y1)*SC>9e6)SC--;
    const W=Math.ceil((x2-x1)*SC),H=Math.ceil((y2-y1)*SC);
    if(W<2||H<2||W*H>9e6)return {pass:true,note:'size-skip'};
    const mk=()=>{const c=document.createElement('canvas');c.width=W;c.height=H;return c;};
    const A=mk(),B=mk(),a=A.getContext('2d'),b=B.getContext('2d');
    a.fillStyle='#000';b.fillStyle='#000';
    lines.forEach(L=>{
      a.save();a.scale(SC,SC);a.translate(-x1,-y1);
      a.transform(L.M[0],L.M[1],L.M[2],L.M[3],L.M[4],L.M[5]);
      a.font=`${s.size}px "${s.font}"`;a.textBaseline='alphabetic';a.textAlign='left';
      a.fillText(L.str,L.p0.x,L.p0.y);a.restore();
    });
    b.save();b.scale(SC,SC);b.translate(-x1,-y1);
    made.forEach(p=>{b.fill(new Path2D(pathD(p)),p.more&&p.more.length?'evenodd':'nonzero');});
    b.restore();
    const da=a.getImageData(0,0,W,H).data,db=b.getImageData(0,0,W,H).data;
    let sa=0,diff=0;
    for(let i=3;i<da.length;i+=4){sa+=da[i];diff+=Math.abs(da[i]-db[i]);}
    const r=sa?diff/sa:1;
    return {pass:r<0.10,ratio:r};
  }catch(e){return {pass:false,err:String(e)};}
}
function __ttf_upm(s){const F=__ttf.fontFor(s.font);return F?F.upm:1000;}
window.__shapedOutline=shapedOutline;
})();

;
/* ==== pro63.js ==== */
/* pro63: Live Paint Bucket — লাইন/আকৃতি দিয়ে ঘেরা যেকোনো ফাঁকা জায়গায় ট্যাপ করলে সেই অংশ রঙ হয় (নতুন পাথ হিসেবে) */
(function(){
TOOLINFO.paintb=['Live Paint','ট্যাপ করুন — লাইন/আকৃতি দিয়ে ঘেরা অংশটি বর্তমান Fill রঙে ভরবে (নতুন পাথ হিসেবে)'];
ICONS.paintb='<path d="M5 11l7-7 7 7-6 6a2 2 0 01-3 0z"/><path d="M4 11h15"/><path d="M19 15c1 2 2 3 2 4a2 2 0 01-4 0c0-1 1-2 2-4z"/>';
const grp=id=>GROUPS.find(g=>g[0]===id);
grp('pen')[2].push('paintb');
if(typeof NOBOX_TOOLS!=='undefined'&&!NOBOX_TOOLS.includes('paintb'))NOBOX_TOOLS.push('paintb');

const SKIP=['text','image','sym'];
function pathOf(s){
  const c=JSON.parse(JSON.stringify(s)),m=c.m;delete c.m;
  if(c.type==='text'||c.type==='image'||c.type==='sym')return null;
  if(c.type!=='path')toPath(c);
  if(!c.nodes||!c.nodes.length)return null;
  return {p:new Path2D(pathD(c)),m,eo:!!(c.more&&c.more.length),closed:c.closed!==false&&s.type!=='line'};
}
function rdp(pts,tol){
  if(pts.length<4)return pts;
  const keep=new Uint8Array(pts.length);keep[0]=keep[pts.length-1]=1;
  const st=[[0,pts.length-1]];
  while(st.length){
    const [a,b]=st.pop();let md=0,mi=-1;
    const ax=pts[a][0],ay=pts[a][1],bx=pts[b][0],by=pts[b][1],dx=bx-ax,dy=by-ay,L=Math.hypot(dx,dy)||1;
    for(let i=a+1;i<b;i++){const d=Math.abs((pts[i][0]-ax)*dy-(pts[i][1]-ay)*dx)/L;if(d>md){md=d;mi=i;}}
    if(md>tol&&mi>0){keep[mi]=1;st.push([a,mi],[mi,b]);}
  }
  return pts.filter((_,i)=>keep[i]);
}
function fillRegion(p){
  const ab={x:doc.ax,y:doc.ay,w:doc.w,h:doc.h};
  let SC=3;while(ab.w*SC*ab.h*SC>7e6&&SC>0.5)SC-=0.25;
  const W=Math.max(2,Math.ceil(ab.w*SC)),H=Math.max(2,Math.ceil(ab.h*SC));
  const cv=document.createElement('canvas');cv.width=W;cv.height=H;
  const x=cv.getContext('2d',{willReadFrequently:true});
  x.fillStyle='#000';x.strokeStyle='#000';x.lineJoin='round';x.lineCap='round';
  doc.shapes.filter(s=>s.vis&&!SKIP.includes(s.type)).forEach(s=>{
    const o=pathOf(s);if(!o)return;
    x.save();x.scale(SC,SC);x.translate(-ab.x,-ab.y);
    if(o.m)x.transform(...o.m);
    x.lineWidth=s.sw>0?s.sw:0.6;
    if(s.dash==='dash')x.setLineDash([Math.max(s.sw,1)*3,Math.max(s.sw,1)*2]);else x.setLineDash([]);
    x.stroke(o.p);x.restore();
  });
  const d=x.getImageData(0,0,W,H).data;
  const bnd=new Uint8Array(W*H);for(let i=0;i<W*H;i++)bnd[i]=d[i*4+3]>=90?1:0;
  let sx=Math.round((p.x-ab.x)*SC),sy=Math.round((p.y-ab.y)*SC);
  if(sx<0||sy<0||sx>=W||sy>=H)return {err:'out'};
  if(bnd[sy*W+sx]){ // লাইনের ঠিক ওপরে — কাছের ফাঁকা পিক্সেল
    let f=false;for(let r=1;r<=6&&!f;r++)for(let dy=-r;dy<=r&&!f;dy++)for(let dx=-r;dx<=r;dx++){const X=sx+dx,Y=sy+dy;if(X>=0&&Y>=0&&X<W&&Y<H&&!bnd[Y*W+X]){sx=X;sy=Y;f=true;break;}}
    if(!f)return {err:'line'};
  }
  // স্ক্যানলাইন ফ্লাড ফিল
  const reg=new Uint8Array(W*H),stack=[[sx,sy]];let cnt=0;
  while(stack.length){
    let [cx,cy]=stack.pop();
    if(reg[cy*W+cx]||bnd[cy*W+cx])continue;
    let l=cx;while(l>0&&!bnd[cy*W+l-1]&&!reg[cy*W+l-1])l--;
    let r=cx;while(r<W-1&&!bnd[cy*W+r+1]&&!reg[cy*W+r+1])r++;
    for(let i=l;i<=r;i++){reg[cy*W+i]=1;cnt++;}
    for(const ny of [cy-1,cy+1]){
      if(ny<0||ny>=H)continue;
      let inRun=false;
      for(let i=l;i<=r;i++){
        const ok=!reg[ny*W+i]&&!bnd[ny*W+i];
        if(ok&&!inRun){stack.push([i,ny]);inRun=true;}else if(!ok)inRun=false;
      }
    }
  }
  if(cnt<4)return {err:'tiny'};
  // পিক্সেল-ধার ট্রেস (অঞ্চল বামে থাকে)
  const R=(X,Y)=>X>=0&&Y>=0&&X<W&&Y<H&&reg[Y*W+X]===1;
  const next=new Map(); // key(vertex)→[dest vertices]
  const key=(X,Y)=>Y*(W+1)+X;
  const add=(x1,y1,x2,y2)=>{const k=key(x1,y1);const a=next.get(k);const v=[x2,y2];if(a)a.push(v);else next.set(k,[v]);};
  for(let Y=0;Y<H;Y++)for(let X=0;X<W;X++){
    if(!reg[Y*W+X])continue;
    if(!R(X,Y-1))add(X,Y,X+1,Y);       // উপরের ধার →
    if(!R(X+1,Y))add(X+1,Y,X+1,Y+1);   // ডানের ধার ↓
    if(!R(X,Y+1))add(X+1,Y+1,X,Y+1);   // নিচের ধার ←
    if(!R(X-1,Y))add(X,Y+1,X,Y);       // বামের ধার ↑
  }
  const loops=[];
  for(const [k0,arr0] of next){
    while(arr0.length){
      let cx=k0%(W+1),cy=Math.floor(k0/(W+1));const sx0=cx,sy0=cy;
      const pts=[[cx,cy]];let pdx=0,pdy=0,guard=0;
      for(;;){
        const k=key(cx,cy),arr=next.get(k);
        if(!arr||!arr.length)break;
        let pick=0;
        if(arr.length>1){ // সংযোগস্থলে: ডানে ঘোরা বেছে নিই
          let best=-9;
          arr.forEach((v,i)=>{const dx=v[0]-cx,dy=v[1]-cy;const cr=pdx*dy-pdy*dx;const sc=cr>0?2:cr===0?1:0;if(sc>best){best=sc;pick=i;}});
        }
        const v=arr.splice(pick,1)[0];
        pdx=v[0]-cx;pdy=v[1]-cy;cx=v[0];cy=v[1];
        if(cx===sx0&&cy===sy0)break;
        pts.push([cx,cy]);
        if(++guard>3e6)break;
      }
      if(pts.length>=4)loops.push(pts);
    }
  }
  if(!loops.length)return {err:'trace'};
  const out=loops.map(l=>{
    // সরলরেখার মাঝের পয়েন্ট বাদ
    const c=[];for(let i=0;i<l.length;i++){const a=l[(i+l.length-1)%l.length],b=l[i],n=l[(i+1)%l.length];if((b[0]-a[0])*(n[1]-b[1])-(b[1]-a[1])*(n[0]-b[0])!==0)c.push(b);}
    if(c.length<4)return [];
    let m=0,md=-1;for(let i=1;i<c.length;i++){const d=Math.hypot(c[i][0]-c[0][0],c[i][1]-c[0][1]);if(d>md){md=d;m=i;}}
    const A1=rdp(c.slice(0,m+1),0.9),A2=rdp(c.slice(m).concat([c[0]]),0.9);
    const s2=A1.slice(0,-1).concat(A2.slice(0,-1));
    return s2.map(q=>[ab.x+q[0]/SC,ab.y+q[1]/SC]);
  }).filter(l=>l.length>=3);
  return {loops:out,SC};
}
function topFillAt(p){
  const ctx=document.createElement('canvas').getContext('2d');
  for(let i=doc.shapes.length-1;i>=0;i--){
    const s=doc.shapes[i];
    if(!s.vis||SKIP.includes(s.type)||!s.fillOn||s.type==='line')continue;
    const o=pathOf(s);if(!o)continue;
    let q={x:p.x,y:p.y};
    if(o.m){const M=o.m,det=M[0]*M[3]-M[1]*M[2];if(!det)continue;const X=p.x-M[4],Y=p.y-M[5];q={x:(M[3]*X-M[2]*Y)/det,y:(-M[1]*X+M[0]*Y)/det};}
    if(ctx.isPointInPath(o.p,q.x,q.y,o.eo?'evenodd':'nonzero'))return i;
  }
  return -1;
}
function paintAt(p){
  const r=fillRegion(p);
  if(r.err){toast(r.err==='line'?'লাইনের ঠিক ওপরে নয়, ফাঁকা জায়গায় ট্যাপ করুন':r.err==='out'?'আর্টবোর্ডের বাইরে':'এই অংশ রঙ করা গেল না',2200);return;}
  const L=r.loops.filter(l=>l.length>=3);if(!L.length){toast('অংশটি খুব ছোট',1800);return;}
  const nd=l=>l.map(q=>mkNode(q[0],q[1]));
  const ns=base('path',{nodes:nd(L[0]),closed:true,fill:cur.fill,fillOn:true,grad:false,stroke:'#000000',sw:0});
  if(L.length>1)ns.more=L.slice(1).map(l=>({nodes:nd(l),closed:true}));
  ns.name='Live Paint '+ns.id;
  const ti=topFillAt(p);
  if(ti>=0)doc.shapes.splice(ti+1,0,ns);else doc.shapes.unshift(ns);
  selIds=[ns.id];commit();fullRender();
  toast('অংশটি রঙ হয়েছে (নতুন পাথ)',1800);
}
NEWT.paintb=(e,p)=>{paintAt(p);};
window.__paintAt=paintAt;window.__fillRegion=fillRegion;
})();

;
/* ==== pro64.js ==== */
/* pro64: Pattern Maker — সিলেক্ট করা আর্টওয়ার্ক থেকে নিজের টাইল-প্যাটার্ন বানানো, Fill-এ বসানো, স্কেল/ঘোরানো */
(function(){
const $=id=>document.getElementById(id);
const clone=o=>JSON.parse(JSON.stringify(o));
const esc2=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const PATOK=s=>s&&s.fillOn!==false&&s.type!=='line'&&s.type!=='image'&&s.type!=='text'&&s.type!=='sym';

/* ---------- রেন্ডার ---------- */
function tileSvg(P){return (P.shapes||[]).filter(s=>s.vis!==false).map(s=>renderShape(s,true)).join('');}
function tileDefs(P){
  const l=(P.shapes||[]).filter(s=>s.vis!==false&&!(s.pat&&s.pat.t==='custom'));
  try{return window.allDefs(l);}catch(e){return '';}
}
const oldPat=window.patDefs;
window.patDefs=function(list){
  const l=list||doc.shapes.filter(s=>s.vis);
  const cust=l.filter(s=>s.pat&&s.pat.t==='custom'&&s.fillOn&&!s.grad&&s.type!=='image'&&s.type!=='line');
  if(!cust.length)return oldPat(l);
  const rest=l.filter(s=>!cust.includes(s));
  let out=oldPat(rest);const done={};
  cust.forEach(s=>{
    const pid=s.pat.pid,P=doc.pats&&doc.pats[pid];
    if(!P){out+=`<pattern id="p${s.id}" patternUnits="userSpaceOnUse" width="10" height="10"><rect width="10" height="10" fill="${s.fill}"/></pattern>`;return;}
    if(!done[pid]){done[pid]=1;out+=tileDefs(P)+`<g id="pt${pid}">${tileSvg(P)}</g>`;}
    const sc=Math.max(.05,s.pat.sc||1),a=s.pat.a||0;
    out+=`<pattern id="p${s.id}" patternUnits="userSpaceOnUse" width="${num(P.w*sc)}" height="${num(P.h*sc)}" patternTransform="rotate(${num(a)})"><g transform="scale(${num(sc)})"><use href="#pt${pid}"/></g></pattern>`;
  });
  return out;
};

/* ---------- তৈরি ---------- */
function makePattern(opt){
  const sels=getSels().filter(s=>!(s.pat&&s.pat.t==='custom'&&false));
  if(!sels.length){toast('আগে আর্টওয়ার্ক সিলেক্ট করুন',2000);return null;}
  const U=unionBox(sels);if(!U||U.w<1||U.h<1){toast('আর্টওয়ার্ক খুব ছোট',2000);return null;}
  const gap=Math.max(0,+opt.gap||0),w=U.w+gap,h=U.h+gap,brick=opt.layout==='brick';
  doc.pats=doc.pats||{};doc.patN=(doc.patN||0)+1;
  const pid='p'+doc.patN,name=(opt.name||'').trim().slice(0,24)||('Pattern '+doc.patN);
  const order=doc.shapes.filter(s=>sels.includes(s));
  let k=0;
  const copies=(dx,dy)=>order.map(s=>{
    const c=clone(s);delete c.gid;c.vis=true;c.lock=false;delete c.name;
    xformS(c,Tr(dx-U.x+gap/2,dy-U.y+gap/2));
    c.id=-(200000+doc.patN*2000+(k++));return c;
  });
  let shapes,tw=w,th=h;
  if(brick){th=h*2;shapes=copies(0,0).concat(copies(w/2,h),copies(-w/2,h));}
  else shapes=copies(0,0);
  doc.pats[pid]={id:pid,name,w:tw,h:th,shapes};
  if(opt.remove){const set=new Set(sels.map(s=>s.id));doc.shapes=doc.shapes.filter(s=>!set.has(s.id));selIds=[];}
  commit();fullRender();
  return pid;
}
function applyPattern(pid){
  const P=doc.pats&&doc.pats[pid];if(!P)return;
  const t=getSels().filter(s=>s.type!=='image'&&s.type!=='line'&&s.type!=='text'&&s.type!=='sym');
  if(!t.length){toast('Fill-এ বসাতে আগে একটা shape সিলেক্ট করুন',2200);return;}
  t.forEach(s=>{s.pat={t:'custom',pid,sc:1,a:0};s.fillOn=true;s.grad=false;});
  commit();fullRender();toast('প্যাটার্ন বসেছে: '+P.name,1800);
}
function delPattern(pid){
  const used=doc.shapes.some(s=>s.pat&&s.pat.t==='custom'&&s.pat.pid===pid);
  if(used){toast('এই প্যাটার্ন কোথাও ব্যবহার হচ্ছে — আগে সেগুলোর Pattern "None" করুন',3200);return;}
  delete doc.pats[pid];commit();
}

/* ---------- UI ---------- */
function preview(P){
  const id='pv'+P.id;
  return `<svg width="64" height="64" viewBox="0 0 64 64" style="border-radius:8px;background:#fff;flex:none"><defs>${tileDefs(P)}<g id="pt${P.id}x">${tileSvg(P)}</g><pattern id="${id}" patternUnits="userSpaceOnUse" width="${num(P.w*0.6)}" height="${num(P.h*0.6)}"><g transform="scale(.6)"><use href="#pt${P.id}x"/></g></pattern></defs><rect width="64" height="64" fill="url(#${id})"/></svg>`;
}
function sheetUI(){
  const sheet=$('sheet'),modal=$('modal');
  const L=Object.values(doc.pats||{});
  const sel=getSels(),cp=sel.filter(s=>s.pat&&s.pat.t==='custom');
  let h=`<h3>▦ Pattern Maker <button class="mini" id="m-close">✕</button></h3>
  <div class="sec">নতুন প্যাটার্ন (সিলেক্ট করা আর্টওয়ার্ক থেকে)</div>
  <p class="muted" style="margin:0 0 6px">${sel.length?sel.length+'টি অবজেক্ট সিলেক্ট আছে — এগুলো থেকেই একটি টাইল হবে।':'আগে ক্যানভাসে আর্টওয়ার্ক সিলেক্ট করে আবার এখানে আসুন।'}</p>
  <div class="row" style="gap:6px;flex-wrap:wrap;margin-bottom:6px">
    <input type="text" id="pm-name" placeholder="নাম" maxlength="24" style="flex:1;min-width:100px">
    <input type="number" id="pm-gap" value="10" min="0" max="400" style="width:70px" title="টাইলের ফাঁক">
    <select id="pm-lay"><option value="grid">Grid</option><option value="brick">Brick</option></select>
  </div>
  <div class="row" style="gap:6px;margin-bottom:8px"><input type="checkbox" id="pm-rm"><label for="pm-rm">মূল আর্টওয়ার্ক মুছে দিন</label></div>
  <button class="btn pri" id="pm-make" style="width:100%" ${sel.length?'':'disabled'}>✓ প্যাটার্ন তৈরি করুন</button>`;
  h+=`<div class="sec" style="margin-top:12px">আমার প্যাটার্ন</div>`;
  h+=L.length?L.map(P=>`<div class="row" style="gap:8px;align-items:center;margin-bottom:8px">${preview(P)}<span style="flex:1;font-size:13px">${esc2(P.name)}</span><button class="btn sm pri" data-pm-apply="${P.id}">Fill-এ বসান</button><button class="btn sm red" data-pm-del="${P.id}">🗑</button></div>`).join(''):'<p class="muted">এখনো কোনো প্যাটার্ন নেই।</p>';
  if(cp.length){
    const s0=cp[0].pat;
    h+=`<div class="sec" style="margin-top:8px">সিলেক্ট করা shape-এর প্যাটার্ন</div>
    <div class="row" style="gap:8px;align-items:center;margin-bottom:6px"><span style="width:60px;font-size:12px">স্কেল</span><input type="range" id="pm-sc" min="0.2" max="4" step="0.05" value="${s0.sc||1}" style="flex:1"><span id="pm-scv" style="width:40px;font-size:12px">${(s0.sc||1).toFixed(2)}</span></div>
    <div class="row" style="gap:8px;align-items:center;margin-bottom:6px"><span style="width:60px;font-size:12px">ঘোরান</span><input type="range" id="pm-rot" min="0" max="360" step="1" value="${s0.a||0}" style="flex:1"><span id="pm-rotv" style="width:40px;font-size:12px">${Math.round(s0.a||0)}°</span></div>`;
  }
  sheet.innerHTML=h;modal.classList.add('show');
}
function openUI(){
  if(typeof pen!=='undefined'&&pen&&typeof finishPen==='function')finishPen();
  sheetUI();
}
document.addEventListener('click',e=>{
  const t=e.target;if(!t||!t.closest)return;
  const mk=t.closest('#pm-make');
  if(mk){
    const pid=makePattern({name:$('pm-name').value,gap:$('pm-gap').value,layout:$('pm-lay').value,remove:$('pm-rm').checked});
    if(pid){toast('প্যাটার্ন তৈরি: '+doc.pats[pid].name,2000);sheetUI();}
    return;
  }
  const ap=t.closest('[data-pm-apply]');if(ap){applyPattern(ap.dataset.pmApply);sheetUI();return;}
  const dl=t.closest('[data-pm-del]');if(dl){delPattern(dl.dataset.pmDel);sheetUI();return;}
},true);
document.addEventListener('input',e=>{
  const t=e.target;if(!t||(t.id!=='pm-sc'&&t.id!=='pm-rot'))return;
  const cp=getSels().filter(s=>s.pat&&s.pat.t==='custom');
  cp.forEach(s=>{if(t.id==='pm-sc'){s.pat.sc=+t.value;$('pm-scv').textContent=(+t.value).toFixed(2);}else{s.pat.a=+t.value;$('pm-rotv').textContent=Math.round(+t.value)+'°';}});
  render();
},true);
document.addEventListener('change',e=>{const t=e.target;if(t&&(t.id==='pm-sc'||t.id==='pm-rot'))commit();},true);

const pop=$('more-pop'),b=document.createElement('button');b.className='btn sm';b.id='sb-pm';b.textContent='▦ Pattern Maker';
b.addEventListener('click',()=>{if(pop)pop.classList.remove('show');openUI();});(pop||$('selbar')).appendChild(b);
window.__patternMaker={makePattern,applyPattern,openUI};
})();

;
/* ==== pro65.js ==== */
/* pro65: Symbol Sprayer — Symbol বেছে নিয়ে টেনে ছড়িয়ে দিন (ঘনত্ব, ব্যাসার্ধ, সাইজ/ঘোরানো র‍্যান্ডম); Erase মোডে মুছুন */
(function(){
const $=id=>document.getElementById(id);
const esc2=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
TOOLINFO.spray=['Symbol Sprayer','টেনে Symbol ছড়ান — আবার ট্যাপ করলে সেটিংস (Symbol, ঘনত্ব, সাইজ…)'];
ICONS.spray='<rect x="4" y="9" width="8" height="11" rx="2"/><path d="M8 9V5h5"/><circle cx="17" cy="6" r="1"/><circle cx="20" cy="9" r="1"/><circle cx="17" cy="12" r="1"/><circle cx="20" cy="15" r="1"/><circle cx="15" cy="9" r=".6"/>';
const grp=id=>GROUPS.find(g=>g[0]===id);
grp('pen')[2].push('spray');
if(typeof NOBOX_TOOLS!=='undefined'&&!NOBOX_TOOLS.includes('spray'))NOBOX_TOOLS.push('spray');

const DEF={sid:null,mode:'spray',density:4,radius:45,size:100,sizeJ:30,rotJ:180};
let S=Object.assign({},DEF);
try{Object.assign(S,JSON.parse(localStorage.getItem('illustra-spray')||'{}'));}catch(e){}
const save=()=>{try{localStorage.setItem('illustra-spray',JSON.stringify(S));}catch(e){}};
window.__spray=S;

/* ---------- সেটিংস শিট ---------- */
function sheetUI(){
  const L=Object.values(doc.syms||{});
  const sheet=$('sheet'),modal=$('modal');
  if(!L.length){
    sheet.innerHTML=`<h3>Symbol Sprayer <button class="mini" id="m-close">✕</button></h3><p>প্রথমে একটি Symbol বানান: ক্যানভাসে আর্টওয়ার্ক সিলেক্ট করে নিচের "⋯ আরও" থেকে <b>Symbol</b> বানান। তারপর এই টুল আবার চালু করুন।</p>`;
    modal.classList.add('show');return;
  }
  if(!S.sid||!doc.syms[S.sid])S.sid=L[0].id;
  const row=(label,id,min,max,val,unit,step)=>`<div class="row" style="gap:8px;align-items:center;margin-bottom:6px"><span style="width:92px;font-size:12px">${label}</span><input type="range" id="${id}" min="${min}" max="${max}" step="${step||1}" value="${val}" style="flex:1"><span id="${id}v" style="width:46px;font-size:12px">${val}${unit}</span></div>`;
  sheet.innerHTML=`<h3>Symbol Sprayer <button class="mini" id="m-close">✕</button></h3>
  <div class="sec">Symbol</div>
  <div style="display:flex;gap:6px;flex-wrap:wrap;margin-bottom:8px">${L.map(d=>`<button class="btn sm${S.sid===d.id?' pri':''}" data-sp-sym="${d.id}">${esc2(d.name)}</button>`).join('')}</div>
  <div class="sec">মোড</div>
  <div style="display:flex;gap:6px;margin-bottom:8px"><button class="btn sm${S.mode==='spray'?' pri':''}" data-sp-mode="spray">✦ স্প্রে</button><button class="btn sm${S.mode==='erase'?' pri':''}" data-sp-mode="erase">⌫ মুছুন</button></div>
  ${row('ঘনত্ব','sp-den',1,12,S.density,'')}
  ${row('ব্যাসার্ধ','sp-rad',20,140,S.radius,'px')}
  ${row('সাইজ','sp-size',20,300,S.size,'%')}
  ${row('সাইজ র‍্যান্ডম','sp-sj',0,90,S.sizeJ,'%')}
  ${row('ঘোরানো র‍্যান্ডম','sp-rj',0,180,S.rotJ,'°')}
  <button class="btn pri" id="sp-go" style="width:100%;margin-top:6px">✓ শুরু করুন</button>`;
  modal.classList.add('show');
}
document.addEventListener('click',e=>{
  const t=e.target;if(!t||!t.closest)return;
  const a=t.closest('[data-sp-sym]');if(a){S.sid=a.dataset.spSym;save();sheetUI();return;}
  const m=t.closest('[data-sp-mode]');if(m){S.mode=m.dataset.spMode;save();sheetUI();return;}
  if(t.closest('#sp-go')){$('modal').classList.remove('show');return;}
},true);
document.addEventListener('input',e=>{
  const t=e.target;if(!t||!t.id||t.id.slice(0,3)!=='sp-')return;
  const map={'sp-den':['density',''],'sp-rad':['radius','px'],'sp-size':['size','%'],'sp-sj':['sizeJ','%'],'sp-rj':['rotJ','°']}[t.id];if(!map)return;
  S[map[0]]=+t.value;const v=$(t.id+'v');if(v)v.textContent=t.value+map[1];save();
},true);

/* ---------- টুল চালু হলে/আবার ট্যাপে শিট ---------- */
const st0=window.setTool;
window.setTool=function(t){
  const r=st0.apply(this,arguments);
  if(t==='spray')sheetUI();
  return r;
};

/* ---------- স্প্রে ---------- */
let center=null; // symbol bbox কেন্দ্র (I ম্যাট্রিক্সে)
function measure(sid){
  const d=doc.syms&&doc.syms[sid];if(!d)return null;
  const inst=base('sym',{sid,m:[1,0,0,1,0,0],name:d.name});
  doc.shapes.push(inst);render();
  const b=bboxOf(inst);
  doc.shapes=doc.shapes.filter(s=>s!==inst);doc.next=Math.max(1,doc.next-1);
  render();
  return b?{cx:b.x+b.w/2,cy:b.y+b.h/2,w:b.w,h:b.h}:null;
}
function stamp(a,p){
  const d=doc.syms&&doc.syms[S.sid];if(!d)return;
  const R=S.radius/view.z;
  if(S.mode==='erase'){
    const rm=[];
    doc.shapes.forEach(s=>{
      if(s.type!=='sym'||s.lock||!s.vis)return;
      const b=bboxOf(s);if(!b)return;
      if(Math.hypot(b.x+b.w/2-p.x,b.y+b.h/2-p.y)<=R)rm.push(s.id);
    });
    if(rm.length){const set=new Set(rm);doc.shapes=doc.shapes.filter(s=>!set.has(s.id));a.changed=true;render();}
    return;
  }
  if(!a.c)return;
  const n=Math.max(1,Math.round(S.density*(0.6+Math.random()*0.8)));
  for(let i=0;i<n;i++){
    const r=R*Math.sqrt(Math.random()),th=Math.random()*Math.PI*2;
    const px=p.x+r*Math.cos(th),py=p.y+r*Math.sin(th);
    const sc=(S.size/100)*(1+(Math.random()*2-1)*S.sizeJ/100)*a.k;
    const rot=(Math.random()*2-1)*S.rotJ*Math.PI/180,co=Math.cos(rot),si=Math.sin(rot);
    const A=sc*co,B=sc*si,C=-sc*si,D=sc*co;
    const m=[A,B,C,D,px-(A*a.c.cx+C*a.c.cy),py-(B*a.c.cx+D*a.c.cy)];
    const inst=base('sym',{sid:S.sid,m,name:d.name});
    doc.shapes.push(inst);a.added.push(inst.id);
  }
  a.changed=true;render();
}
NEWT.spray=(e,p)=>{
  if(!S.sid||!doc.syms||!doc.syms[S.sid]){sheetUI();return;}
  const c=S.mode==='spray'?measure(S.sid):null;
  // শুরুর সাইজ: Symbol-এর বড় দিক প্রায় 40 ইউনিট স্ক্রিন-স্বাধীন ধরে স্কেল (যাতে খুব বড়/ছোট না হয়)
  const k=c?Math.min(2,Math.max(0.02,(90/view.z/ (Math.max(c.w,c.h)||1)))):1;
  action={type:'spray',last:p,pos:p,c,k,added:[],changed:false,
    cm:(a,q)=>{a.pos=q;if(Math.hypot(q.x-a.last.x,q.y-a.last.y)*view.z>=S.radius*0.35){a.last=q;stamp(a,q);}renderOverlay();},
    cu:a=>{if(a.changed){commit();fullRender();}},
    cr:()=>{}};
  stamp(action,p);renderOverlay();
};
const ro=window.renderOverlay;
window.renderOverlay=function(){
  ro.apply(this,arguments);
  if(!(action&&action.type==='spray'))return;
  const over=$('over');if(!over)return;
  const z=view.z,p=action.pos;
  over.insertAdjacentHTML('beforeend',`<circle cx="${p.x}" cy="${p.y}" r="${S.radius/z}" fill="${S.mode==='erase'?'#ef535022':'#3ea6f01a'}" stroke="${S.mode==='erase'?'#ef5350':'#3ea6f0'}" stroke-width="${1.5/z}" stroke-dasharray="${5/z} ${4/z}" pointer-events="none"/>`);
};
window.__sprayStamp=(p)=>{action={type:'spray',last:p,pos:p,c:measure(S.sid),k:1,added:[],changed:false,cr:()=>{}};stamp(action,p);const a=action;action=null;return a;};
})();

;
/* ==== pro66.js ==== */
/* pro66: টেক্সটের সিলেকশন-বক্স শুধু আসল অক্ষর ধরে (শেষের ফাঁকা স্পেস/খালি লাইন বক্স বড় করবে না) */
(function(){
const old=window.bboxOf;
window.bboxOf=function(s){
  const r=old.apply(this,arguments);
  if(!r||!s||s.type!=='text'||s.tp)return r;
  try{
    const el=document.getElementById('s'+s.id);if(!el)return r;
    const tx=el.querySelectorAll('text');if(!tx.length)return r;
    let x1=1e18,y1=1e18,x2=-1e18,y2=-1e18,any=false;
    const m=s.m;
    const add=(px,py,M)=>{
      let X=px,Y=py;
      if(M){[X,Y]=[M[0]*X+M[2]*Y+M[4],M[1]*X+M[3]*Y+M[5]];}
      if(m){[X,Y]=[m[0]*X+m[2]*Y+m[4],m[1]*X+m[3]*Y+m[5]];}
      x1=Math.min(x1,X);y1=Math.min(y1,Y);x2=Math.max(x2,X);y2=Math.max(y2,Y);
    };
    tx.forEach(T=>{
      const str=T.textContent,n=T.getNumberOfChars();if(!n||n!==str.length)return;
      let a=0;while(a<n&&/\s/.test(str[a]))a++;
      let b=n-1;while(b>=0&&/\s/.test(str[b]))b--;
      if(a>b)return;
      let M=null;
      try{const tl=T.transform.baseVal;if(tl&&tl.numberOfItems){const q=tl.consolidate().matrix;M=[q.a,q.b,q.c,q.d,q.e,q.f];}}catch(e){}
      // মাঝের অক্ষরগুলোর বাইরের প্রান্ত: প্রথম ও শেষ অক্ষরের এক্সটেন্ট
      const ea=T.getExtentOfChar(a),eb=T.getExtentOfChar(b);
      [ea,eb].forEach(e=>{add(e.x,e.y,M);add(e.x+e.width,e.y+e.height,M);add(e.x+e.width,e.y,M);add(e.x,e.y+e.height,M);});
      any=true;
    });
    if(!any||!(x2>x1)||!(y2>y1))return r;
    // নতুন বক্স পুরনোর ভেতরেই থাকতে হবে (অন্য প্রভাব যেমন ক্লিপ ঠিক থাকে)
    const nx=Math.max(x1,r.x),ny=Math.max(y1,r.y),mx=Math.min(x2,r.x+r.w),my=Math.min(y2,r.y+r.h);
    if(mx>nx&&my>ny)return {x:nx,y:ny,w:mx-nx,h:my-ny};
    return r;
  }catch(e){return r;}
};
})();

;
/* ==== pro67.js ==== */
/* pro67: ধাপ ১ — রুলার (টেনে গাইড), পয়েন্টে স্ন্যাপ, লোগো কনস্ট্রাকশন গ্রিড */
(function(){
const NS='http://www.w3.org/2000/svg';
const PHI=1.6180339887;
const main=document.querySelector('main');
const r2=v=>Math.round(v*100)/100;
const gl=()=>{if(!Array.isArray(doc.guides))doc.guides=[];return doc.guides;};
const RW=20;
let rulerOn=false;
try{rulerOn=localStorage.getItem('illustra-ruler')==='1';}catch(e){}

/* ---------- রুলার ---------- */
const mk=(id,css)=>{const c=document.createElement('canvas');c.id=id;c.style.cssText='position:absolute;z-index:6;touch-action:none;display:none;'+css;main.appendChild(c);return c;};
const rt=mk('rl-top','left:'+RW+'px;top:0;height:'+RW+'px;right:0;width:calc(100% - '+RW+'px);cursor:s-resize');
const rl=mk('rl-left','left:0;top:'+RW+'px;width:'+RW+'px;bottom:0;height:calc(100% - '+RW+'px);cursor:e-resize');
const rc=mk('rl-corner','left:0;top:0;width:'+RW+'px;height:'+RW+'px;background:#23233a');
function niceStep(z){const t=[1,2,5,10,20,25,50,100,200,250,500,1000,2000,5000,10000];for(const s of t)if(s*z>=48)return s;return 10000;}
function drawRuler(c,horiz){
  const w=c.clientWidth,h=c.clientHeight;if(!w||!h)return;
  const dpr=window.devicePixelRatio||1;
  if(c.width!==Math.round(w*dpr)||c.height!==Math.round(h*dpr)){c.width=Math.round(w*dpr);c.height=Math.round(h*dpr);}
  const x=c.getContext('2d');x.setTransform(dpr,0,0,dpr,0,0);x.clearRect(0,0,w,h);
  x.fillStyle='#23233a';x.fillRect(0,0,w,h);
  x.strokeStyle='#4a4a6a';x.fillStyle='#b8b8d8';x.font='10px sans-serif';x.lineWidth=1;
  const z=view.z,o=horiz?doc.ax:doc.ay,off=(horiz?view.x:view.y)-(horiz?0:0);
  // স্ক্রিন পজিশন = RW(অফসেট) ... রুলার canvas নিজের শুরু থেকে মাপা
  const base=horiz?(view.x-0):(view.y-0);
  const rect=svg.getBoundingClientRect(),mr=main.getBoundingClientRect();
  const shift=horiz?(rect.left-mr.left-RW):(rect.top-mr.top-RW);
  const len=horiz?w:h,step=niceStep(z),sub=step/5;
  const a0=(-(base+shift))/z,a1=(len-(base+shift))/z;
  const s0=Math.floor((a0-o)/sub)*sub+o,s1=a1;
  x.beginPath();
  for(let v=s0;v<=s1;v+=sub){
    const p=Math.round(v*z+base+shift)+.5;if(p<0||p>len)continue;
    const rel=Math.round((v-o)/sub),major=rel%5===0;
    const len2=major?h*.7:(rel%1===0?h*.3:h*.3);
    if(horiz){x.moveTo(p,h);x.lineTo(p,h-len2);}else{x.moveTo(w,p);x.lineTo(w-len2,p);}
    if(major){
      const label=String(Math.round(v-o));
      if(horiz)x.fillText(label,p+2,9);
      else{x.save();x.translate(9,p-2);x.rotate(-Math.PI/2);x.fillText(label,0,0);x.restore();}
    }
  }
  x.stroke();
  // সিলেকশনের সীমা
  try{const B=unionBox(getSels());if(B){x.fillStyle='rgba(108,92,231,.35)';
    if(horiz){const a=B.x*z+base+shift,b=(B.x+B.w)*z+base+shift;x.fillRect(a,0,Math.max(1,b-a),h);}
    else{const a=B.y*z+base+shift,b=(B.y+B.h)*z+base+shift;x.fillRect(0,a,w,Math.max(1,b-a));}}}catch(e){}
}
function layout(){
  const d=rulerOn?'block':'none';rt.style.display=rl.style.display=rc.style.display=d;
  if(rulerOn){drawRuler(rt,true);drawRuler(rl,false);}
}
/* ক্যানভাস পুরো main জুড়ে — রুলার তার ওপর বসে (ভিউ বদলায় না) */

/* রুলার থেকে টেনে গাইড বানানো */
let rg=null;
const down=horiz=>e=>{
  e.preventDefault();e.stopPropagation();
  try{e.target.setPointerCapture(e.pointerId);}catch(_){}
  const g={a:horiz?'h':'v',p:0};gl().push(g);
  rg={g,horiz,id:e.pointerId,c:e.target};
  mv(e);
};
function mv(e){
  if(!rg||e.pointerId!==rg.id)return;
  const p=toWorld(e);rg.g.p=r2(rg.horiz?p.y:p.x);
  try{renderOverlay();}catch(x){}
}
function up(e){
  if(!rg||e.pointerId!==rg.id)return;
  const {g,horiz}=rg;rg=null;
  const rect=svg.getBoundingClientRect();
  const inside=horiz?(e.clientY>rect.top+RW):(e.clientX>rect.left+RW);
  if(!inside){const i=gl().indexOf(g);if(i>=0)gl().splice(i,1);try{renderOverlay();}catch(x){}}
  else{commit();toast((horiz?'আনুভূমিক':'উল্লম্ব')+' গাইড: '+r2(g.p-(horiz?doc.ay:doc.ax))+' px',1500);}
}
[[rt,true],[rl,false]].forEach(([c,h])=>{c.addEventListener('pointerdown',down(h));c.addEventListener('pointermove',mv);c.addEventListener('pointerup',up);c.addEventListener('pointercancel',up);});

/* ---------- পয়েন্টে স্ন্যাপ ---------- */
function pointCoords(skip){
  const xs=[],ys=[];
  doc.shapes.forEach(s=>{
    if(skip.has(s.id)||!s.vis||s.type==='text'||s.type==='image'||s.type==='group')return;
    try{
      let nodes=null;
      if(s.nodes)nodes=s.nodes;
      if(!nodes)return;
      const m=s.m;
      nodes.forEach(n=>{let X=n.x,Y=n.y;if(m){[X,Y]=[m[0]*X+m[2]*Y+m[4],m[1]*X+m[3]*Y+m[5]];}xs.push(X);ys.push(Y);});
    }catch(e){}
  });
  return {xs,ys};
}

/* ---------- লোগো গ্রিড ---------- */
function lgBox(){
  const sels=getSels();let B=null;
  if(sels.length)B=unionBox(sels);
  if(!B){const m=Math.min(doc.w,doc.h)*.1;B={x:doc.ax+m,y:doc.ay+m,w:doc.w-2*m,h:doc.h-2*m};}
  return {x:B.x,y:B.y,w:B.w,h:B.h};
}
function lgLines(g){ // স্ন্যাপের জন্য রেখার জায়গা
  const xs=[],ys=[];if(!g||!g.on)return {xs,ys};
  const b=g.box,cx=b.x+b.w/2,cy=b.y+b.h/2;
  if(g.type==='square'){for(let i=0;i<=g.n;i++){xs.push(b.x+b.w*i/g.n);ys.push(b.y+b.h*i/g.n);}}
  else if(g.type==='golden'){const a=1/PHI/PHI,c=1/PHI;[0,a,c,1].forEach(t=>{xs.push(b.x+b.w*t);ys.push(b.y+b.h*t);});xs.push(cx);ys.push(cy);}
  else{ // circles
    const r=Math.min(b.w,b.h)/2;xs.push(cx);ys.push(cy);
    for(let k=0;k<g.n;k++){const rr=g.type==='gcircles'?r/Math.pow(PHI,k):r*(g.n-k)/g.n;xs.push(cx-rr,cx+rr);ys.push(cy-rr,cy+rr);}
  }
  return {xs,ys};
}
function lgSvg(g,z){
  const b=g.box,cx=b.x+b.w/2,cy=b.y+b.h/2,sw=1/z,col=g.col||'#ff6bd6';
  const L=(x1,y1,x2,y2,o)=>`<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="${col}" stroke-width="${sw}" ${o?`stroke-opacity="${o}"`:'stroke-opacity=".75"'} pointer-events="none"/>`;
  const C=(r)=>`<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="${col}" stroke-width="${sw}" stroke-opacity=".8" pointer-events="none"/>`;
  let h=`<rect x="${b.x}" y="${b.y}" width="${b.w}" height="${b.h}" fill="none" stroke="${col}" stroke-width="${sw}" stroke-dasharray="${4/z} ${3/z}" stroke-opacity=".6" pointer-events="none"/>`;
  if(g.type==='square'){
    for(let i=1;i<g.n;i++){h+=L(b.x+b.w*i/g.n,b.y,b.x+b.w*i/g.n,b.y+b.h,.45)+L(b.x,b.y+b.h*i/g.n,b.x+b.w,b.y+b.h*i/g.n,.45);}
    h+=L(b.x,b.y,b.x+b.w,b.y+b.h,.5)+L(b.x+b.w,b.y,b.x,b.y+b.h,.5);
  }else if(g.type==='golden'){
    const a=1/PHI/PHI,c=1/PHI;
    [a,c].forEach(t=>{h+=L(b.x+b.w*t,b.y,b.x+b.w*t,b.y+b.h)+L(b.x,b.y+b.h*t,b.x+b.w,b.y+b.h*t);});
    h+=L(b.x,b.y,b.x+b.w,b.y+b.h,.5)+L(b.x+b.w,b.y,b.x,b.y+b.h,.5)+L(cx,b.y,cx,b.y+b.h,.4)+L(b.x,cy,b.x+b.w,cy,.4);
    // সোনালি আয়তক্ষেত্রের ভাগ: বড় বর্গ ছেঁটে ছেঁটে
    let x=b.x,y=b.y,w=b.w,hh=b.h,i=0,s='';
    while(i<6&&w>4&&hh>4){
      if(i%2===0){const q=hh;s+=L(x+q,y,x+q,y+hh,.35);x+=q;w-=q;}
      else{const q=w;s+=L(x,y+q,x+w,y+q,.35);y+=q;hh-=q;}
      i++;if(w<=0||hh<=0)break;
    }
    h+=s;
  }else{
    const r=Math.min(b.w,b.h)/2;
    for(let k=0;k<g.n;k++){const rr=g.type==='gcircles'?r/Math.pow(PHI,k):r*(g.n-k)/g.n;h+=C(rr);}
    h+=L(cx,b.y,cx,b.y+b.h)+L(b.x,cy,b.x+b.w,cy)+L(cx-r,cy-r,cx+r,cy+r,.5)+L(cx+r,cy-r,cx-r,cy+r,.5);
    h+=`<circle cx="${cx}" cy="${cy}" r="${3/z}" fill="${col}" pointer-events="none"/>`;
  }
  return h;
}

/* ---------- ওভারলে ও স্ন্যাপ জোড়া ---------- */
const oldOv=window.renderOverlay;
window.renderOverlay=function(){
  oldOv.apply(this,arguments);
  try{
    const g=doc.lg;
    if(g&&g.on)over.insertAdjacentHTML('afterbegin',lgSvg(g,view.z));
    layout();
  }catch(e){}
};
const oldSP=window.smartPrep;
window.smartPrep=function(a){
  oldSP.apply(this,arguments);
  try{
    const ids=new Set(getSels().map(s=>s.id));
    if(doc.ptSnap){const p=pointCoords(ids);a.cx=(a.cx||[]).concat(p.xs);a.cy=(a.cy||[]).concat(p.ys);}
    const l=lgLines(doc.lg);
    if(l.xs.length){a.cx=(a.cx||[]).concat(l.xs);a.cy=(a.cy||[]).concat(l.ys);}
  }catch(e){}
};
window.addEventListener('resize',()=>{try{renderOverlay();}catch(e){}});
new ResizeObserver(()=>{try{layout();}catch(e){}}).observe(main);

/* ---------- সেটিং শিট ---------- */
const hdr=document.getElementById('b-guides')||document.getElementById('b-snap');
const btn=document.createElement('button');btn.className='ib';btn.id='b-ruler';btn.setAttribute('aria-label','Ruler & Logo grid');btn.textContent='📏';
hdr.insertAdjacentElement('afterend',btn);
const ck=(k,t,on)=>`<div class="row" style="margin:6px 0"><input type="checkbox" data-r67="${k}" ${on?'checked':''}><label style="font-size:13px;color:#e8e8f4">${t}</label></div>`;
const TYPES=[['circles','◎ সমান বৃত্ত'],['gcircles','◉ গোল্ডেন বৃত্ত (φ)'],['square','▦ বর্গ গ্রিড'],['golden','◫ গোল্ডেন রেশিও']];
function sheetUI(){
  const g=doc.lg||{on:false,type:'gcircles',n:5};
  sheet.innerHTML=`<h3>রুলার ও লোগো গ্রিড <button class="mini" id="m-close">✕</button></h3>
  ${ck('ruler','রুলার দেখান (রুলার থেকে টেনে গাইড বানান)',rulerOn)}
  ${ck('pt','অন্য আকারের অ্যাঙ্কর পয়েন্টে স্ন্যাপ',!!doc.ptSnap)}
  <h3 style="font-size:14px;margin-top:10px">লোগো কনস্ট্রাকশন গ্রিড</h3>
  <p class="muted" style="margin:0 0 6px">সিলেক্ট করা অবজেক্টের মাপে বসবে (কিছু সিলেক্ট না থাকলে আর্টবোর্ডে)। এক্সপোর্টে আসবে না, আর অবজেক্ট এতে আটকে যাবে।</p>
  <div class="row" style="flex-wrap:wrap;gap:6px;margin-bottom:8px">${TYPES.map(t=>`<button class="btn sm ${g.on&&g.type===t[0]?'pri':''}" data-lgt="${t[0]}">${t[1]}</button>`).join('')}</div>
  <div class="row" style="margin-bottom:8px"><label style="width:90px">ঘর/বৃত্ত সংখ্যা</label><input type="number" id="lg-n" min="2" max="12" value="${g.n||5}"><button class="btn sm" id="lg-re">↻ আবার বসাও</button></div>
  <div class="row" style="margin-bottom:8px"><label style="width:90px">রং</label><input type="color" id="lg-c" value="${g.col||'#ff6bd6'}" style="width:44px;height:36px;border:0;padding:0;background:none"><button class="btn sm red" id="lg-off" style="margin-left:auto">গ্রিড বন্ধ</button></div>`;
  modal.classList.add('show');
}
btn.onclick=()=>{try{if(pen)finishPen();}catch(e){}sheetUI();};
function place(type){
  const n=Math.max(2,Math.min(12,parseInt(($('lg-n')||{}).value)||5));
  const col=($('lg-c')||{}).value||'#ff6bd6';
  doc.lg={on:true,type:type||(doc.lg&&doc.lg.type)||'gcircles',n,col,box:lgBox()};
  commit();renderOverlay();sheetUI();
}
sheet.addEventListener('click',e=>{
  const t=e.target;if(!t)return;
  if(t.dataset&&t.dataset.lgt){place(t.dataset.lgt);return;}
  if(t.id==='lg-re'){place();return;}
  if(t.id==='lg-off'){if(doc.lg)doc.lg.on=false;commit();renderOverlay();sheetUI();return;}
});
sheet.addEventListener('change',e=>{
  const t=e.target;if(!t)return;
  if(t.dataset&&t.dataset.r67==='ruler'){rulerOn=t.checked;try{localStorage.setItem('illustra-ruler',rulerOn?'1':'0');}catch(x){}renderOverlay();}
  else if(t.dataset&&t.dataset.r67==='pt'){doc.ptSnap=t.checked;commit();}
  else if(t.id==='lg-c'&&doc.lg){doc.lg.col=t.value;renderOverlay();}
  else if(t.id==='lg-n'&&doc.lg&&doc.lg.on){place();}
});

window.__logoGrid={lgLines,pointCoords,drawRuler,place,get rulerOn(){return rulerOn;},set rulerOn(v){rulerOn=v;layout();}};
setTimeout(()=>{try{layout();}catch(e){}},300);
})();

;
/* ==== pro68.js ==== */
/* pro68: ধাপ ২ — লোগো টাইপোগ্রাফি: জোড়া-অক্ষরের কার্নিং (kn), অটো অপটিক্যাল কার্নিং, পাথ-টেক্সট অফসেট/মাঝে, ফন্ট তুলনা */
(function(){
const $=id=>document.getElementById(id);
const BN=/[ঀ-৿]/;
const sel1=()=>{const s=getSel();return s&&s.type==='text'?s:null;};
const selSet=()=>{try{return window.__ttSelSet?window.__ttSelSet():new Set();}catch(e){return new Set();}};

/* ---------- কার্নিং UI: অক্ষর-এডিট ট্যাবে ---------- */
const oldBody=window.bodyTouch;
window.bodyTouch=function(){
  let h=oldBody.apply(this,arguments);
  const s=sel1();if(!s||s.tp)return h;
  const S=selSet(),c=S.size?((s.cs&&s.cs[[...S][0]])||{}):{};
  const kn=Math.round(c.kn||0);
  let k=`<div class="row full" style="margin-top:8px;font-weight:600">↔ কার্নিং (বাঁ পাশের অক্ষর থেকে দূরত্ব)</div>`;
  if(S.size){
    k+=`<div class="row"><label>Kern</label><input type="range" data-t2="kn" data-mul="1" min="-300" max="600" step="5" value="${kn}"><span class="v">${kn}</span></div>
    <div class="acts full"><button class="btn sm" data-t68="kn-10">−10</button><button class="btn sm" data-t68="kn-1">−1</button><button class="btn sm" data-t68="kn0">০</button><button class="btn sm" data-t68="kn+1">＋1</button><button class="btn sm" data-t68="kn+10">＋10</button></div>
    <div class="muted full">১ = ফন্ট-সাইজের ১/১০০০। এই অক্ষর ও তার পরের সব অক্ষর সরবে।</div>`;
  }else k+=`<div class="muted full">কার্নিং বদলাতে আগে উপরে একটি অক্ষর সিলেক্ট করুন।</div>`;
  k+=`<div class="acts full"><button class="btn sm pri" data-t68="auto">✨ অটো অপটিক্যাল কার্নিং</button><button class="btn sm" data-t68="kreset">কার্নিং মুছুন</button></div>
  <div class="muted full">অটো: সব অক্ষর জোড়ার ফাঁকা জায়গা চোখে সমান দেখাবে এমনভাবে ঠিক করে (শুধু ইংরেজি/ল্যাটিন)।</div>`;
  return h+k;
};

/* ---------- কার্নিং যোগ হলে লেখার চওড়া ঠিক রাখা ---------- */
const oldTW=window.textW;
window.textW=function(s){
  if(!s||!s.cs||!Object.keys(s.cs).some(k=>s.cs[k]&&s.cs[k].kn))return oldTW.apply(this,arguments);
  let W=0,idx=0;
  String(s.text).split('\n').forEach(l=>{
    let w=oldTW.call(this,Object.assign({},s,{text:l,cs:undefined}));
    for(let j=0;j<l.length;j++){const c=s.cs[idx+j];if(c&&c.kn)w+=c.kn*s.size/1000;}
    W=Math.max(W,w);idx+=l.length+1;
  });
  return W;
};

/* ---------- অপটিক্যাল কার্নিং ---------- */
const FS=100,CAP=30;
const prC=new Map();
function fontStr(s){
  return `${s.fi?'italic ':''}${s.fw&&s.fw!=='normal'?s.fw+' ':''}${FS}px ${ffam(s.font)}`;
}
function profile(ch,font){
  const key=ch+'|'+font;if(prC.has(key))return prC.get(key);
  const W=FS*3,H=FS*2,cv=document.createElement('canvas');cv.width=W;cv.height=H;
  const x=cv.getContext('2d',{willReadFrequently:true});x.font=font;x.textBaseline='alphabetic';x.fillStyle='#000';
  const adv=x.measureText(ch).width;x.fillText(ch,FS,FS*1.4);
  const d=x.getImageData(0,0,W,H).data;
  const l=new Float32Array(H).fill(NaN),r=new Float32Array(H).fill(NaN);let top=-1,bot=-1;
  for(let y=0;y<H;y++){let a=-1,b=-1;for(let xx=0;xx<W;xx++){if(d[(y*W+xx)*4+3]>60){if(a<0)a=xx;b=xx+1;}}
    if(a>=0){l[y]=a-FS;r[y]=b-FS;if(top<0)top=y;bot=y;}}
  const o={adv,l,r,top,bot,x};prC.set(key,o);return o;
}
function pairGap(a,b,font,ls){
  const A=profile(a,font),B=profile(b,font);
  if(A.top<0||B.top<0)return null;
  const x=A.x;x.font=font;
  const kernAdj=x.measureText(a+b).width-A.adv-B.adv;
  const y0=Math.min(A.top,B.top),y1=Math.max(A.bot,B.bot);let sum=0,n=0;
  for(let y=y0;y<=y1;y++){
    let g=CAP;
    if(!isNaN(A.r[y])&&!isNaN(B.l[y]))g=Math.min(CAP,(A.adv-A.r[y])+B.l[y]+kernAdj+(ls||0)*FS/100);
    sum+=g;n++;
  }
  return n?sum/n:null;
}
function autoKern(s){
  const text=String(s.text);
  if(BN.test(text)){toast('অটো কার্নিং শুধু ইংরেজি/ল্যাটিন অক্ষরে',2200);return 0;}
  const font=fontStr(s);
  const ls=(s.ls||0)*(FS/(s.size||FS));
  const info=[];let idx=0;
  text.split('\n').forEach(ln=>{
    const cs=[...ln];let pos=0;
    for(let i=0;i<cs.length-1;i++){
      const a=cs[i],b=cs[i+1];
      if(/\s/.test(a)||/\s/.test(b)){pos+=a.length;continue;}
      const g=pairGap(a,b,font,ls);
      if(g!=null)info.push({idx:idx+pos+a.length,g});
      pos+=a.length;
    }
    idx+=ln.length+1;
  });
  if(!info.length)return 0;
  const gs=info.map(o=>o.g).sort((p,q)=>p-q),target=gs[Math.floor(gs.length/2)];
  s.cs=s.cs||{};
  // আগের সব kn মুছে নতুন করে বসাই
  Object.keys(s.cs).forEach(k=>{if(s.cs[k]&&s.cs[k].kn!=null){delete s.cs[k].kn;if(!Object.keys(s.cs[k]).length)delete s.cs[k];}});
  let n=0;
  info.forEach(o=>{
    let kn=Math.round((target-o.g)/FS*1000/5)*5;kn=Math.max(-300,Math.min(300,kn));
    if(!kn)return;
    s.cs[o.idx]=Object.assign({},s.cs[o.idx]||{},{kn});n++;
  });
  if(!Object.keys(s.cs).length)delete s.cs;
  return n;
}
window.__autoKern={autoKern,pairGap,profile,fontStr};

function nudge(s,d){
  const S=selSet();if(!S.size)return;
  s.cs=s.cs||{};
  S.forEach(i=>{
    const o=Object.assign({},s.cs[i]||{});
    o.kn=d===0?0:Math.max(-300,Math.min(600,Math.round((o.kn||0)+d)));
    if(!o.kn)delete o.kn;
    if(Object.keys(o).length)s.cs[i]=o;else delete s.cs[i];
  });
  if(!Object.keys(s.cs).length)delete s.cs;
}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-t68]');if(!t)return;
  const s=sel1();if(!s)return;
  e.stopPropagation();
  const k=t.dataset.t68;
  if(k==='auto'){const n=autoKern(s);commit();render();renderProps();if(n)toast('✨ '+n+'টি জোড়ায় কার্নিং বসানো হয়েছে',2000);else if(!BN.test(s.text))toast('সবগুলো জোড়া আগে থেকেই সমান',1800);return;}
  if(k==='kreset'){if(s.cs){Object.keys(s.cs).forEach(i=>{if(s.cs[i]&&s.cs[i].kn!=null){delete s.cs[i].kn;if(!Object.keys(s.cs[i]).length)delete s.cs[i];}});if(!Object.keys(s.cs).length)delete s.cs;}commit();render();renderProps();return;}
  const m={'kn-10':-10,'kn-1':-1,'kn0':0,'kn+1':1,'kn+10':10}[k];
  if(m!==undefined){nudge(s,m);commit();render();renderProps();}
},true);

/* ---------- পাথের উপর লেখা: মাঝে + উঁচু-নিচু ---------- */
const oldTE=window.textEl;
window.textEl=function(s,a){
  let r=oldTE.apply(this,arguments);
  if(s&&s.tp&&typeof r==='string'&&(s.tpd||s.tpm)){
    if(s.tpm)r=r.replace('<text ','<text text-anchor="middle" ');
    if(s.tpd)r=r.replace(/(<textPath[^>]*>)/,`$1<tspan dy="${-s.tpd}">`).replace('</textPath>','</tspan></textPath>');
  }
  return r;
};
const oldTypo=window.typoUI;
window.typoUI=function(s){
  let h=oldTypo(s);
  if(s.tp){
    h+=rng('Path offset ↕','tpd',-80,80,1,s.tpd||0)
     +`<div class="row"><input type="checkbox" data-k="tpm" ${s.tpm?'checked':''}><label>মাঝখানে বসাও (Path start = কেন্দ্র)</label></div>`;
  }
  h+=`<div class="row full"><button class="btn sm" data-t68="fonts">Aa ফন্ট তুলনা (সব ফন্টে দেখুন)</button></div>`;
  return h;
};

/* ---------- ফন্ট তুলনা ---------- */
const GEN=['sans-serif','serif','monospace','cursive','fantasy'];
function fontList(){return GEN.concat((doc.fonts||[]).map(f=>f.name).filter(n=>!GEN.includes(n)));}
const esc=t=>String(t).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
let fcId=null;
function fontSheet(){
  const s=sel1();if(!s)return;fcId=s.id;
  const txt=String(s.text).split('\n')[0].slice(0,24)||'Logo';
  const rows=fontList().map(f=>`<div data-t68f="${esc(f)}" style="padding:10px 12px;margin:4px 0;border-radius:12px;background:${s.font===f?'#3a3370':'#222233'};cursor:pointer">
    <div style="font-size:11px;color:#a9a9c8;margin-bottom:2px">${esc(f)}${s.font===f?' ✓':''}</div>
    <div style="font-family:${esc(ffam(f))};font-size:30px;line-height:1.15;color:#fff;overflow:hidden;white-space:nowrap;text-overflow:ellipsis;${s.fw&&s.fw!=='normal'?'font-weight:'+s.fw+';':''}${s.fi?'font-style:italic;':''}">${esc(txt)}</div></div>`).join('');
  $('sheet').innerHTML=`<h3>ফন্ট তুলনা <button class="mini" id="m-close">✕</button></h3><p class="muted" style="margin:0 0 6px">যেটায় ট্যাপ করবেন সেই ফন্ট বসবে। নতুন ফন্ট যোগ করতে: Text → ফন্ট যোগ করুন।</p>${rows}`;
  $('modal').classList.add('show');
}
document.addEventListener('click',e=>{
  const t=e.target.closest&&e.target.closest('[data-t68f]');
  if(t){const s=byId(fcId);if(s){s.font=t.dataset.t68f;commit();fullRender();try{renderProps();}catch(x){}fontSheet();}return;}
  const b=e.target.closest&&e.target.closest('[data-t68="fonts"]');
  if(b){e.stopPropagation();fontSheet();}
},true);
})();

;
/* ==== pro69.js ==== */
/* pro69: ধাপ ৩ — আকৃতি ল্যাব: নিখুঁত Offset Path (গোল কোণা, জটিল/খোলা পাথেও), নিখুঁত Outline Stroke, Simplify Path
   পদ্ধতি: আকার → মাস্ক → দূরত্বের ম্যাপ (SDF) → কনট্যুর → কোণা চিনে Bézier কার্ভ-ফিট (Schneider) */
(function(){
const $=id=>document.getElementById(id);
const INF=1e10;
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,k)=>[a[0]*k,a[1]*k];
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1],len=a=>Math.hypot(a[0],a[1]);
const norm=a=>{const l=len(a)||1;return [a[0]/l,a[1]/l];};

/* ================= Schneider curve fit ================= */
function bez(b,t){const u=1-t;return [u*u*u*b[0][0]+3*u*u*t*b[1][0]+3*u*t*t*b[2][0]+t*t*t*b[3][0],u*u*u*b[0][1]+3*u*u*t*b[1][1]+3*u*t*t*b[2][1]+t*t*t*b[3][1]];}
function bez1(b,t){const u=1-t;return [3*u*u*(b[1][0]-b[0][0])+6*u*t*(b[2][0]-b[1][0])+3*t*t*(b[3][0]-b[2][0]),3*u*u*(b[1][1]-b[0][1])+6*u*t*(b[2][1]-b[1][1])+3*t*t*(b[3][1]-b[2][1])];}
function bez2(b,t){const u=1-t;return [6*u*(b[2][0]-2*b[1][0]+b[0][0])+6*t*(b[3][0]-2*b[2][0]+b[1][0]),6*u*(b[2][1]-2*b[1][1]+b[0][1])+6*t*(b[3][1]-2*b[2][1]+b[1][1])];}
function chord(d,f,l){const u=[0];for(let i=f+1;i<=l;i++)u.push(u[u.length-1]+len(sub(d[i],d[i-1])));const T=u[u.length-1]||1;return u.map(v=>v/T);}
function genBez(d,f,l,u,t1,t2){
  const p0=d[f],p3=d[l];let c00=0,c01=0,c11=0,x0=0,x1=0;
  for(let i=0;i<u.length;i++){
    const t=u[i],s=1-t,b0=s*s*s,b1=3*t*s*s,b2=3*t*t*s,b3=t*t*t;
    const A1=mul(t1,b1),A2=mul(t2,b2);
    c00+=dot(A1,A1);c01+=dot(A1,A2);c11+=dot(A2,A2);
    const tmp=sub(d[f+i],add(mul(p0,b0+b1),mul(p3,b2+b3)));
    x0+=dot(A1,tmp);x1+=dot(A2,tmp);
  }
  const det=c00*c11-c01*c01;let aL=0,aR=0;
  if(Math.abs(det)>1e-12){aL=(x0*c11-x1*c01)/det;aR=(c00*x1-c01*x0)/det;}
  const seg=len(sub(p3,p0)),eps=1e-6*seg;
  if(Math.abs(det)<=1e-12||aL<eps||aR<eps){aL=aR=seg/3;}
  return [p0,add(p0,mul(t1,aL)),add(p3,mul(t2,aR)),p3];
}
function reparam(d,f,l,u,b){
  return u.map((t,i)=>{
    const P=d[f+i],Q=bez(b,t),Q1=bez1(b,t),Q2=bez2(b,t),df=sub(Q,P);
    const num=dot(df,Q1),den=dot(Q1,Q1)+dot(df,Q2);
    return den===0?t:Math.max(0,Math.min(1,t-num/den));
  });
}
function maxErr(d,f,l,b,u){let m=0,at=Math.floor((f+l)/2);for(let i=1;i<u.length-1;i++){const e=len(sub(bez(b,u[i]),d[f+i]));if(e>m){m=e;at=f+i;}}return [m,at];}
function fitCubic(d,f,l,t1,t2,tol,out,depth){
  if(l-f===1){const g=len(sub(d[l],d[f]))/3;out.push([d[f],add(d[f],mul(t1,g)),add(d[l],mul(t2,g)),d[l]]);return;}
  let u=chord(d,f,l),b=genBez(d,f,l,u,t1,t2),[e,at]=maxErr(d,f,l,b,u);
  if(e<tol){out.push(b);return;}
  if(e<tol*4){
    for(let i=0;i<12;i++){u=reparam(d,f,l,u,b);b=genBez(d,f,l,u,t1,t2);[e,at]=maxErr(d,f,l,b,u);if(e<tol){out.push(b);return;}}
  }
  if(at<=f)at=f+1;if(at>=l)at=l-1;
  if((depth||0)>40){out.push(b);return;}
  const tc=norm(sub(d[at-1],d[at+1]));
  fitCubic(d,f,at,t1,tc,tol,out,(depth||0)+1);
  fitCubic(d,at,l,mul(tc,-1),t2,tol,out,(depth||0)+1);
}
function fitPiece(pts,t1,t2,tol){
  const out=[];
  if(pts.length<2)return out;
  if(pts.length===2){out.push([pts[0],pts[0],pts[1],pts[1]]);return out;} // সোজা রেখা
  { // সব বিন্দু একই সোজা রেখার কাছে হলে সোজা সেগমেন্ট
    const A=pts[0],B=pts[pts.length-1],dx=B[0]-A[0],dy=B[1]-A[1],L=Math.hypot(dx,dy);
    if(L>0){let mx=0;for(let i=1;i<pts.length-1;i++){mx=Math.max(mx,Math.abs((pts[i][0]-A[0])*dy-(pts[i][1]-A[1])*dx)/L);}
      if(mx<tol*.6){out.push([A,A,B,B]);return out;}}
  }
  fitCubic(pts,0,pts.length-1,t1,t2,tol,out,0);
  // সোজা-সোজা সেগমেন্ট হলে হ্যান্ডেল শূন্য রাখি
  return out;
}

/* ================= কনট্যুর (লুপ) → নোড ================= */
function cornerIdx(P,m,deg){
  const n=P.length,ang=new Float32Array(n);
  for(let i=0;i<n;i++){
    const a=sub(P[i],P[(i-m+n*4)%n]),b=sub(P[(i+m)%n],P[i]);
    const la=len(a),lb=len(b);if(!la||!lb){ang[i]=0;continue;}
    ang[i]=Math.acos(Math.max(-1,Math.min(1,dot(a,b)/(la*lb))))*180/Math.PI;
  }
  const c=[];
  for(let i=0;i<n;i++){
    if(ang[i]<deg)continue;let ok=true;
    for(let j=1;j<=m&&ok;j++){const p=ang[(i-j+n)%n],q=ang[(i+j)%n];if(p>ang[i]||q>=ang[i])ok=false;}
    if(ok)c.push(i);
  }
  return c;
}
function segsToNodes(segs,closed){
  const S=segs.length,nodes=[];
  for(let j=0;j<S;j++){
    const s=segs[j],pr=closed?segs[(j-1+S)%S]:(j>0?segs[j-1]:null);
    nodes.push({x:s[0][0],y:s[0][1],ix:pr?pr[2][0]:s[0][0],iy:pr?pr[2][1]:s[0][1],ox:s[1][0],oy:s[1][1],smooth:false});
  }
  if(!closed&&S){const l=segs[S-1];nodes.push({x:l[3][0],y:l[3][1],ix:l[2][0],iy:l[2][1],ox:l[3][0],oy:l[3][1],smooth:false});}
  return nodes;
}
function fitLoop(P,k,tol,deg){
  const n=P.length;if(n<4)return null;
  const m=Math.max(2,Math.round(1.5*k));
  const cs=cornerIdx(P,m,deg||38);
  const segs=[];
  if(!cs.length){
    const t1=norm(sub(P[m%n],P[(n-m)%n]));
    const pts=P.concat([P[0]]);
    fitPiece(pts,t1,mul(t1,-1),tol).forEach(s=>segs.push(s));
  }else{
    for(let a=0;a<cs.length;a++){
      const i=cs[a],j=cs[(a+1)%cs.length];
      const pts=[];let q=i;pts.push(P[q]);
      do{q=(q+1)%n;pts.push(P[q]);}while(q!==j);
      if(cs.length===1&&pts.length<3)return null;
      const L=pts.length,mm=Math.min(m,L-1);
      const t1=norm(sub(pts[mm],pts[0])),t2=norm(sub(pts[L-1-mm],pts[L-1]));
      fitPiece(pts,t1,t2,tol).forEach(s=>segs.push(s));
    }
  }
  return segs.length?segsToNodes(segs,true):null;
}

/* ================= SDF + মার্চিং স্কোয়ার ================= */
function edt(mask,W,H,target){
  const f=new Float32Array(W*H);for(let i=0;i<f.length;i++)f[i]=mask[i]===target?0:INF;
  const N=Math.max(W,H),col=new Float64Array(N),d=new Float64Array(N),v=new Int32Array(N),z=new Float64Array(N+1);
  const run=n=>{
    let k=0;v[0]=0;z[0]=-INF*10;z[1]=INF*10;
    for(let q=1;q<n;q++){
      let s=((col[q]+q*q)-(col[v[k]]+v[k]*v[k]))/(2*q-2*v[k]);
      while(s<=z[k]){k--;s=((col[q]+q*q)-(col[v[k]]+v[k]*v[k]))/(2*q-2*v[k]);}
      k++;v[k]=q;z[k]=s;z[k+1]=INF*10;
    }
    k=0;for(let q=0;q<n;q++){while(z[k+1]<q)k++;d[q]=(q-v[k])*(q-v[k])+col[v[k]];}
  };
  for(let x=0;x<W;x++){for(let y=0;y<H;y++)col[y]=f[y*W+x];run(H);for(let y=0;y<H;y++)f[y*W+x]=d[y];}
  for(let y=0;y<H;y++){for(let x=0;x<W;x++)col[x]=f[y*W+x];run(W);for(let x=0;x<W;x++)f[y*W+x]=d[x];}
  return f;
}
function sdf(mask,W,H){
  const dOut=edt(mask,W,H,1),dIn=edt(mask,W,H,0);
  const s=new Float32Array(W*H);
  for(let i=0;i<s.length;i++)s[i]=mask[i]?-(Math.sqrt(dIn[i])-.5):(Math.sqrt(dOut[i])-.5);
  return s;
}
function contours(s,W,H,L){
  const adj=new Map(),pos=new Map();
  const ptH=(x,y)=>{const a=s[y*W+x],b=s[y*W+x+1],t=(L-a)/(b-a);return [x+t+.5,y+.5];};
  const ptV=(x,y)=>{const a=s[y*W+x],b=s[(y+1)*W+x],t=(L-a)/(b-a);return [x+.5,y+t+.5];};
  const link=(e1,e2)=>{for(const [p,q] of [[e1,e2],[e2,e1]]){const a=adj.get(p);if(a)a.push(q);else adj.set(p,[q]);}};
  const eid={H:(x,y)=>(y*W+x)*2,V:(x,y)=>(y*W+x)*2+1};
  const addPos=(id,fn)=>{if(!pos.has(id))pos.set(id,fn());};
  for(let y=0;y<H-1;y++)for(let x=0;x<W-1;x++){
    const tl=s[y*W+x]<L,tr=s[y*W+x+1]<L,br=s[(y+1)*W+x+1]<L,bl=s[(y+1)*W+x]<L;
    if(tl===tr&&tr===br&&br===bl)continue;
    const E=[];
    if(tl!==tr){const id=eid.H(x,y);addPos(id,()=>ptH(x,y));E.push(['t',id]);}
    if(tr!==br){const id=eid.V(x+1,y);addPos(id,()=>ptV(x+1,y));E.push(['r',id]);}
    if(bl!==br){const id=eid.H(x,y+1);addPos(id,()=>ptH(x,y+1));E.push(['b',id]);}
    if(tl!==bl){const id=eid.V(x,y);addPos(id,()=>ptV(x,y));E.push(['l',id]);}
    if(E.length===2)link(E[0][1],E[1][1]);
    else if(E.length===4){
      const c=(s[y*W+x]+s[y*W+x+1]+s[(y+1)*W+x+1]+s[(y+1)*W+x])/4<L;
      const g=k=>E.find(e=>e[0]===k)[1];
      // কেন্দ্রের উল্টো অবস্থার কোণাগুলো আলাদা হয়
      const oppTL=(tl!==c);
      if(oppTL){link(g('t'),g('l'));link(g('r'),g('b'));}else{link(g('t'),g('r'));link(g('b'),g('l'));}
    }
  }
  const seen=new Set(),loops=[];
  for(const [start] of adj){
    if(seen.has(start))continue;
    const loop=[];let prev=-1,cur=start,guard=0;
    while(!seen.has(cur)&&guard++<5e6){
      seen.add(cur);loop.push(pos.get(cur));
      const nb=adj.get(cur);if(!nb)break;
      const nx=nb[0]!==prev&&!seen.has(nb[0])?nb[0]:(nb.length>1&&nb[1]!==prev&&!seen.has(nb[1])?nb[1]:-1);
      if(nx<0)break;prev=cur;cur=nx;
    }
    if(loop.length>=4)loops.push(loop);
  }
  return loops;
}

/* ================= আকার → মাস্ক ================= */
function subpaths(s){
  const c=JSON.parse(JSON.stringify(s));
  if(c.type==='text'||c.type==='image'||c.type==='sym')return null;
  toPath(c);if(!c.nodes)return null;
  const m=c.m;const T=p=>m?[m[0]*p[0]+m[2]*p[1]+m[4],m[1]*p[0]+m[3]*p[1]+m[5]]:p;
  const subs=[{nodes:c.nodes,closed:c.closed},...(c.more||[])];
  return {subs:subs.map(sb=>({pts:flatNodes(sb.nodes,sb.closed).map(T),closed:sb.closed})),scale:m?Math.sqrt(Math.abs(m[0]*m[3]-m[1]*m[2]))||1:1};
}
const CAPN=1800;
function setup(subs,margin,maxK){
  let x0=1e18,y0=1e18,x1=-1e18,y1=-1e18;
  subs.forEach(sb=>sb.pts.forEach(p=>{x0=Math.min(x0,p[0]);y0=Math.min(y0,p[1]);x1=Math.max(x1,p[0]);y1=Math.max(y1,p[1]);}));
  x0-=margin;y0-=margin;x1+=margin;y1+=margin;
  const w=x1-x0,h=y1-y0;
  let k=Math.min(maxK||4,(CAPN-12)/Math.max(w,h));
  const pad=6,W=Math.ceil(w*k)+pad*2,H=Math.ceil(h*k)+pad*2;
  return {k,W,H,ox:x0-pad/k,oy:y0-pad/k};
}
function maskOf(G,draw){
  const cv=document.createElement('canvas');cv.width=G.W;cv.height=G.H;
  const x=cv.getContext('2d',{willReadFrequently:true});x.fillStyle='#000';x.strokeStyle='#000';
  x.setTransform(G.k,0,0,G.k,-G.ox*G.k,-G.oy*G.k);
  draw(x);
  const d=x.getImageData(0,0,G.W,G.H).data,m=new Uint8Array(G.W*G.H);
  for(let i=0;i<m.length;i++)m[i]=d[i*4+3]>127?1:0;
  return m;
}
const pathOf=subs=>{const p=new Path2D();subs.forEach(sb=>{sb.pts.forEach((q,i)=>i?p.lineTo(q[0],q[1]):p.moveTo(q[0],q[1]));if(sb.closed)p.closePath();});return p;};
function loopsToShape(loops,G,tol){
  const out=[];
  loops.forEach(lp=>{
    const P=lp.map(q=>[q[0]/G.k+G.ox,q[1]/G.k+G.oy]);
    const nodes=fitLoop(P,G.k,tol,38);
    if(nodes&&nodes.length>=2)out.push(nodes);
  });
  return out;
}
function build(src,loops,G,fillFrom,name){
  const lst=loopsToShape(loops,G,Math.max(.12,.25));
  if(!lst.length)return null;
  const ns=base('path',{nodes:lst[0],closed:true});
  if(lst.length>1)ns.more=lst.slice(1).map(n=>({nodes:n,closed:true}));
  ['fill','fill2','grad','fillOn','op','bl','bm','shOn','shc','shx','shy','shb','sho'].forEach(k=>{if(src[k]!==undefined)ns[k]=JSON.parse(JSON.stringify(src[k]));});
  if(src.gs)ns.gs=JSON.parse(JSON.stringify(src.gs));
  ns.name=name;
  if(fillFrom==='stroke'){ns.fill=src.stroke;ns.fillOn=true;ns.grad=false;delete ns.gs;ns.sw=0;}
  else{['stroke','sw','dash','cap','join'].forEach(k=>{if(src[k]!==undefined)ns[k]=src[k];});}
  return ns;
}

/* ================= অপারেশন ================= */
function offsetShape(s,d){
  const sp=subpaths(s);if(!sp)return null;
  const closed=sp.subs.filter(b=>b.closed&&b.pts.length>2),open=sp.subs.filter(b=>!b.closed&&b.pts.length>1);
  const D=Math.abs(d);
  if(!closed.length&&!open.length)return null;
  if(!closed.length){ // খোলা পাথ: দুই পাশে d দূরত্বের আউটলাইন
    const G=setup(open,D+2);
    const m=maskOf(G,x=>{x.lineWidth=2*D;x.lineJoin='round';x.lineCap='round';x.stroke(pathOf(open));});
    return build(s,contours(sdf(m,G.W,G.H),G.W,G.H,0),G,'fill',(s.name||'Path')+' offset');
  }
  const G=setup(closed,D+2);
  const m=maskOf(G,x=>{x.fill(pathOf(closed),'evenodd');});
  const lv=d*G.k;
  return build(s,contours(sdf(m,G.W,G.H),G.W,G.H,lv),G,'fill',(s.name||'Path')+' offset');
}
function outlineShape(s){
  if(!(s.sw>0))return null;
  const sp=subpaths(s);if(!sp)return null;
  const sw=Math.max(s.sw,1)*sp.scale;
  const subs=sp.subs.filter(b=>b.pts.length>1);if(!subs.length)return null;
  const G=setup(subs,sw*3);
  const cap=s.dash==='dot'?'round':(s.cap||'round');
  const m=maskOf(G,x=>{
    x.lineWidth=sw;x.lineJoin=s.join||'round';x.lineCap=cap;x.miterLimit=4;
    if(s.dash==='dash')x.setLineDash([sw*3,sw*2]);else if(s.dash==='dot')x.setLineDash([.01,sw*2]);
    x.stroke(pathOf(subs));
  });
  return build(s,contours(sdf(m,G.W,G.H),G.W,G.H,0),G,'stroke',(s.name||'Path')+' outline');
}
function simplifyNodes(nodes,closed,tol){
  const n=nodes.length;if(n<3)return nodes;
  const tan=(i)=>{ // নোডের ইন/আউট দিকের কোণ দেখে কোণা চিনি
    const a=nodes[i],p=nodes[(i-1+n)%n],q=nodes[(i+1)%n];
    let vi=[a.x-a.ix,a.y-a.iy],vo=[a.ox-a.x,a.oy-a.y];
    if(!len(vi))vi=[a.x-p.x,a.y-p.y];if(!len(vo))vo=[q.x-a.x,q.y-a.y];
    const l1=len(vi),l2=len(vo);if(!l1||!l2)return 180;
    return Math.acos(Math.max(-1,Math.min(1,dot(vi,vo)/(l1*l2))))*180/Math.PI;
  };
  const corner=nodes.map((_,i)=>(!closed&&(i===0||i===n-1))||tan(i)>18);
  const segPts=(i)=>{ // নোড i থেকে i+1 পর্যন্ত নমুনা বিন্দু (শেষ বাদে)
    const a=nodes[i],b=nodes[(i+1)%n],straight=a.ox===a.x&&a.oy===a.y&&b.ix===b.x&&b.iy===b.y,st=straight?1:32,o=[];
    for(let k=0;k<st;k++){const t=k/st,u=1-t;o.push([u*u*u*a.x+3*u*u*t*a.ox+3*u*t*t*b.ix+t*t*t*b.x,u*u*u*a.y+3*u*u*t*a.oy+3*u*t*t*b.iy+t*t*t*b.y]);}
    return o;
  };
  const cs=[];corner.forEach((c,i)=>{if(c)cs.push(i);});
  if(!cs.length)cs.push(0);
  const segs=[],pieces=closed?cs.length:cs.length-1;
  for(let a=0;a<pieces;a++){
    const i=cs[a],j=cs[(a+1)%cs.length];
    const pts=[];let q=i;
    do{segPts(q).forEach(p=>pts.push(p));q=(q+1)%n;}while(q!==j&&pts.length<1e6);
    pts.push([nodes[j].x,nodes[j].y]);
    if(pts.length<2)continue;
    const L=pts.length,mm=Math.min(4,L-1);
    segs.push(...fitPiece(pts,norm(sub(pts[mm],pts[0])),norm(sub(pts[L-1-mm],pts[L-1])),tol));
  }
  if(!segs.length)return nodes;
  const out=segsToNodes(segs,closed);
  return out.length<n?out:nodes;
}
function simplifyShape(s,tol){
  if(s.type!=='path'||!s.nodes)return null;
  const before=s.nodes.length+(s.more||[]).reduce((p,m)=>p+m.nodes.length,0);
  s.nodes=simplifyNodes(s.nodes,s.closed,tol);
  if(s.more)s.more=s.more.map(m=>Object.assign({},m,{nodes:simplifyNodes(m.nodes,m.closed,tol)}));
  const after=s.nodes.length+(s.more||[]).reduce((p,m)=>p+m.nodes.length,0);
  return [before,after];
}
window.__shapeLab={offsetShape,outlineShape,simplifyShape,simplifyNodes,fitLoop,contours,sdf,subpaths};

/* UI সরানো: Offset/Outline Stroke/Simplify এখন পুরনো টুলগুলোই এই ইঞ্জিন ব্যবহার করে */
})();

;
/* ==== pro70.js ==== */
/* pro70: ধাপ ৪ — লোগো কিট: Brand রঙ • এক ক্লিকে ভার্সন (কালো/সাদা/এক-রঙ/গ্রে/উল্টো) • লেআউট (পাশাপাশি/উপর-নিচ) • Mockup ও ছোট-সাইজ টেস্ট */
(function(){
const $=id=>document.getElementById(id);
const esc=t=>String(t).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));

/* ---------- রঙ-সহায়ক ---------- */
const hexN=c=>{c=String(c||'').trim().toLowerCase();if(/^#[0-9a-f]{3}$/.test(c))c='#'+c[1]+c[1]+c[2]+c[2]+c[3]+c[3];return /^#[0-9a-f]{6}$/.test(c)?c:null;};
const rgb=h=>[1,3,5].map(i=>parseInt(h.substr(i,2),16));
const toHex=a=>'#'+a.map(v=>Math.round(Math.max(0,Math.min(255,v))).toString(16).padStart(2,'0')).join('');
const lin=v=>{v/=255;return v<=.03928?v/12.92:Math.pow((v+.055)/1.055,2.4);};
const lum=h=>{const [r,g,b]=rgb(h);return .2126*lin(r)+.7152*lin(g)+.0722*lin(b);};
const contrast=(a,b)=>{const x=lum(a),y=lum(b),hi=Math.max(x,y),lo=Math.min(x,y);return (hi+.05)/(lo+.05);};
const sat=h=>{const [r,g,b]=rgb(h).map(v=>v/255),mx=Math.max(r,g,b),mn=Math.min(r,g,b);return mx===mn?0:(mx-mn)/(1-Math.abs(mx+mn-1));};
const NEAR_WHITE=.9;
const isWhite=h=>lum(h)>NEAR_WHITE;

function slots(s,f){
  if(s.type==='image'||s.type==='sym')return;
  if(s.fillOn!==false&&s.fill)f(s,'fill');
  if(s.grad&&s.fill2)f(s,'fill2');
  if(s.sw>0||s.type==='line')f(s,'stroke');
  if(s.gs&&s.gs.stops)s.gs.stops.forEach(x=>f(x,'c'));
  if(s.shOn)f(s,'shc');
  if(s.pat&&s.pat.t&&s.pat.c)f(s.pat,'c');
  (s.ap||[]).forEach(l=>{f(l,'c');if(l.g)f(l,'c2');});
  if(s.type==='text'){
    Object.values(s.cs||{}).forEach(o=>{if(o&&o.fill)f(o,'fill');});
    Object.values(s.cf||{}).forEach(o=>{if(o&&o.fill)f(o,'fill');});
  }
}
const scopeList=()=>{const s=getSels();return (s.length?s:doc.shapes.filter(x=>x.vis)).filter(x=>x.type!=='image'||true);};
function colorMap(list){
  const m=new Map();
  list.forEach(s=>slots(s,(o,k)=>{const h=hexN(o[k]);if(h)m.set(h,(m.get(h)||0)+1);}));
  return [...m.entries()].sort((a,b)=>b[1]-a[1]);
}
function brandColor(list){
  const cs=colorMap(list);
  const pick=cs.find(([h])=>sat(h)>.2&&lum(h)>.02&&lum(h)<.8)||cs.find(([h])=>!isWhite(h));
  return pick?pick[0]:'#2d3436';
}

/* ---------- ভার্সন ---------- */
const VERS={
  black:{n:'কালো',map:()=>c=>isWhite(c)?'#ffffff':'#000000',bg:null},
  white:{n:'সাদা (রিভার্স)',map:()=>c=>isWhite(c)?'#111111':'#ffffff',bg:'#111111'},
  mono:{n:'এক রঙ',map:col=>c=>isWhite(c)?'#ffffff':col,bg:null},
  gray:{n:'গ্রেস্কেল',map:()=>c=>{const l=Math.round(255*(.2126*lin(rgb(c)[0])+.7152*lin(rgb(c)[1])+.0722*lin(rgb(c)[2]))**(1/2.2));return toHex([l,l,l]);},bg:null},
  inv:{n:'উল্টো রঙ',map:()=>c=>toHex(rgb(c).map(v=>255-v)),bg:'#ffffff'}
};
function recolorClone(list,fn){
  return list.map(s=>{const c=JSON.parse(JSON.stringify(s));slots(c,(o,k)=>{const h=hexN(o[k]);if(h)o[k]=fn(h);});return c;});
}
function makeVersions(keys,monoCol){
  const src=scopeList();if(!src.length){toast('আগে কিছু আঁকুন বা সিলেক্ট করুন',1800);return 0;}
  pgInit();pgSave();
  let n=0;
  keys.forEach(k=>{
    const V=VERS[k];if(!V)return;
    const shapes=recolorClone(src,V.map(monoCol)).map(c=>{c.id=doc.next++;return c;});
    doc.pages.push({name:'লোগো · '+V.n,w:doc.w,h:doc.h,bg:V.bg||doc.bg,bgOn:V.bg?true:doc.bgOn,shapes});
    n++;
  });
  commit();
  return n;
}

/* ---------- লেআউট (Lockup) ---------- */
function layout(mode,gapPct,center){
  const sels=getSels();
  const T=sels.filter(s=>s.type==='text'),I=sels.filter(s=>s.type!=='text');
  if(!T.length||!I.length){toast('আইকন (আকার) ও লেখা — দুটোই একসাথে সিলেক্ট করুন',2600);return false;}
  const bi=unionBox(I),bt=unionBox(T);if(!bi||!bt)return false;
  const gap=Math.max(2,bi.h*gapPct/100);
  let dx=0,dy=0;
  if(mode==='h'){dx=bi.x+bi.w+gap-bt.x;dy=(bi.y+bi.h/2)-(bt.y+bt.h/2);}
  else if(mode==='hr'){dx=bi.x-gap-(bt.x+bt.w);dy=(bi.y+bi.h/2)-(bt.y+bt.h/2);}
  else{dx=(bi.x+bi.w/2)-(bt.x+bt.w/2);dy=bi.y+bi.h+gap-bt.y;}
  T.forEach(s=>xformS(s,Tr(dx,dy)));
  if(center){
    const U=unionBox(sels);
    if(U){const cx=doc.ax+doc.w/2-(U.x+U.w/2),cy=doc.ay+doc.h/2-(U.y+U.h/2);sels.forEach(s=>xformS(s,Tr(cx,cy)));}
  }
  commit();fullRender();return true;
}

/* ---------- লোগো ছবি (Mockup-এর জন্য) ---------- */
function logoURI(list,mapFn,pad){
  const B=unionBox(list);if(!B||!B.w||!B.h)return null;
  const cl=mapFn?recolorClone(list,mapFn):list.map(s=>JSON.parse(JSON.stringify(s)));
  const d=allDefs(cl);
  const used=new Set(cl.filter(s=>s.type==='text').map(s=>s.font));
  const fcss=(doc.fonts||[]).filter(f=>used.has(f.name)&&assets[f.aid]).map(f=>window.fontFaceCSS?window.fontFaceCSS(f):`@font-face{font-family:"${f.name}";src:url(${assets[f.aid]})}`).join('');
  const p=pad==null?Math.max(B.w,B.h)*.04:pad;
  const svg=`<svg xmlns="http://www.w3.org/2000/svg" width="${B.w+2*p}" height="${B.h+2*p}" viewBox="${B.x-p} ${B.y-p} ${B.w+2*p} ${B.h+2*p}">`+
    (d||fcss?`<defs>${fcss?`<style>${fcss}</style>`:''}${d}</defs>`:'')+cl.map(s=>renderShape(s,true)).join('')+'</svg>';
  return {uri:'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(svg),w:B.w+2*p,h:B.h+2*p};
}
const put=(L,x,y,w,h)=>L?`<image x="${x}" y="${y}" width="${w}" height="${h}" href="${L.uri}" preserveAspectRatio="xMidYMid meet"/>`:'';

function mockScenes(){
  const src=scopeList();if(!src.length)return null;
  const brand=brandColor(src);
  const P=logoURI(src,null),WD=logoURI(src,c=>isWhite(c)?'#111111':'#ffffff'),K=logoURI(src,c=>isWhite(c)?'#ffffff':'#000000');
  const dark='#16161d';
  const logoOn=bg=>lum(bg)<.35?WD:P;
  const sc=[];
  // অ্যাপ আইকন
  const tile=(x,bg,L)=>`<rect x="${x}" y="30" width="80" height="80" rx="18" fill="${bg}" stroke="#0002"/>`+put(L,x+14,44,52,52);
  sc.push({t:'অ্যাপ আইকন',vb:'0 0 330 140',b:`<rect width="330" height="140" fill="#eef0f4"/>${tile(20,'#ffffff',P)}${tile(125,brand,lum(brand)<.35?WD:K)}${tile(230,dark,WD)}`});
  // বিজনেস কার্ড
  sc.push({t:'বিজনেস কার্ড',vb:'0 0 330 190',b:`<rect width="330" height="190" fill="#d9dde5"/>
    <rect x="22" y="30" width="170" height="100" rx="6" fill="#000" opacity=".12" transform="translate(4 6)"/><rect x="22" y="30" width="170" height="100" rx="6" fill="#fff"/>${put(P,52,48,110,64)}
    <rect x="140" y="82" width="170" height="100" rx="6" fill="#000" opacity=".18" transform="translate(4 6)"/><rect x="140" y="82" width="170" height="100" rx="6" fill="${brand}"/>${put(lum(brand)<.35?WD:K,170,100,110,64)}`});
  // টি-শার্ট
  const tee='M95 30 Q150 58 205 30 L262 58 L290 112 L250 128 L238 108 L238 250 L62 250 L62 108 L50 128 L10 112 L38 58 Z';
  sc.push({t:'টি-শার্ট',vb:'0 0 300 270',b:`<rect width="300" height="270" fill="#eef0f4"/><path d="${tee}" fill="#fff" stroke="#0003"/>${put(P,115,80,70,70)}`});
  sc.push({t:'টি-শার্ট (কালো)',vb:'0 0 300 270',b:`<rect width="300" height="270" fill="#eef0f4"/><path d="${tee}" fill="#1b1b22"/>${put(WD,115,80,70,70)}`});
  // সোশ্যাল প্রোফাইল
  sc.push({t:'সোশ্যাল প্রোফাইল',vb:'0 0 330 150',b:`<rect width="330" height="150" fill="#eef0f4"/><defs><clipPath id="cc1"><circle cx="75" cy="75" r="50"/></clipPath><clipPath id="cc2"><circle cx="190" cy="75" r="50"/></clipPath><clipPath id="cc3"><circle cx="285" cy="75" r="38"/></clipPath></defs>
    <circle cx="75" cy="75" r="50" fill="#fff" stroke="#0002"/>${put(P,45,45,60,60)}
    <circle cx="190" cy="75" r="50" fill="${brand}"/>${put(lum(brand)<.35?WD:K,160,45,60,60)}
    <circle cx="285" cy="75" r="38" fill="${dark}"/>${put(WD,260,50,50,50)}`});
  // ওয়েবসাইট হেডার
  sc.push({t:'ওয়েবসাইট হেডার',vb:'0 0 330 120',b:`<rect width="330" height="120" fill="#fff"/><rect width="330" height="46" fill="#fff" stroke="#0002"/>${put(P,12,8,96,30)}
    <rect x="190" y="20" width="26" height="6" rx="3" fill="#b9bfcb"/><rect x="226" y="20" width="26" height="6" rx="3" fill="#b9bfcb"/><rect x="262" y="14" width="52" height="18" rx="9" fill="${brand}"/>
    <rect x="12" y="68" width="170" height="10" rx="5" fill="#dfe3ea"/><rect x="12" y="86" width="120" height="10" rx="5" fill="#dfe3ea"/>
    <rect y="46" width="330" height="0" fill="none"/>`});
  // ছোট সাইজ টেস্ট
  const sizes=[16,24,32,48,64];let xx=14,row='';
  sizes.forEach(z=>{row+=put(P,xx,18+(64-z)/2,z,z)+put(WD,xx,98+(64-z)/2,z,z);xx+=z+16;});
  sc.push({t:'ছোট সাইজ টেস্ট (16–64 px)',vb:'0 0 260 170',b:`<rect width="260" height="85" fill="#fff"/><rect y="85" width="260" height="85" fill="${dark}"/>${row}`});
  return sc;
}
function mockSheet(){
  let sc;
  try{sc=mockScenes();}catch(e){toast('Mockup ব্যর্থ: '+e.message,3000);return;}
  if(!sc){toast('আগে কিছু আঁকুন বা সিলেক্ট করুন',1800);return;}
  $('sheet').innerHTML=`<h3 style="display:flex;justify-content:space-between;margin:0 0 6px">Mockup প্রিভিউ <button class="mini" id="m-close">✕</button></h3>
  <div class="muted" style="margin-bottom:8px">সিলেক্ট থাকলে শুধু সেটা, না থাকলে পুরো কাজ। প্রতিটার নিচে PNG সেভ বাটন আছে।</div>
  ${sc.map((s,i)=>`<div style="margin:10px 0"><div style="font-size:12px;color:#a9a9c8;margin-bottom:3px">${esc(s.t)}</div><svg data-mk="${i}" viewBox="${s.vb}" style="width:100%;border-radius:10px;background:#fff" xmlns="http://www.w3.org/2000/svg">${s.b}</svg><button class="btn sm" data-lk="mkpng" data-i="${i}" style="margin-top:4px">⤓ PNG সেভ</button></div>`).join('')}`;
  $('modal').classList.add('show');
}
async function mkPng(i){
  const el=document.querySelector(`#sheet svg[data-mk="${i}"]`);if(!el)return;
  const vb=el.getAttribute('viewBox').split(' ').map(Number),k=Math.min(4,1600/Math.max(vb[2],vb[3]));
  const s=new XMLSerializer().serializeToString(el).replace('<svg ',`<svg width="${vb[2]}" height="${vb[3]}" `);
  const img=new Image();const url=URL.createObjectURL(new Blob([s],{type:'image/svg+xml'}));
  await new Promise((res,rej)=>{img.onload=res;img.onerror=rej;img.src=url;});
  const c=document.createElement('canvas');c.width=Math.round(vb[2]*k);c.height=Math.round(vb[3]*k);
  const x=c.getContext('2d');x.fillStyle='#fff';x.fillRect(0,0,c.width,c.height);x.drawImage(img,0,0,c.width,c.height);URL.revokeObjectURL(url);
  const blob=await new Promise(r=>c.toBlob(r,'image/png'));
  await saveFile(blob,'mockup-'+(i+1)+'.png','pic');
}

/* ---------- শিট UI ---------- */
const ST={mono:'#0b5fff',vers:{black:true,white:true,mono:false,gray:false,inv:false},gap:25,center:true};
function kitSheet(){
  const list=scopeList();
  const cols=colorMap(list);
  const sw=(typeof swList==='function')?swList():[];
  const rows=cols.slice(0,14).map(([h,n])=>`<div style="display:flex;align-items:center;gap:8px;margin:5px 0">
    <input type="color" value="${h}" data-lk="rc" data-from="${h}" style="width:44px;height:38px;border:0;padding:0;background:none">
    <div style="flex:1;font-size:13px"><b>${h.toUpperCase()}</b> <span class="muted">· ${n}টি</span><br><span class="muted" style="font-size:11px">সাদায় ${contrast(h,'#ffffff').toFixed(1)} · কালোয় ${contrast(h,'#000000').toFixed(1)}${contrast(h,'#ffffff')>=4.5?' · ✓ সাদা-লেখা পড়া যায়':''}</span></div>
    <button class="btn sm" data-lk="addsw" data-c="${h}">${sw.includes(h)?'✓ swatch':'＋ swatch'}</button></div>`).join('');
  const vk=(k)=>`<label style="display:flex;gap:6px;align-items:center;margin:4px 12px 4px 0"><input type="checkbox" data-lk="vk" data-k="${k}" ${ST.vers[k]?'checked':''}> ${VERS[k].n}</label>`;
  $('sheet').innerHTML=`<h3 style="display:flex;justify-content:space-between;margin:0 0 4px">🏷 লোগো কিট <button class="mini" id="m-close">✕</button></h3>
  <div class="muted">সিলেক্ট থাকলে শুধু সেগুলো, না থাকলে পুরো কাজ (${list.length}টি)</div>
  <div style="font-weight:600;margin-top:12px">১) Brand রঙ</div>
  <div class="muted" style="margin-bottom:4px">রঙে চাপ দিয়ে বদলালে সব জায়গায় একসাথে বদলাবে।</div>
  ${rows||'<div class="muted">কোনো রঙ পাওয়া যায়নি</div>'}
  <div style="font-weight:600;margin-top:14px">২) এক ক্লিকে ভার্সন</div>
  <div class="muted" style="margin-bottom:4px">প্রতিটা ভার্সন নতুন পেজে (আর্টবোর্ড) তৈরি হবে। আসল অক্ষত থাকবে।</div>
  <div style="display:flex;flex-wrap:wrap">${['black','white','mono','gray','inv'].map(vk).join('')}</div>
  <div style="display:flex;gap:8px;align-items:center;margin:6px 0"><span>এক-রঙের রং</span><input type="color" id="lk-mono" value="${ST.mono}" style="width:44px;height:36px;border:0;padding:0;background:none"><button class="btn sm pri" data-lk="vers" style="margin-left:auto">ভার্সন বানাও</button></div>
  <div style="font-weight:600;margin-top:14px">৩) লেআউট (আইকন + লেখা)</div>
  <div class="muted" style="margin-bottom:4px">একসাথে সিলেক্ট করুন: আইকনের আকার/গ্রুপ ও লেখা।</div>
  <div style="display:flex;gap:8px;align-items:center;margin:4px 0"><span>ফাঁক</span><input type="range" id="lk-gap" min="5" max="80" value="${ST.gap}" style="flex:1"><span id="lk-gapv">${ST.gap}%</span></div>
  <label style="display:flex;gap:6px;align-items:center;margin:4px 0"><input type="checkbox" id="lk-center" ${ST.center?'checked':''}> আর্টবোর্ডের মাঝে আনো</label>
  <div style="display:flex;gap:6px;flex-wrap:wrap"><button class="btn sm" data-lk="lay" data-m="h">⬌ আইকন বাঁয়ে</button><button class="btn sm" data-lk="lay" data-m="hr">⬌ আইকন ডানে</button><button class="btn sm" data-lk="lay" data-m="v">⬍ আইকন উপরে</button></div>
  <div style="font-weight:600;margin-top:14px">৪) Mockup ও ছোট-সাইজ টেস্ট</div>
  <div class="muted" style="margin-bottom:4px">অ্যাপ আইকন, কার্ড, টি-শার্ট, প্রোফাইল, ওয়েবসাইট ও ১৬–৬৪ px টেস্ট।</div>
  <button class="btn sm pri" data-lk="mock">Mockup দেখুন</button>`;
  $('modal').classList.add('show');
}
function readUI(){const m=$('lk-mono');if(m)ST.mono=m.value;const g=$('lk-gap');if(g)ST.gap=+g.value;const c=$('lk-center');if(c)ST.center=c.checked;}
$('sheet').addEventListener('input',e=>{if(e.target.id==='lk-gap'){$('lk-gapv').textContent=e.target.value+'%';ST.gap=+e.target.value;}});
$('sheet').addEventListener('change',e=>{
  const t=e.target,a=t.dataset&&t.dataset.lk;if(!a)return;
  if(a==='vk'){ST.vers[t.dataset.k]=t.checked;}
  else if(a==='rc'){ // রং বদল — সব জায়গায়
    const from=t.dataset.from,to=hexN(t.value);if(!to||to===from)return;
    scopeList().forEach(s=>slots(s,(o,k)=>{if(hexN(o[k])===from)o[k]=to;}));
    commit();fullRender();kitSheet();
  }
});
$('sheet').addEventListener('click',async e=>{
  const t=e.target.closest&&e.target.closest('[data-lk]');if(!t)return;
  const a=t.dataset.lk;readUI();
  if(a==='addsw'){const L=swList();if(!L.includes(t.dataset.c)){L.push(t.dataset.c);commit();}kitSheet();}
  else if(a==='vers'){const keys=Object.keys(ST.vers).filter(k=>ST.vers[k]);if(!keys.length){toast('অন্তত একটা ভার্সন টিক দিন',1800);return;}
    const n=makeVersions(keys,ST.mono);if(n){try{fullRender();}catch(x){}toast(n+'টি ভার্সন নতুন পেজে তৈরি হয়েছে (পেজ বদলে দেখুন)',3200);}}
  else if(a==='lay'){if(layout(t.dataset.m,ST.gap,ST.center)){toast('লেআউট বসানো হয়েছে',1600);}}
  else if(a==='mock'){mockSheet();}
  else if(a==='mkpng'){try{await mkPng(+t.dataset.i);toast('PNG সেভ হয়েছে',1600);}catch(err){toast('PNG সেভ ব্যর্থ',2200);}}
});
const hdr=$('b-ruler')||$('b-guides')||$('b-snap');
const btn=document.createElement('button');btn.className='ib';btn.id='b-kit';btn.setAttribute('aria-label','Logo kit');btn.textContent='🏷';
hdr.insertAdjacentElement('afterend',btn);
btn.onclick=()=>{try{if(pen)finishPen();}catch(e){}kitSheet();};
window.__logoKit={colorMap,makeVersions,layout,mockScenes,logoURI,recolorClone,brandColor,VERS,contrast};
})();

;
/* ==== pro71.js ==== */
/* pro71: ধাপ ৫ — Logo Pack: এক ক্লিকে ZIP (SVG • স্বচ্ছ PNG একাধিক সাইজ • ভেক্টর PDF • Favicon সেট • Android/iOS/Capacitor আইকন + Splash) */
(function(){
const $=id=>document.getElementById(id);
const esc=t=>String(t).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const slug=s=>String(s||'logo').replace(/[^\wঀ-৿\- ]/g,'').trim().replace(/\s+/g,'-')||'logo';
const hexN=c=>{c=String(c||'').trim().toLowerCase();if(/^#[0-9a-f]{3}$/.test(c))c='#'+c[1]+c[1]+c[2]+c[2]+c[3]+c[3];return /^#[0-9a-f]{6}$/.test(c)?c:null;};
const lumOf=h=>{const v=[1,3,5].map(i=>parseInt(h.substr(i,2),16)/255).map(x=>x<=.03928?x/12.92:Math.pow((x+.055)/1.055,2.4));return .2126*v[0]+.7152*v[1]+.0722*v[2];};

const ST={sizes:{128:false,256:true,512:true,1024:true,2048:false},svg:true,pdf:true,fav:true,icons:true,versions:true,outline:true,
  iconBg:'#ffffff',iconFrac:62,padPct:4,onlySel:true,roundIcon:true};
const W32=(a,o,v)=>{a[o]=v&255;a[o+1]=v>>8&255;a[o+2]=v>>16&255;a[o+3]=v>>>24&255;};

/* ---------- ছবি/ক্যানভাস ---------- */
const loadImg=uri=>new Promise((res,rej)=>{const i=new Image();i.onload=()=>res(i);i.onerror=()=>rej(new Error('ছবি লোড হয়নি'));i.src=uri;});
const toBlob=(c,t)=>new Promise(r=>c.toBlob(r,t||'image/png'));
function rrect(x,c,r){const w=c.width,h=c.height;x.beginPath();x.moveTo(r,0);x.arcTo(w,0,w,h,r);x.arcTo(w,h,0,h,r);x.arcTo(0,h,0,0,r);x.arcTo(0,0,w,0,r);x.closePath();}
/* img কে W×H ক্যানভাসে বসাই: frac = ক্যানভাসের কত অংশ জুড়ে, bg = রং বা null, shape = 'sq'|'round'|'rr' */
async function draw(img,iw,ih,W,H,{bg=null,frac=1,shape='sq'}={}){
  const c=document.createElement('canvas');c.width=W;c.height=H;const x=c.getContext('2d');
  if(shape==='round'){x.beginPath();x.arc(W/2,H/2,Math.min(W,H)/2,0,Math.PI*2);x.closePath();x.save();x.clip();}
  else if(shape==='rr'){rrect(x,c,Math.min(W,H)*.18);x.save();x.clip();}
  if(bg){x.fillStyle=bg;x.fillRect(0,0,W,H);}
  const k=Math.min(W*frac/iw,H*frac/ih),w=iw*k,h=ih*k;
  x.drawImage(img,(W-w)/2,(H-h)/2,w,h);
  if(shape!=='sq')x.restore();
  return c;
}
const png=c=>toBlob(c,'image/png');

/* ---------- লোগো SVG (ছাঁটা) ---------- */
function expandOutlines(list){
  let done=0,left=0;const out=[];
  list.forEach(s=>{
    if(s.type==='text'&&!s.tp){let p=null;try{p=window.__outlineHook?window.__outlineHook(s):null;}catch(e){p=null;}
      if(p&&p.length){p.forEach(q=>out.push(q));done++;return;}left++;}
    out.push(s);
  });
  return {list:out,done,left};
}
function cropSVG(list,padPct,box){
  const B=box||unionBox(list);if(!B||!B.w||!B.h)return null;
  const d=allDefs(list);
  const used=new Set(list.filter(s=>s.type==='text').map(s=>s.font));
  const fcss=(doc.fonts||[]).filter(f=>used.has(f.name)&&assets[f.aid]).map(f=>window.fontFaceCSS?window.fontFaceCSS(f):`@font-face{font-family:"${f.name}";src:url(${assets[f.aid]})}`).join('');
  const p=Math.max(B.w,B.h)*padPct/100,w=B.w+2*p,h=B.h+2*p;
  const svg=`<svg xmlns="http://www.w3.org/2000/svg" width="${+w.toFixed(2)}" height="${+h.toFixed(2)}" viewBox="${+(B.x-p).toFixed(2)} ${+(B.y-p).toFixed(2)} ${+w.toFixed(2)} ${+h.toFixed(2)}">\n`+
    (d||fcss?`<defs>${fcss?`<style>${fcss}</style>`:''}${d}</defs>\n`:'')+list.map(s=>renderShape(s,true)).join('\n')+'\n</svg>';
  return {svg,w,h,B,p};
}
async function withShapes(arr,fn){
  const keep=doc.shapes;doc.shapes=arr;fullRender();
  try{return await fn();}finally{doc.shapes=keep;fullRender();}
}
function pageShapes(i){
  if(!doc.pages||i===doc.pg)return doc.shapes;
  return doc.pages[i].shapes||[];
}
function groupSet(S){const set=new Set(S);S.forEach(s=>{if(s.gid)doc.shapes.forEach(o=>{if(o.gid===s.gid)set.add(o);});});return doc.shapes.filter(s=>set.has(s));}

/* ---------- ICO (PNG ভেতরে) ---------- */
async function makeICO(items){
  const bufs=await Promise.all(items.map(i=>i.blob.arrayBuffer()));
  const n=items.length,head=new Uint8Array(6+16*n);
  head[2]=1;head[4]=n;let off=6+16*n;
  items.forEach((it,i)=>{const o=6+16*i,z=it.size>=256?0:it.size;head[o]=z;head[o+1]=z;head[o+4]=1;head[o+6]=32;W32(head,o+8,bufs[i].byteLength);W32(head,o+12,off);off+=bufs[i].byteLength;});
  return new Blob([head,...bufs.map(b=>new Uint8Array(b))],{type:'image/x-icon'});
}

/* ---------- প্যাক তৈরি ---------- */
async function buildPack(o,progress){
  const files=[],add=(name,blob)=>files.push({name,blob});
  const txt=(name,t)=>add(name,new Blob([t],{type:'text/plain'}));
  const name=slug(typeof projName==='function'?projName():'logo');
  const notes=[];
  // ভার্সনের তালিকা: [{label,idx}]
  const pgs=doc.pages&&o.versions?doc.pages.map((p,i)=>({label:i===doc.pg?'main':slug(p.name),i})):[{label:'main',i:doc.pg||0}];
  if(doc.pages)pgSave();
  const sel=getSels();
  const variants=[];
  for(const v of pgs){
    const isCur=!doc.pages||v.i===doc.pg;
    const arr=pageShapes(v.i);
    let list=isCur&&sel.length&&!o.onlySel?groupSet(sel):arr.filter(s=>s.vis);
    if(!isCur)list=arr.filter(s=>s.vis);
    if(isCur&&!sel.length)list=arr.filter(s=>s.vis);
    variants.push({label:v.label,i:v.i,isCur,arr,list,bg:isCur?doc.bg:(doc.pages[v.i].bg),bgOn:isCur?doc.bgOn:(doc.pages[v.i].bgOn)});
  }
  // শুধু প্রধান ভার্সনের জন্য আইকনের উৎস
  const first=variants.find(v=>v.isCur)||variants[0];
  let iconList=null;
  if(o.icons||o.fav){
    iconList=(sel.length&&o.onlySel)?groupSet(sel):first.arr.filter(s=>s.vis);
  }
  /* ---- লোগো ফাইল ---- */
  let pdfIdx=0;
  for(const v of variants){
    progress&&progress('ভার্সন: '+v.label);
    await withShapes(v.arr,async()=>{
      let list=v.list.filter(s=>doc.shapes.includes(s));
      if(!list.length)return;
      let L=list;const B0=unionBox(list);
      if(o.outline){const r=expandOutlines(list);L=r.list;if(r.left)notes.push(v.label+': '+r.left+'টি লেখা Outline হয়নি (ফন্ট ফাইল .ttf হিসেবে যোগ করলে হবে)');}
      const folder=variants.length>1||v.label!=='main'?v.label+'/':'';
      const c=cropSVG(L,o.padPct,B0);if(!c)return;
      if(o.svg)add(folder+name+'.svg',new Blob([c.svg],{type:'image/svg+xml'}));
      const img=await loadImg('data:image/svg+xml;charset=utf-8,'+encodeURIComponent(c.svg));
      const dark=v.bgOn&&v.bg&&hexN(v.bg)&&lumOf(hexN(v.bg))<.35;
      for(const sz of Object.keys(o.sizes).filter(k=>o.sizes[k]).map(Number)){
        const W=sz,H=Math.max(1,Math.round(sz*c.h/c.w));
        add(folder+'png/'+name+'-'+sz+'w.png',await png(await draw(img,c.w,c.h,W,H)));
        if(dark)add(folder+'png/'+name+'-'+sz+'w-on-dark.png',await png(await draw(img,c.w,c.h,W,H,{bg:v.bg})));
      }
      if(o.pdf&&window.__buildVectorPDF){
        const keep={ax:doc.ax,ay:doc.ay,w:doc.w,h:doc.h,bg:doc.bg,bgOn:doc.bgOn,shapes:doc.shapes};
        try{
          doc.shapes=L;doc.ax=c.B.x-c.p;doc.ay=c.B.y-c.p;doc.w=c.w;doc.h=c.h;doc.bgOn=false;
          const r=await window.__buildVectorPDF([doc.pg||0]);
          add(folder+name+'.pdf',r.blob);
        }catch(e){notes.push('PDF ব্যর্থ ('+v.label+'): '+e.message);}
        finally{Object.assign(doc,keep);}
      }
    });
  }
  /* ---- আইকন / Favicon ---- */
  if(iconList&&iconList.length){
    await withShapes(first.arr,async()=>{
      const L=iconList.filter(s=>doc.shapes.includes(s));
      const c=cropSVG(L,0);if(!c)return;
      const img=await loadImg('data:image/svg+xml;charset=utf-8,'+encodeURIComponent(c.svg));
      const bg=hexN(o.iconBg)||'#ffffff',frac=o.iconFrac/100;
      const sq=async(sz,opt)=>png(await draw(img,c.w,c.h,sz,sz,opt));
      if(o.fav){
        progress&&progress('Favicon');
        const f16=await sq(16,{bg:null,frac:.94}),f32=await sq(32,{bg:null,frac:.94}),f48=await sq(48,{bg:null,frac:.94});
        add('favicon/favicon-16x16.png',f16);add('favicon/favicon-32x32.png',f32);
        add('favicon/favicon.ico',await makeICO([{size:16,blob:f16},{size:32,blob:f32},{size:48,blob:f48}]));
        add('favicon/apple-touch-icon.png',await sq(180,{bg,frac}));
        add('favicon/android-chrome-192x192.png',await sq(192,{bg,frac}));
        add('favicon/android-chrome-512x512.png',await sq(512,{bg,frac}));
        add('favicon/favicon.svg',new Blob([c.svg],{type:'image/svg+xml'}));
        txt('favicon/site.webmanifest',JSON.stringify({name:name,short_name:name,icons:[{src:'/android-chrome-192x192.png',sizes:'192x192',type:'image/png'},{src:'/android-chrome-512x512.png',sizes:'512x512',type:'image/png'}],theme_color:bg,background_color:bg,display:'standalone'},null,2));
        txt('favicon/head-snippet.html','<link rel="icon" href="/favicon.ico" sizes="any">\n<link rel="icon" type="image/svg+xml" href="/favicon.svg">\n<link rel="icon" type="image/png" sizes="32x32" href="/favicon-32x32.png">\n<link rel="icon" type="image/png" sizes="16x16" href="/favicon-16x16.png">\n<link rel="apple-touch-icon" href="/apple-touch-icon.png">\n<link rel="manifest" href="/site.webmanifest">\n');
      }
      if(o.icons){
        progress&&progress('App icons');
        const LEG={mdpi:48,hdpi:72,xhdpi:96,xxhdpi:144,xxxhdpi:192},FG={mdpi:108,hdpi:162,xhdpi:216,xxhdpi:324,xxxhdpi:432};
        for(const k of Object.keys(LEG)){
          add(`android/res/mipmap-${k}/ic_launcher.png`,await sq(LEG[k],{bg,frac,shape:'rr'}));
          add(`android/res/mipmap-${k}/ic_launcher_round.png`,await sq(LEG[k],{bg,frac,shape:'round'}));
          // অ্যাডাপ্টিভ ফোরগ্রাউন্ড: নিরাপদ এলাকা ৬৬/১০৮ — তাই লোগো সর্বোচ্চ ~৫৮%
          add(`android/res/mipmap-${k}/ic_launcher_foreground.png`,await sq(FG[k],{bg:null,frac:Math.min(frac,.58)}));
        }
        txt('android/res/values/ic_launcher_background.xml',`<?xml version="1.0" encoding="utf-8"?>\n<resources>\n    <color name="ic_launcher_background">${bg}</color>\n</resources>\n`);
        txt('android/res/mipmap-anydpi-v26/ic_launcher.xml','<?xml version="1.0" encoding="utf-8"?>\n<adaptive-icon xmlns:android="http://schemas.android.com/apk/res/android">\n    <background android:drawable="@color/ic_launcher_background"/>\n    <foreground android:drawable="@mipmap/ic_launcher_foreground"/>\n</adaptive-icon>\n');
        txt('android/res/mipmap-anydpi-v26/ic_launcher_round.xml','<?xml version="1.0" encoding="utf-8"?>\n<adaptive-icon xmlns:android="http://schemas.android.com/apk/res/android">\n    <background android:drawable="@color/ic_launcher_background"/>\n    <foreground android:drawable="@mipmap/ic_launcher_foreground"/>\n</adaptive-icon>\n');
        add('ios/AppIcon-1024.png',await sq(1024,{bg,frac}));
        // Capacitor assets (@capacitor/assets) ফরম্যাট
        add('capacitor/resources/icon-only.png',await sq(1024,{bg,frac}));
        add('capacitor/resources/icon-foreground.png',await sq(1024,{bg:null,frac:Math.min(frac,.58)}));
        const bgc=document.createElement('canvas');bgc.width=bgc.height=1024;const bx=bgc.getContext('2d');bx.fillStyle=bg;bx.fillRect(0,0,1024,1024);
        add('capacitor/resources/icon-background.png',await png(bgc));
        add('capacitor/resources/splash.png',await png(await draw(img,c.w,c.h,2732,2732,{bg,frac:.26})));
        const dk=lumOf(bg)<.35?bg:'#111111';
        add('capacitor/resources/splash-dark.png',await png(await draw(await loadImg('data:image/svg+xml;charset=utf-8,'+encodeURIComponent(cropSVG(recolorForDark(L),0).svg)),c.w,c.h,2732,2732,{bg:dk,frac:.26})));
      }
    });
  }
  txt('README.txt',readme(name,o,files.map(f=>f.name),notes));
  progress&&progress('ZIP বানানো হচ্ছে');
  const blob=await window.__zip(files);
  return {blob,names:files.map(f=>f.name),notes};
}
function recolorForDark(L){
  // অন্ধকার জমিতে কালো/গাঢ় রং সাদা করি
  const lum=h=>lumOf(h);
  const cl=L.map(s=>JSON.parse(JSON.stringify(s)));
  cl.forEach(s=>{['fill','stroke'].forEach(k=>{const h=hexN(s[k]);if(h&&s.type!=='image'&&lum(h)<.18)s[k]='#ffffff';});});
  return cl;
}
function readme(name,o,names,notes){
  return `Illustra Logo Pack — ${name}\n\n`+
`logo ফাইল:  *.svg (ভেক্টর), png/ (স্বচ্ছ ব্যাকগ্রাউন্ড), *.pdf (ভেক্টর)\n`+
`favicon/   : ওয়েবসাইটের জন্য — head-snippet.html এর লাইনগুলো <head> এ বসান, বাকি ফাইল সাইটের root এ রাখুন\n`+
`android/res: Android Studio / Capacitor প্রজেক্টে android/app/src/main/res/ এর ভেতরে মিলিয়ে কপি করুন\n`+
`ios/       : AppIcon-1024.png (App Store / Xcode)\n`+
`capacitor/resources: @capacitor/assets এর জন্য (icon-only, icon-foreground, icon-background, splash)\n\n`+
(notes.length?'নোট:\n- '+notes.join('\n- ')+'\n\n':'')+
`ফাইল তালিকা (${names.length}টি):\n`+names.map(n=>' '+n).join('\n')+'\n';
}
window.__logoPack={buildPack,cropSVG,makeICO,expandOutlines,ST};

/* ---------- UI ---------- */
function sheet(){
  const sel=getSels().length;
  const ck=(k,t,on,extra='')=>`<label style="display:flex;gap:8px;align-items:center;margin:6px 0"><input type="checkbox" data-lp="${k}" ${on?'checked':''}> ${t}${extra}</label>`;
  const sz=Object.keys(ST.sizes).map(k=>`<label style="display:inline-flex;gap:4px;align-items:center;margin:3px 10px 3px 0"><input type="checkbox" data-lp="sz" data-k="${k}" ${ST.sizes[k]?'checked':''}>${k}px</label>`).join('');
  $('sheet').innerHTML=`<h3 style="display:flex;justify-content:space-between;margin:0 0 4px">📦 Logo Pack <button class="mini" id="m-close">✕</button></h3>
  <div class="muted">এক ক্লিকে সব ফাইল ZIP-এ। সিলেক্ট করা আছে: ${sel}টি</div>
  ${ck('svg','SVG (ভেক্টর)',ST.svg)}
  ${ck('outline','লেখাকে Outline করে (ফন্ট না থাকলেও ঠিক দেখাবে)',ST.outline)}
  ${ck('pdf','PDF (ভেক্টর)',ST.pdf)}
  <div style="margin:6px 0">স্বচ্ছ PNG (প্রস্থ):<br>${sz}</div>
  ${ck('versions','সব পেজ/ভার্সন (ধাপ ৪-এর কালো/সাদা… সহ)',ST.versions)}
  <hr style="border:0;border-top:1px solid #fff2;margin:10px 0">
  ${ck('fav','Favicon সেট (.ico, PNG, SVG, manifest)',ST.fav)}
  ${ck('icons','App আইকন (Android, iOS, Capacitor + splash)',ST.icons)}
  ${ck('onlySel','আইকনে শুধু সিলেক্ট করা অংশ (প্রতীক) — সিলেক্ট না থাকলে পুরোটা',ST.onlySel)}
  <div style="display:flex;gap:8px;align-items:center;margin:6px 0"><span>আইকনের জমির রং</span><input type="color" id="lp-bg" value="${ST.iconBg}" style="width:44px;height:36px;border:0;padding:0;background:none"></div>
  <div style="display:flex;gap:8px;align-items:center;margin:6px 0"><span>আইকনে লোগোর মাপ</span><input type="range" id="lp-fr" min="40" max="80" value="${ST.iconFrac}" style="flex:1"><span id="lp-frv">${ST.iconFrac}%</span></div>
  <div style="display:flex;gap:8px;align-items:center;margin:6px 0"><span>লোগোর চারপাশে ফাঁক</span><input type="range" id="lp-pad" min="0" max="15" value="${ST.padPct}" style="flex:1"><span id="lp-padv">${ST.padPct}%</span></div>
  <button class="btn pri" id="lp-go" style="width:100%;margin-top:8px">📦 ZIP বানাও ও সেভ করো</button>
  <div class="muted" id="lp-st" style="margin-top:6px"></div>`;
  $('modal').classList.add('show');
}
document.addEventListener('input',e=>{
  if(e.target.id==='lp-fr'){ST.iconFrac=+e.target.value;$('lp-frv').textContent=e.target.value+'%';}
  if(e.target.id==='lp-pad'){ST.padPct=+e.target.value;$('lp-padv').textContent=e.target.value+'%';}
});
document.addEventListener('change',e=>{
  const t=e.target;if(t.id==='lp-bg'){ST.iconBg=t.value;return;}
  const k=t.dataset&&t.dataset.lp;if(!k)return;
  if(k==='sz')ST.sizes[t.dataset.k]=t.checked;else ST[k]=t.checked;
});
document.addEventListener('click',async e=>{
  if(e.target.id!=='lp-go')return;
  const st=$('lp-st'),b=e.target;b.disabled=true;
  try{
    const r=await buildPack(ST,m=>{if(st)st.textContent='চলছে… '+m;});
    const nm=slug(typeof projName==='function'?projName():'logo')+'-logo-pack.zip';
    await saveFile(r.blob,nm,'pic');
    if(st)st.textContent='✓ '+r.names.length+'টি ফাইল ('+Math.round(r.blob.size/1024)+' KB) — '+nm+(r.notes.length?' · নোট: '+r.notes.join('; '):'');
  }catch(err){if(st)st.textContent='ব্যর্থ: '+err.message;}
  b.disabled=false;
});
const hdr=$('b-kit')||$('b-ruler');
const btn=document.createElement('button');btn.className='ib';btn.id='b-pack';btn.setAttribute('aria-label','Logo pack');btn.textContent='📦';
hdr.insertAdjacentElement('afterend',btn);
btn.onclick=()=>{try{if(pen)finishPen();}catch(x){}sheet();};
})();
