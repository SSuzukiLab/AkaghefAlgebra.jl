'use strict';
// Geometry-only addresses; canonical identities remain edge.from / edge.to.
const ElkConstructor=typeof require==='function'?require('elkjs/lib/elk.bundled.js'):globalThis.ELK;
const OPTIONS={'elk.algorithm':'layered','elk.direction':'RIGHT','elk.edgeRouting':'ORTHOGONAL','elk.hierarchyHandling':'SEPARATE_CHILDREN','elk.randomSeed':'1','elk.spacing.nodeNode':'36','elk.layered.spacing.nodeNodeBetweenLayers':'65','elk.padding':'[top=45,left=45,bottom=45,right=45]','elk.separateConnectedComponents':'false'};
const esc=v=>String(v).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&apos;'}[c]));
function endParts(x){const m=x.match(/^(.*)\.(from|to)$/);if(!m)throw Error(`invalid end ${x}`);return {edge:m[1],side:m[2]};}
function ownerParts(x){const i=x.indexOf(':');return {kind:x.slice(0,i),id:x.slice(i+1)};}
function validateDiagram(d){
  const vertices=new Map(d.vertices.map(x=>[x.id,x])),edges=new Map(d.edges.map(x=>[x.id,x])),boundaries=new Map((d.boundaries||[]).map(x=>[x.id,x]));
  if(vertices.size!==d.vertices.length||edges.size!==d.edges.length||boundaries.size!==(d.boundaries||[]).length)throw Error('duplicate ID');
  if(boundaries.size>1)throw Error('only one outer boundary is supported');
  for(const e of edges.values())for(const owner of [e.from,e.to]){const p=ownerParts(owner),map=p.kind==='vertex'?vertices:p.kind==='boundary'?boundaries:null;if(!map?.has(p.id))throw Error(`unknown owner ${owner}`);}
  for(const [kind,map] of [['vertex',vertices],['boundary',boundaries]])for(const v of map.values()){
    const ends=[];for(const e of edges.values())for(const side of ['from','to'])if(e[side]===`${kind}:${v.id}`)ends.push(`${e.id}.${side}`);
    if(!Array.isArray(v.cyclic_incidence)||v.cyclic_incidence.length!==ends.length||new Set(v.cyclic_incidence).size!==ends.length||ends.some(x=>!v.cyclic_incidence.includes(x)))throw Error(`${kind} ${v.id}: cycle does not contain exactly its edge ends`);
    if(kind==='vertex'){const op=d.operators.find(x=>x.name===v.operator);if(!op||ends.filter(x=>x.endsWith('.to')).length!==op.nin||ends.filter(x=>x.endsWith('.from')).length!==op.nout)throw Error(`operator arity mismatch ${v.id}`);}
  }return {vertices,edges,boundaries};
}
function boundaryPosition(i,n){const a=Math.PI+2*Math.PI*i/n,dx=Math.cos(a),dy=-Math.sin(a),r=.5/Math.max(Math.abs(dx),Math.abs(dy)),x=.5+r*dx,y=.5+r*dy;return {x:100*x,y:100*y,side:Math.abs(x)<1e-8?'WEST':Math.abs(x-1)<1e-8?'EAST':y<.5?'NORTH':'SOUTH'};}
function buildElkGraph(diagram){
  const maps=validateDiagram(diagram),portForEnd=new Map(),terminalForEnd=new Map();
  const children=[...maps.vertices.values()].map(v=>{
    const groups={WEST:v.cyclic_incidence.filter(x=>x.endsWith('.to')),EAST:v.cyclic_incidence.filter(x=>x.endsWith('.from'))};
    const ports=v.cyclic_incidence.map(end=>{const side=end.endsWith('.to')?'WEST':'EAST',ids=groups[side],i=ids.indexOf(end),id=`vertex:${v.id}:end:${end}`;portForEnd.set(end,id);return {id,width:0,height:0,layoutOptions:{'elk.port.side':side,'elk.port.index':String(ids.length-1-i)}};});
    return {id:`vertex:${v.id}`,width:54,height:46,ports,layoutOptions:{'elk.portConstraints':'FIXED_ORDER'}};
  });
  const boundary=[...maps.boundaries.values()][0],ports=(boundary?.cyclic_incidence||[]).map((end,i)=>{const p=boundaryPosition(i,boundary.cyclic_incidence.length),id=`outer:end:${end}`;terminalForEnd.set(end,id);return {id,width:0,height:0,x:p.x,y:p.y,layoutOptions:{'elk.port.side':p.side}};});
  const edges=[...maps.edges.values()].map(e=>({id:`edge:${e.id}`,sources:[portForEnd.get(`${e.id}.from`)||terminalForEnd.get(`${e.id}.from`)],targets:[portForEnd.get(`${e.id}.to`)||terminalForEnd.get(`${e.id}.to`)],layoutOptions:{'elk.insideSelfLoops.yo':'true'}}));
  for(const e of edges)e.labels=[{text:e.id.slice(5),width:Math.max(12,e.id.slice(5).length*7),height:16,layoutOptions:{'elk.edgeLabels.placement':'CENTER'}}];
  const subdivisions=[];
  for(const e of maps.edges.values())if(e.from.startsWith('boundary:')&&e.to.startsWith('boundary:')){
    const id=`route-join:${e.id}`,edge=edges.find(x=>x.id===`edge:${e.id}`),target=edge.targets;
    children.push({id,width:0,height:0,ports:[{id:`${id}:w`,width:0,height:0,x:0,y:0,layoutOptions:{'elk.port.side':'WEST'}},{id:`${id}:e`,width:0,height:0,x:0,y:0,layoutOptions:{'elk.port.side':'EAST'}}],layoutOptions:{'elk.portConstraints':'FIXED_POS'}});
    edge.targets=[`${id}:w`];edges.push({id:`edge:${e.id}:tail`,sources:[`${id}:e`],targets:target});subdivisions.push(`edge:${e.id}`);
  }
  const owner={id:'outer-container',width:100,height:100,children,ports,edges,layoutOptions:{...OPTIONS,'elk.portConstraints':'FIXED_RATIO','elk.insideSelfLoops.activate':'true'}};
  return {id:'diagram-root',children:[owner],layoutOptions:{'elk.algorithm':'layered','elk.hierarchyHandling':'SEPARATE_CHILDREN','elk.padding':'[top=22,left=22,bottom=22,right=22]'},_meta:{portForEnd,terminalForEnd,subdivisions}};
}
function walkLayout(graph){
  const nodes=new Map(),ports=new Map(),edges=new Map();
  function walk(node,ox,oy){const x=ox+(node.x||0),y=oy+(node.y||0);nodes.set(node.id,{...node,absX:x,absY:y});for(const p of node.ports||[])ports.set(p.id,{...p,centerX:x+(p.x||0)+(p.width||0)/2,centerY:y+(p.y||0)+(p.height||0)/2});for(const e of node.edges||[])edges.set(e.id,{...e,sections:(e.sections||[]).map(s=>({...s,startPoint:{x:s.startPoint.x+x,y:s.startPoint.y+y},endPoint:{x:s.endPoint.x+x,y:s.endPoint.y+y},bendPoints:(s.bendPoints||[]).map(p=>({x:p.x+x,y:p.y+y}))}))});for(const c of node.children||[])walk(c,x,y);}
  walk(graph,0,0);
  for(const id of graph._meta?.subdivisions||[]){const a=edges.get(id),b=edges.get(`${id}:tail`);if(a&&b){edges.set(id,{...a,targets:b.targets,sections:[...a.sections,...b.sections]});edges.delete(`${id}:tail`);}}
  // Edge-label positions use their edge container's coordinate frame.
  for(const e of edges.values()){const n=nodes.get(e.container);e.labels=(e.labels||[]).map(l=>({...l,x:l.x+(n?.absX||0),y:l.y+(n?.absY||0)}));}
  return {nodes,ports,edges};
}
function sections(edge){return (edge.sections||[]).flatMap(s=>[s.startPoint,...(s.bendPoints||[]),s.endPoint]);}
function cyclicEqual(a,b){return a.length===b.length&&(!b.length||b.some((_,k)=>b.every((x,i)=>x===a[(i+k)%a.length])));}
function orderedAround(pts,c){return pts.slice().sort((a,b)=>Math.atan2(c.y-a.y,a.x-c.x)-Math.atan2(c.y-b.y,b.x-c.x)).map(p=>p.end);}
function verifyLayout(layout,d){
  const flat=walkLayout(layout),diagnostics=[],endpointByEdge=new Map(),issue=(code,details={})=>diagnostics.push({code,...details});
  const portId=end=>layout._meta?.portForEnd?.get(end)||layout._meta?.terminalForEnd?.get(end);
  const point=end=>{const p=flat.ports.get(portId(end));return p?{end,x:p.centerX,y:p.centerY}:null;};
  for(const e of d.edges){const le=flat.edges.get(`edge:${e.id}`),sp=point(`${e.id}.from`),tp=point(`${e.id}.to`);if(!le){issue('missing_edge_route',{edge:e.id});continue;}const pts=sections(le);if(!sp||!tp||pts.length<2){issue('missing_endpoint_geometry',{edge:e.id});continue;}const expectedSections=layout._meta.subdivisions.includes(`edge:${e.id}`)?2:1;if(le.sections.length!==expectedSections)issue('missing_route_section',{edge:e.id});for(let i=1;i<le.sections.length;i++){const a=le.sections[i-1].endPoint,b=le.sections[i].startPoint;if(Math.hypot(a.x-b.x,a.y-b.y)>.01)issue('discontinuous_route',{edge:e.id});}if(le.sources?.[0]!==portId(`${e.id}.from`)||le.targets?.[0]!==portId(`${e.id}.to`))issue('route_owner_mismatch',{edge:e.id});if(Math.hypot(pts[0].x-sp.x,pts[0].y-sp.y)>.01)issue('source_endpoint_mismatch',{edge:e.id});if(Math.hypot(pts.at(-1).x-tp.x,pts.at(-1).y-tp.y)>.01)issue('target_endpoint_mismatch',{edge:e.id});endpointByEdge.set(e.id,{source:pts[0],target:pts.at(-1)});}
  if(flat.edges.size!==d.edges.length)issue('extra_edge_route');
  for(const v of d.vertices){const n=flat.nodes.get(`vertex:${v.id}`);if(!n){issue('missing_tensor_vertex',{vertex:v.id});continue;}const actual=orderedAround(v.cyclic_incidence.map(point).filter(Boolean),{x:n.absX+n.width/2,y:n.absY+n.height/2});if(!cyclicEqual(actual,v.cyclic_incidence))issue('local_cyclic_order',{vertex:v.id,expected:v.cyclic_incidence,actual});}
  const outer=flat.nodes.get('outer-container');
  for(const b of d.boundaries||[]){const pts=b.cyclic_incidence.map(point);if(pts.some(x=>!x)||!outer){issue('missing_boundary_endpoint',{boundary:b.id});continue;}if(!pts.length)continue;const center={x:outer.absX+outer.width/2,y:outer.absY+outer.height/2};if(!cyclicEqual(orderedAround(pts,center),b.cyclic_incidence))issue('boundary_cycle',{boundary:b.id});const root=pts[0];if(Math.abs(root.x-outer.absX)>.01||Math.abs(root.y-center.y)>.01)issue('boundary_root_not_west',{boundary:b.id});for(let i=0;i<pts.length;i++){const p=pts[i];if(Math.min(Math.abs(p.x-outer.absX),Math.abs(p.x-outer.absX-outer.width),Math.abs(p.y-outer.absY),Math.abs(p.y-outer.absY-outer.height))>.01||p.x<outer.absX-.01||p.x>outer.absX+outer.width+.01||p.y<outer.absY-.01||p.y>outer.absY+outer.height+.01)issue('endpoint_not_on_boundary',{end:p.end});for(let j=0;j<i;j++)if(Math.hypot(p.x-pts[j].x,p.y-pts[j].y)<.01)issue('coincident_boundary_ends',{ends:[p.end,pts[j].end]});}for(const v of d.vertices){const n=flat.nodes.get(`vertex:${v.id}`);if(n&&(n.absX<outer.absX||n.absY<outer.absY||n.absX+n.width>outer.absX+outer.width||n.absY+n.height>outer.absY+outer.height))issue('tensor_outside_boundary',{vertex:v.id});}}
  return {ok:diagnostics.length===0,diagnostics,endpointByEdge,flat};
}
async function layoutDiagram(d,options={}){const g=buildElkGraph(d),meta=g._meta;delete g._meta;const result=await (options.elk||new ElkConstructor()).layout(g);result._meta=meta;return {graph:result,verification:verifyLayout(result,d)};}
function componentLines(c={},d={}){const wires=(d.edges||[]).filter(e=>e.from.startsWith('boundary:')&&e.to.startsWith('boundary:')),out=[];for(const e of wires)out.push(`δ(i_${e.id}.from, i_${e.id}.to) — identity wire, two external indices`);if(c.latex&&!(wires.length&&c.latex==='1'))out.push(c.latex);for(const f of c.factors||[])out.push(`${f.symbol||f.operator}[${(f.inputs||[]).join(', ')}; ${(f.outputs||[]).join(', ')}]`);out.push(`summed: ${(c.summed_edges||[]).join(', ')||'none'}`);out.push(`free in: ${(c.free_inputs||[]).join(', ')||'none'}; free out: ${(c.free_outputs||[]).join(', ')||'none'}`);return out;}
function svgString(record,d){
  const {graph,verification}=record,{flat}=verification,marker=`arrow-${esc(d.id)}`,out=[`<svg xmlns="http://www.w3.org/2000/svg" class="elk-diagram" viewBox="0 0 ${graph.width} ${graph.height}" role="img" aria-label="${esc(d.id)}"><defs><marker id="${marker}" markerWidth="7" markerHeight="6" refX="6" refY="3" orient="auto"><path d="M0,0 L7,3 L0,6 z" fill="#172033"/></marker></defs>`];
  for(const e of d.edges){const le=flat.edges.get(`edge:${e.id}`);if(!le)continue;const pts=sections(le);if(pts.length<2)continue;out.push(`<path data-edge="${esc(e.id)}" d="${pts.map((p,i)=>`${i?'L':'M'}${p.x},${p.y}`).join(' ')}" fill="none" stroke="#172033" stroke-width="1.7" stroke-linejoin="round" marker-end="url(#${marker})"/>`);for(const l of le.labels||[])out.push(`<text class="edge-label" x="${l.x}" y="${l.y+12}">${esc(l.text)}</text>`);}
  const glyph={M:'M',Delta:'Δ',S:'S',Eta:'η',Epsilon:'ε'};
  for(const v of d.vertices){const n=flat.nodes.get(`vertex:${v.id}`);if(n)out.push(`<g data-vertex="${esc(v.id)}"><rect x="${n.absX}" y="${n.absY}" width="${n.width}" height="${n.height}" rx="6" fill="white" stroke="#748095" stroke-width=".8"/><text class="operator" x="${n.absX+n.width/2}" y="${n.absY+n.height/2+8}" text-anchor="middle">${esc(glyph[v.operator]||v.operator)}</text></g>`);}
  if(!d.edges.length&&!d.vertices.length)out.push(`<text class="operator" x="${graph.width/2}" y="${graph.height/2}" text-anchor="middle">1</text>`);out.push('</svg>');return out.join('');
}
const api={buildElkGraph,layoutDiagram,validateDiagram,verifyLayout,svgString,componentLines,endParts,ownerParts};
if(typeof module!=='undefined'&&module.exports)module.exports=api;
if(typeof globalThis!=='undefined')globalThis.ElkDiagramBackend=api;
