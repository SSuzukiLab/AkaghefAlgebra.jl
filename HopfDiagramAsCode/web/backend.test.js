const test=require('node:test'),assert=require('node:assert/strict');
const B=require('./elk_backend.js'),fixtures=require('./fixtures.json');
test('24 Julia-generated axiom sides preserve actual returned geometry',async()=>{
  for(const f of fixtures){const r=await B.layoutDiagram(f.diagram);assert.equal(r.verification.ok,true,`${f.id}: ${JSON.stringify(r.verification.diagnostics)}`);}
});
test('swapping two local returned ports is rejected',async()=>{
  const f=fixtures[0],r=await B.layoutDiagram(f.diagram),n=r.graph.children[0].children[0];
  const a=n.ports[1],b=n.ports[2];[a.x,b.x]=[b.x,a.x];[a.y,b.y]=[b.y,a.y];
  assert(B.verifyLayout(r.graph,f.diagram).diagnostics.some(x=>x.code==='local_cyclic_order'));
});
test('missing returned boundary endpoint is rejected',async()=>{
  const f=fixtures[0],r=await B.layoutDiagram(f.diagram);r.graph.children[0].ports.pop();
  assert(B.verifyLayout(r.graph,f.diagram).diagnostics.some(x=>x.code==='missing_boundary_endpoint'));
});
test('wrong returned wire endpoint is rejected',async()=>{
  const f=fixtures[0],r=await B.layoutDiagram(f.diagram);r.graph.children[0].edges[0].sections[0].startPoint.x+=10;
  assert(B.verifyLayout(r.graph,f.diagram).diagnostics.some(x=>x.code==='source_endpoint_mismatch'));
});
test('boundary root shifted from true west is rejected',async()=>{
  const f=fixtures[0],r=await B.layoutDiagram(f.diagram);r.graph.children[0].ports[0].y+=10;
  assert(B.verifyLayout(r.graph,f.diagram).diagnostics.some(x=>x.code==='boundary_root_not_west'));
});
test('swapped boundary cycle geometry is rejected',async()=>{
  const f=fixtures[0],r=await B.layoutDiagram(f.diagram),p=r.graph.children[0].ports;
  [p[1].x,p[2].x]=[p[2].x,p[1].x];[p[1].y,p[2].y]=[p[2].y,p[1].y];
  assert(B.verifyLayout(r.graph,f.diagram).diagnostics.some(x=>x.code==='boundary_cycle'));
});
test('identity subdivision remains one contiguous wire; broken join is rejected',async()=>{
  const f=fixtures[3],r=await B.layoutDiagram(f.diagram);
  assert.equal(r.verification.flat.edges.size,1);assert.equal(f.diagram.vertices.length,0);
  r.graph.children[0].edges[1].sections[0].startPoint.y+=9;
  assert(B.verifyLayout(r.graph,f.diagram).diagnostics.some(x=>x.code==='discontinuous_route'));
});
test('boundary cycle omissions and duplicate incidence reject before ELK',()=>{
  const d=structuredClone(fixtures[0].diagram);d.boundaries[0].cyclic_incidence.pop();assert.throws(()=>B.buildElkGraph(d),/exactly/);
  const e=structuredClone(fixtures[0].diagram);e.vertices[0].cyclic_incidence[1]=e.vertices[0].cyclic_incidence[0];assert.throws(()=>B.buildElkGraph(e),/exactly/);
});
test('identity component display distinguishes two free indices from scalar one',()=>{
  const f=fixtures[3],s=B.componentLines(f.components,f.diagram).join('\n');assert.match(s,/δ/);assert.match(s,/two external indices/);assert.match(s,/free in: id; free out: id/);
});
