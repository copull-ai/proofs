// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';
const mod = new WebAssembly.Module(readFileSync('sha256.wasm'));
assert.deepEqual(WebAssembly.Module.imports(mod), []);
const api = new WebAssembly.Instance(mod).exports;
assert.deepEqual(Object.keys(api).sort(), ['memory','sha_final','sha_init','sha_input','sha_update']);
assert.equal(api.memory.buffer.byteLength,196608);
const t = new Uint8Array(api.memory.buffer);
const p = api.sha_input();
assert(p>0 && p+65536<=t.length);
assert.equal(api.sha_update(0),0);
assert.equal(api.sha_final(),0);
const src = readFileSync(0);
let offset=0;
function word() {const x=src.readUInt32LE(offset);offset+=4;return x;}
const rows=word();
const out=Buffer.alloc(rows*32);
for(let j=0;j<rows;j++){
  const n=word(),count=word(),start=offset;
  offset+=n;
  assert.equal(api.sha_init(),1);
  assert.equal(api.sha_update(65537),0);
  assert.equal(api.sha_update(-1),0);
  let pos=start;
  for(let i=0;i<count;i++){
    const len=word();
    assert(len<=65536 && pos+len<=start+n);
    t.set(src.subarray(pos,pos+len),p);
    assert.equal(api.sha_update(len),1);
    pos+=len;
  }
  assert.equal(pos,start+n);
  const digest=api.sha_final();
  assert(digest>0 && digest+32<=t.length && (digest>=p+65536||digest+32<=p));
  out.set(t.subarray(digest,digest+32),32*j);
  assert.equal(api.sha_final(),0);
  assert.equal(api.sha_update(0),0);
}
assert.equal(offset,src.length);
writeFileSync(1,out);
