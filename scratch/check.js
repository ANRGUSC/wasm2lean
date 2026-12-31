// runs every case for all interesting inputs, against the intended value
const fs=require('fs');const f=x=>x<6000?Math.floor(x/64)+x%8:9, g=x=>x<8192?Math.floor((x%32)/4)+Math.floor(x/32)%16:20;
for(const n of fs.readdirSync(__dirname+'/cases')){const m=new WebAssembly.Module(fs.readFileSync(__dirname+'/cases/'+n+'/x.wasm'));
 let e=new WebAssembly.Instance(m).exports,bad=[],h=/two|stage/.test(n)?g:/lab/.test(n)?(x=>/any/.test(n)?x%8:x+5):f;
 for(let x=0;x<9000;x++){if(/lab/.test(n)&&!/any/.test(n)&&x>=1900)break;if(/store/.test(n))e=new WebAssembly.Instance(m).exports;let v;try{v=e.cc2lean_K(x)>>>0}catch(t){v='trap'};if(v!==h(x))bad.push(x+':'+v)}
 for(const x of [2**31-1,2**31,2**32-1]){if(/lab/.test(n)&&!/any/.test(n))break;const v=e.cc2lean_K(x|0)>>>0;if(v!==h(x))bad.push(x+':'+v)}
 console.log(n,'heap',e.__heap_base.value,'differs',bad.length,bad.slice(0,3).join(' '))}
