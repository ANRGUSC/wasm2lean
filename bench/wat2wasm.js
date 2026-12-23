// node wat2wasm.js <wabt module dir> in.wat out.wasm
const fs = require('fs');
require(process.argv[2])().then(W => {
  const m = W.parseWat(process.argv[3], fs.readFileSync(process.argv[3], 'utf8'),
    { multi_value: true, bulk_memory: true, sign_extension: true, mutable_globals: true, tail_call: true });
  m.resolveNames(); m.validate();
  fs.writeFileSync(process.argv[4], Buffer.from(m.toBinary({ write_debug_names: true }).buffer));
}).catch(e => { console.error(String(e.message || e)); process.exit(1); });
