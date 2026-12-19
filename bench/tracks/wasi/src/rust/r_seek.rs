// seeking in a file: write records, read one back, overwrite, truncate
use std::fs::OpenOptions;
use std::io::{Read, Seek, SeekFrom, Write};
fn main() -> std::io::Result<()> {
    let mut f = OpenOptions::new().read(true).write(true).create(true).truncate(true).open("records.bin")?;
    for i in 0u32..10 {
        f.write_all(&(i * i).to_le_bytes())?;
        f.write_all(format!("rec{:02}", i).as_bytes())?;
    }
    println!("length after writing: {}", f.stream_position()?);
    f.seek(SeekFrom::Start(7 * 9))?;
    let mut rec = [0u8; 9];
    f.read_exact(&mut rec)?;
    println!("record 7: {} {:?}", u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]), std::str::from_utf8(&rec[4..]).unwrap());
    f.seek(SeekFrom::Current(-5))?;
    f.write_all(b"SEVEN")?;
    let end = f.seek(SeekFrom::End(-9))?;
    let mut last = Vec::new();
    f.read_to_end(&mut last)?;
    println!("last record starts at {}: {:?}", end, String::from_utf8_lossy(&last[4..]));
    f.set_len(27)?;
    println!("length after truncation: {}", f.seek(SeekFrom::End(0))?);
    f.seek(SeekFrom::Start(0))?;
    let mut all = Vec::new();
    f.read_to_end(&mut all)?;
    println!("{} bytes left, the names: {:?}", all.len(), all.chunks(9).map(|c| String::from_utf8_lossy(&c[4..]).into_owned()).collect::<Vec<_>>());
    Ok(())
}
