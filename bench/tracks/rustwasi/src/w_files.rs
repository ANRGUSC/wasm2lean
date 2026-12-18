// files through std::fs and buffered writers; errors as values and one unwrap on a missing file
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Read, Seek, SeekFrom, Write};

fn main() -> std::io::Result<()> {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "all".to_string());
    // a table written through a buffer larger than one write
    {
        let mut w = BufWriter::with_capacity(512, File::create("table.csv")?);
        writeln!(w, "n,square,cube")?;
        for n in 0..200u64 { writeln!(w, "{},{},{}", n, n * n, n * n * n)?; }
        w.flush()?;
    }
    let f = File::open("table.csv")?;
    let mut rows = 0;
    let mut total = 0u64;
    for line in BufReader::with_capacity(64, f).lines().skip(1) {
        let line = line?;
        let cube: u64 = line.rsplit(',').next().unwrap().parse().unwrap();
        total += cube;
        rows += 1;
    }
    println!("table.csv: {} rows, cubes sum to {}, {} bytes", rows, total, fs::metadata("table.csv")?.len());
    // random access
    let mut f = fs::OpenOptions::new().read(true).write(true).open("table.csv")?;
    f.seek(SeekFrom::Start(2))?;
    f.write_all(b"SQUARE")?;
    f.seek(SeekFrom::End(-12))?;
    let mut tail = String::new();
    f.read_to_string(&mut tail)?;
    println!("tail {:?}", tail);
    f.seek(SeekFrom::Start(0))?;
    let mut head = [0u8; 14];
    f.read_exact(&mut head)?;
    println!("head {:?}", String::from_utf8_lossy(&head));
    drop(f);
    // copies and removal
    fs::create_dir_all("out/deep")?;
    println!("copied {} bytes", fs::copy("table.csv", "out/deep/copy.csv")?);
    fs::rename("table.csv", "out/table.csv")?;
    let mut names: Vec<String> = fs::read_dir("out")?.map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    names.sort();
    println!("out: {:?}", names);
    fs::remove_file("out/deep/copy.csv")?;
    fs::remove_dir("out/deep")?;
    match mode.as_str() {
        "given" => {
            let text = fs::read_to_string("given.txt").unwrap();
            println!("given.txt: {} lines", text.lines().count());
        }
        "question" => { let n = fs::read("given.txt")?.len(); println!("given.txt: {} bytes", n); }
        "exists" => fs::File::create_new("out/table.csv").map(|_| ())?,
        _ => {}
    }
    Ok(())
}
