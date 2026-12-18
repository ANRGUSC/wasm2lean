// directories: create, list, rename, remove
use std::fs;
fn list(dir: &str) {
    match fs::read_dir(dir) {
        Ok(rd) => {
            let mut names: Vec<String> = rd.filter_map(|e| e.ok()).map(|e| e.file_name().to_string_lossy().into_owned()).collect();
            names.sort();
            println!("{}: {:?}", dir, names);
        }
        Err(e) => println!("{}: {:?}", dir, e.kind()),
    }
}
fn main() {
    if let Err(e) = fs::create_dir("work") { println!("create_dir: {:?}", e.kind()); std::process::exit(1); }
    fs::write("work/one.txt", "1").unwrap();
    fs::write("work/two.txt", "22").unwrap();
    list("work");
    fs::rename("work/one.txt", "work/uno.txt").unwrap();
    list("work");
    println!("remove_dir on a directory with files: {:?}", fs::remove_dir("work").map_err(|e| e.kind()).is_err());
    fs::remove_file("work/uno.txt").unwrap();
    fs::remove_file("work/two.txt").unwrap();
    fs::remove_dir("work").unwrap();
    list("work");
    list(".");
}
