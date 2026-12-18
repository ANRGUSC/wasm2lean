// shared ownership: Rc, Weak and RefCell; counts, cycles broken by weak links, a double borrow
use std::cell::RefCell;
use std::rc::{Rc, Weak};

struct Dept { name: String, members: RefCell<Vec<Rc<Person>>> }
struct Person { name: String, dept: RefCell<Weak<Dept>>, friends: RefCell<Vec<Weak<Person>>> }

impl Drop for Dept { fn drop(&mut self) { println!("dept {} closed", self.name); } }
impl Drop for Person { fn drop(&mut self) { println!("person {} gone", self.name); } }

fn person(name: &str) -> Rc<Person> {
    Rc::new(Person { name: name.to_string(), dept: RefCell::new(Weak::new()), friends: RefCell::new(Vec::new()) })
}

fn join(d: &Rc<Dept>, p: &Rc<Person>) {
    d.members.borrow_mut().push(Rc::clone(p));
    *p.dept.borrow_mut() = Rc::downgrade(d);
}

fn main() {
    let how = std::env::args().nth(1).unwrap_or_default();
    let eng = Rc::new(Dept { name: "eng".to_string(), members: RefCell::new(Vec::new()) });
    let ops = Rc::new(Dept { name: "ops".to_string(), members: RefCell::new(Vec::new()) });
    let (ann, bob, cyd) = (person("ann"), person("bob"), person("cyd"));
    join(&eng, &ann);
    join(&eng, &bob);
    join(&ops, &cyd);
    ann.friends.borrow_mut().push(Rc::downgrade(&bob));
    bob.friends.borrow_mut().push(Rc::downgrade(&ann));
    bob.friends.borrow_mut().push(Rc::downgrade(&cyd));
    println!("ann: strong {} weak {}", Rc::strong_count(&ann), Rc::weak_count(&ann));
    println!("eng: strong {} weak {}", Rc::strong_count(&eng), Rc::weak_count(&eng));
    for p in [&ann, &bob, &cyd] {
        let d = p.dept.borrow().upgrade().map(|d| d.name.clone()).unwrap_or_else(|| "none".into());
        let f: Vec<String> = p.friends.borrow().iter().filter_map(|w| w.upgrade()).map(|f| f.name.clone()).collect();
        println!("{} works in {}, friends {:?}", p.name, d, f);
    }
    drop(ops);
    println!("after closing ops, cyd works in {:?}", cyd.dept.borrow().upgrade().map(|d| d.name.clone()));
    drop(cyd);
    println!("bob's friends now: {:?}", bob.friends.borrow().iter().map(|w| w.upgrade().map(|f| f.name.clone())).collect::<Vec<_>>());
    match how.as_str() {
        "double" => {
            let members = eng.members.borrow();
            println!("{} members while adding one more", members.len());
            join(&eng, &person("dee"));
        }
        "try" => {
            let _members = eng.members.borrow();
            println!("try_borrow_mut fails: {}", eng.members.try_borrow_mut().is_err());
        }
        "unwrap" => {
            let lost = Rc::downgrade(&person("eve"));
            println!("{}", lost.upgrade().expect("eve is still here").name);
        }
        "cycle" => {
            // a strong cycle: neither is dropped
            struct Loop { name: &'static str, next: RefCell<Option<Rc<Loop>>> }
            impl Drop for Loop { fn drop(&mut self) { println!("loop {} dropped", self.name); } }
            let a = Rc::new(Loop { name: "a", next: RefCell::new(None) });
            let b = Rc::new(Loop { name: "b", next: RefCell::new(Some(Rc::clone(&a))) });
            *a.next.borrow_mut() = Some(Rc::clone(&b));
            println!("cycle: a {} b {}", Rc::strong_count(&a), Rc::strong_count(&b));
        }
        _ => {}
    }
    println!("end of main");
}
