#!/bin/sh
# kill a Lean process of the Rust properties run (a module's files or a comparison of builds)
# that goes above LIMIT kB of resident memory; every kill is logged and counted as
# "Lean did not finish"
LIMIT=${1:-7000000}
while true; do
  for p in $(pgrep -f "lean.*E_rust_"); do
    rss=$(awk '/VmRSS/ {print $2}' /proc/$p/status 2>/dev/null)
    if [ -n "$rss" ] && [ "$rss" -gt "$LIMIT" ]; then
      echo "$(date -u '+%F %T') kill $p rss_kb=$rss limit=$LIMIT $(tr '\0' ' ' < /proc/$p/cmdline)" >> /home/user/scratch/watch_rust.log
      kill $p
    fi
  done
  sleep 2
done
