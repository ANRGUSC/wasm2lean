#!/bin/sh
# Linux only. Monitor only Lean working in this checkout's generated directory.
# Redirect stdout to the run's watchdog.log. A signal fails that entire file.
set -eu
limit=${W2L_RSS_LIMIT_KB:-7000000}
case "$limit" in ''|*[!0-9]*|0) echo "Invalid memory limit" >&2; exit 2 ;; esac
gen="$(pwd)/lean/Generated"
while true; do
    for pid in $(pgrep -x lean || true); do
        [ "$(readlink "/proc/$pid/cwd" || true)" = "$gen" ] || continue
        args=$(tr '\0' ' ' < "/proc/$pid/cmdline" 2>/dev/null) || continue
        case "$args" in *E_rust_*) ;; *) continue ;; esac
        rss=$(awk '/^VmRSS:/ { print $2 }' "/proc/$pid/status" 2>/dev/null) || continue
        if [ -n "$rss" ] && [ "$rss" -gt "$limit" ]; then
            if kill "$pid" 2>/dev/null; then
                echo "$(date -u '+%F %T') Lean did not finish: pid=$pid rss_kb=$rss limit=$limit $args"
            fi
        fi
    done
    sleep 2
done
