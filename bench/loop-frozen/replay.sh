#!/bin/sh
# Export every safe declaration in the registered lift, rank, boundary
# and comparison namespaces, with its full dependency closure. The total
# theorem counts in the imported environment include Lean-generated
# auxiliary declarations. The two public theorems per comparison are
# separately audited in the sweep scripts.
set -eu

for spec in AsglobalsO0=65 AsglobalsO3=61 AsloopsO0=82 AsloopsO3=78 \
            AsmemoryO0=68 AsmemoryO3=66 AsrecursionO0=55 AsrecursionO3=53 \
            AssortO0=67 AssortO3=63 AscrcO0=61 AscrcO3=59 \
            ClangO1=91 ClangOs=83 SignedLoopRank=19 RecursiveRank=13 FactBoundary=2 \
            Case00Ranked=2 Case01Ranked=3 Case02Ranked=3 Case03Ranked=3 \
            Case04Ranked=2 Case05Ranked=2 Case06Ranked=2 Case07Ranked=2 \
            Case08Ranked=2 Case09Ranked=2 Case10Ranked=3 Case11Ranked=3 \
            Case12Ranked=2 Case13Ranked=3 sum=6 sum_sq=6 count_neg=6 max_elem=7
do
  set -- "$@" --namespace-count "$spec"
done

exec python3 bench/nanoda.py LoopCampaign "$@"
