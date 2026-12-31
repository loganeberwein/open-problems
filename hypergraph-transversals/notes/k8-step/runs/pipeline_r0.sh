#!/bin/bash
cd /home/claude/pkg/k8-step
export REAL_LOG=runs/real_removed REAL_TL=120 REAL_LRAT=0
T7="{5:13,7:14,9:15,('r',0):15,('r',1):14,('r',2):16}"
T8="{5:14,7:13,9:15,('r',0):15,('r',1):16,('r',2):14}"
date; python3 -u run_step.py --k 7 --table "$T7" --workers 2 --rmax 0 --out runs/k7_r0.jsonl > runs/k7_r0.log 2>&1
date; python3 -u run_step.py --k 8 --table "$T8" --workers 2 --rmax 0 --real-max-m 5 --out runs/k8_r0_pass1.jsonl > runs/k8_r0_pass1.log 2>&1
python3 - <<'P'
import json
out=open('runs/k8_r0_pass1_nonleaf7.jsonl','w')
for l in open('runs/k8_r0_pass1.jsonl'):
    s=json.loads(l)
    if not s['leaf'] and any(c==7 for d,c in s['comps']): out.write(l)
P
date; python3 -u run_step.py --k 8 --table "$T8" --workers 2 --rmax 0 --real-max-m 7 --items-from runs/k8_r0_pass1_nonleaf7.jsonl --out runs/k8_r0_pass2.jsonl > runs/k8_r0_pass2.log 2>&1
date; echo r0 pipeline done
