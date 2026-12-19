#!/bin/sh
# Regenerates the data modules of Table 1, row 9 (X_Delta(31)), in order. Run from this directory.
# Input: ../explore-t1/data_r9.sobj (integral echelon basis of S_2(Gamma_Delta(31)) and the six
# canonical quadrics, from ../explore-t1/setup.sage r9).
set -e
for s in geo_compute geo_certs geo_k5b geo_k5c geo_emit geo_kemit rank2_emit forms forms_emit; do
  echo "== $s"
  timeout 1800 sage $s.sage
done
