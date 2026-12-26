#!/bin/sh
# The code of a function that waits for many calls stays small (#1984): eight
# took 190 KB when each jump back into a loop copied the rest of them, and
# take 7 KB now. The object holds more than code, so the bound is loose.
set -eu
for file in "$@"; do
  case $file in
  *.o) object=$file ;;
  esac
done
size=$(wc -c < "$object")
if [ "$size" -gt 40000 ]; then
  echo "$object is $size bytes, over 40000"
  exit 1
fi
