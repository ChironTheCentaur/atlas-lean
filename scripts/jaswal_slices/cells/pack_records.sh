#!/usr/bin/env bash
# usage: pack_records.sh R [R ...]   (12-30, project folder at its 50,000-entry cap)
# Packs the record files of a DONE batch folder into R/RECORDS.tgz and removes the loose copies, so a batch keeps
# 3 entries (the folder, DONE, RECORDS.tgz) instead of 14. Nothing is lost: every packed file is read back from
# the final tar and compared by sha256 before any loose copy goes; a mismatch keeps everything and exits 1.
# DONE stays loose (sweep.sh, rebuild_cloud.sh and rebuild_status.sh test for it). Subfolders are left alone.
# A folder without DONE, or with nothing loose to pack, is skipped. Re-runnable: a second run finds nothing to do;
# a loose file newer than an existing RECORDS.tgz is refused (exit 1), never merged.
set -u
rc=0
for R in "$@"; do
  R=${R%/}; [ -f "$R/DONE" ] || { echo "$R: no DONE, skipped"; continue; }
  mapfile -t F < <(cd "$R" && find . -maxdepth 1 -type f ! -name DONE ! -name RECORDS.tgz ! -name 'RECORDS.tgz.*' -printf '%f\n' | sort)
  [ ${#F[@]} = 0 ] && continue
  [ -e "$R/RECORDS.tgz" ] && { echo "$R: RECORDS.tgz exists and ${#F[@]} loose files remain: not merged"; rc=1; continue; }
  T=$R/RECORDS.tgz.$$
  ( cd "$R" && tar czf "RECORDS.tgz.$$" -- "${F[@]}" ) || { rm -f "$T"; echo "$R: tar write failed"; rc=1; continue; }
  mv "$T" "$R/RECORDS.tgz" || { rm -f "$T"; echo "$R: rename failed"; rc=1; continue; }
  # read back every member from the final tar against its loose file
  ok=1; n=$(tar tzf "$R/RECORDS.tgz" | wc -l); [ "$n" = ${#F[@]} ] || ok=0
  for f in "${F[@]}"; do
    [ "$(tar xzf "$R/RECORDS.tgz" -O -- "$f" 2>/dev/null | sha256sum | cut -c1-64)" = "$(sha256sum < "$R/$f" | cut -c1-64)" ] || { ok=0; break; }
  done
  if [ $ok = 1 ]; then for f in "${F[@]}"; do rm -f -- "${R:?}/${f:?}"; done; echo "$R: packed ${#F[@]} files"
  else echo "$R: read-back mismatch, loose files kept"; rm -f "$R/RECORDS.tgz"; rc=1; fi
done
exit $rc
