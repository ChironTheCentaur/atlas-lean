#!/bin/bash
for f in /home/user/w/irpack/*.tgz; do tar xzf $f -C / || { echo "unpack FAIL $f"; exit 1; }; done; echo unpacked
