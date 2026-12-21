# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: Apache-2.0

PANDOC ?= pandoc

# The book is one PDF, of the chapters in order. The styles are those of
# the documents in doc/.
BOOK     = Theorem_Proving_In_Mathkick.pdf
CHAPTERS = $(sort $(wildcard [0-9][0-9]_*.md))
STYLES   = ../doc/style.typ book.typ
FILTERS  = ../doc/pipes.lua links.lua
PANDOCFLAGS = -f markdown+gfm_auto_identifiers --pdf-engine=typst --columns=200 \
	--toc --toc-depth=2 --number-sections --metadata-file=metadata.yaml \
	$(addprefix --include-in-header=,$(STYLES)) $(addprefix --lua-filter=,$(FILTERS)) \
	-V papersize=a4 -V margin.x=2.5cm -V margin.y=2.5cm

all: $(BOOK)

$(BOOK): $(CHAPTERS) $(STYLES) $(FILTERS) metadata.yaml Makefile
	$(PANDOC) $(PANDOCFLAGS) $(CHAPTERS) -o $@

clean:
	rm -f $(BOOK)

.PHONY: all clean
