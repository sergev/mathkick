// Copyright (c) 2026 Serge Vakulenko
// SPDX-License-Identifier: Apache-2.0

// Settings of the book, after those of doc/style.typ: each chapter starts
// on a new page.
#show heading.where(level: 1): it => {
  pagebreak(weak: true)
  it
}

// The title page takes the place of the title block of pandoc's conf(),
// with the names from metadata.yaml.
#let accent = rgb("#1f5673")
#let title-page(title, subtitle, authors) = page(
  numbering: none,
  margin: (left: 3.4cm, right: 2.5cm, top: 5.2cm, bottom: 2.6cm),
  background: place(left, rect(width: 1.5cm, height: 100%, fill: accent)),
)[
  #set par(justify: false)
  #let kw(s) = text(fill: accent, weight: "bold", s)

  // Narrow enough to break the title before "in".
  #block(width: 10.5cm, text(size: 34pt, weight: "bold", hyphenate: false, title))
  #v(0.9cm, weak: true)
  #line(length: 3.2cm, stroke: 2pt + accent)
  #v(1.1cm, weak: true)

  #set par(leading: 0.75em)
  #for a in authors {
    text(size: 14pt, a.name)
    linebreak()
  }
  #if subtitle != none {
    v(0.6cm, weak: true)
    text(size: 12pt, style: "italic", fill: luma(80), subtitle)
  }

  #v(1fr)
  #block(width: 100%, inset: (x: 16pt, y: 14pt), radius: 3pt, fill: accent.lighten(93%))[
    #set text(font: "DejaVu Sans Mono", size: 10pt)
    #set par(leading: 0.8em)
    #kw("theorem") AndSwap(p, q Prop, h p && q) q && p {\
    #h(4 * 0.6em)#kw("exact") {h.right, h.left}\
    }
  ]
  #v(1.6fr)

  #text(size: 10pt, fill: luma(80))[
    Adapted from _Theorem Proving in Lean 4_ \
    Licensed under the Apache License, Version 2.0
  ]
]

#let doc-conf = conf
#let conf(title: none, subtitle: none, authors: (), ..args, doc) = doc-conf(..args, {
  set document(title: title, author: authors.map(a => content-to-string(a.name)))
  title-page(title, subtitle, authors)
  doc
})
