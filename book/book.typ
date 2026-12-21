// Copyright (c) 2026 Serge Vakulenko
// SPDX-License-Identifier: Apache-2.0

// Settings of the book, after those of doc/style.typ: each chapter starts
// on a new page.
#show heading.where(level: 1): it => {
  pagebreak(weak: true)
  it
}
