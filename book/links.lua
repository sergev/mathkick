-- Copyright (c) 2026 Serge Vakulenko
-- SPDX-License-Identifier: Apache-2.0

-- The chapters are separate files on GitHub, and one document in the PDF.
-- A link to a section of a chapter becomes a link inside the document, and
-- a link to another file of the repository a link to GitHub.
local repo = "https://github.com/sergev/mathkick/blob/main/"

function Link(el)
  local anchor = el.target:match("^%d%d_[%w_]+%.md(#.+)$")
  if anchor then
    el.target = anchor
  elseif el.target:match("^%.%./") then
    el.target = repo .. el.target:sub(4)
  elseif el.target == "LICENSE" then
    el.target = repo .. "book/LICENSE"
  elseif el.target:match("^%d%d_") then
    error("link to a chapter without a section: " .. el.target)
  end
  return el
end

-- The preface and its sections have no numbers, so the chapters' numbers
-- are those of their files.
local preface = false

function Header(el)
  if el.level == 1 then
    preface = el.identifier == "preface"
  end
  if preface then
    el.classes:insert("unnumbered")
  end
  return el
end
