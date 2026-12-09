// Package std embeds the standard library's source, starting with the
// prelude (spec §6.13).
package std

import "embed"

// Prelude holds the files of the package std/prelude.
//
//go:embed prelude/*.math
var Prelude embed.FS

// FS holds the standard library: a directory per package, as "list" for
// the package std/list.
//
//go:embed */*.math
var FS embed.FS
