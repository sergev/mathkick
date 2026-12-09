// Command mkick is the Mathkick proof checker.
//
// Usage:
//
//	mkick prove [-color=auto|always|never] [files or directories]
//	mkick export [-o file] [files or directories]
//	mkick fmt [-l] [-w] [-d] [files or directories]
//	mkick lsp [-log=file] [-maxmem=size] [-timeout=duration]
//
// A directory is a package; files named on the command line form one
// package. Directives print to standard output, and diagnostics to
// standard error.
package main

import (
	"fmt"
	"io"
	"os"
)

const usage = `usage: mkick <command> [arguments]

Commands:
	prove   check packages
	export  check packages and write their kernel records for mverify
	fmt     format source files
	lsp     run the language server on standard input and output

Run "mkick <command> -h" for the options of a command.
`

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

// run executes a command and returns the exit status: 0 for success, 1
// for errors in the input, and 2 for usage errors.
func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	if len(args) == 0 {
		fmt.Fprint(stderr, usage)
		return 2
	}
	switch args[0] {
	case "prove":
		return prove(args[1:], stdout, stderr)
	case "export":
		return exportCmd(args[1:], stdout, stderr)
	case "fmt":
		return format(args[1:], stdin, stdout, stderr)
	case "lsp":
		return serve(args[1:], stdin, stdout, stderr)
	case "help", "-h", "-help", "--help":
		fmt.Fprint(stdout, usage)
		return 0
	}
	fmt.Fprintf(stderr, "mkick: unknown command %q\n%s", args[0], usage)
	return 2
}
