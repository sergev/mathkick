# Mathkick for VS Code

This extension supports the Mathkick proof assistant in VS Code. It runs `mkick lsp`, the language server described in [doc/Editor.md](../doc/Editor.md), which gives:

- syntax highlighting of `.math` files;
- errors and warnings as you type;
- the **goal panel**: the goals before and after the tactic at the cursor;
- the type and documentation of a name on hover, and go to definition, also into the standard library;
- completion of names, fields, methods, hypotheses, and tactics;
- formatting with `mkick fmt`, on save by default.

## Installing

1. Install `mkick` on your `PATH`: `make install` in the repository puts it in `~/.local/bin`.
2. Build the extension, which needs Node.js and npm: `make vscode` in the repository writes `vscode/mathkick-<version>.vsix`.
3. Install it: `code --install-extension vscode/mathkick-<version>.vsix`, or *Extensions: Install from VSIX…* in VS Code.

## Settings

| Setting | Default | Meaning |
|:---|:---|:---|
| `mathkick.path` | `mkick` | the `mkick` command |
| `mathkick.serverArgs` | `[]` | options of `mkick lsp`, as `-maxmem=2GiB` or `-timeout=30s` |
| `mathkick.showGoalsOnOpen` | `true` | open the goal panel with the first Mathkick file |

The commands *Mathkick: Show Goals* and *Mathkick: Restart Language Server* are in the command palette.

## Checking by hand

`npm test` runs `mkick lsp` through the protocol library of the VS Code client. What it cannot see, check by hand after a change to the extension:

1. Open the repository's `examples/` folder in VS Code with the extension installed.
2. Open `exercises/sort.math`: keywords, tactics, comments, and strings are highlighted, and the goal panel opens beside the editor.
3. Move the cursor through the proof of `InsertPerm`: the panel shows the goals before and after each tactic, and "No proof at the cursor." outside proofs.
4. Change `exact list.PermRefl(_)` to `exact list.PermRefl(x)`: an error appears within a second, with the goal in its notes; undo, and it goes away.
5. Hover over `list.Perm`: its type and documentation. Go to its definition: a read-only copy of `std/list/perm.math` opens.
6. Type `xs.` in a proof with a list hypothesis `xs`: completion offers `Length`, `Reverse`, and the other list methods.
7. Misindent a line and save: it is formatted.
