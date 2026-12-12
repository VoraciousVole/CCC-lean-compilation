import Lake
open Lake DSL

package «ccc-lean-compilation» where
  version := v!"0.1.0"

@[default_target]
lean_lib FormalCCC where
  globs := #[.one `FormalCCC, .submodules `FormalCCC]
