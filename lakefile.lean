import Lake
open Lake DSL

package e600amplify156verify where

require conjectures from git "https://github.com/CGandGameEngineLearner/goldbach-proofs" @ "62debbef78232e210499bf61e49974fa94965c0a" / "lean"

@[default_target]
lean_lib Verify where
  globs := #[.submodules `Verify]
