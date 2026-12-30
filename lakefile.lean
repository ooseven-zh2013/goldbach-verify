import Lake
open Lake DSL

package e772amplify197verify where

require conjectures from git "https://github.com/CGandGameEngineLearner/goldbach-proofs" @ "ac107211fffc3df8c52a4252f3010477c7902ec1" / "lean"

@[default_target]
lean_lib Verify where
  globs := #[.submodules `Verify]
