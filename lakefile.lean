import Lake
open Lake DSL

package h51scratchown where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib Verify where
  roots := #[`Verify.H51Batch1, `Verify.H51Batch2,
    `Verify.H51Batch3, `Verify.H51Batch4]
