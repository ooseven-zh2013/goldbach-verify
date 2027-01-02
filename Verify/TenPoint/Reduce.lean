import Verify.TenPoint.Classify5
namespace TenVC

theorem full_mask (v : ℕ) (hv : v < 32) : (0xffffffff : ℕ).testBit v = true := by
  have h : (0xffffffff : ℕ) = 2^32 - 1 := rfl
  rw [h]
  simp [hv]

theorem reduce (menus : ∀ a ∈ ends5, ∀ b ∈ ends5, Solved (tile a b 32)) :
    ∀ H : Set (X → Bool), VC H → Comp H 2 := by
  intro H hv
  apply root5a 0 ?_ H hv (by simp) (by intro h _; exact full_mask _ (block_lt _))
  intro a ha H' hv' _ ha'
  apply root5b a ?_ H' hv' (fun _ => ha') (by intro h _; exact full_mask _ (block_lt _))
  intro b hb H'' hv'' ha'' hb''
  apply menus a ha b hb H'' hv''
  intro h hh
  rw [views]
  exact tile_has (ha'' rfl h hh) (hb'' h hh) 32 (block_lt _)

end TenVC
