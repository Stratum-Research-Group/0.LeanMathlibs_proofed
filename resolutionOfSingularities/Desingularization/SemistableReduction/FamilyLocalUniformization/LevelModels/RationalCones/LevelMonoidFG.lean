import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelMonoid
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def levelForms {r m : ℕ} (τ : Fin m → Fin r → ℤ) : (Fin (r + 1) → ℤ) →+ (Fin m → ℤ) where
  toFun a s := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a
  map_zero' := by funext s; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm]
  map_add' a b := by funext s; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_add τ s a b

def posSubNeg (r m : ℕ) : (Fin (r + 1) ⊕ Fin (r + 1) ⊕ Fin m → ℕ) →+ (Fin (r + 1) → ℤ) where
  toFun x j := (x (Sum.inl j) : ℤ) - x (Sum.inr (Sum.inl j))
  map_zero' := by funext j; simp
  map_add' x y := by funext j; simp only [Pi.add_apply, Nat.cast_add]; ring

def projInrInr (r m : ℕ) : (Fin (r + 1) ⊕ Fin (r + 1) ⊕ Fin m → ℕ) →+ (Fin m → ℤ) where
  toFun x s := (x (Sum.inr (Sum.inr s)) : ℤ)
  map_zero' := by funext s; simp
  map_add' x y := by funext s; simp

theorem levelMonoid_fg {r m : ℕ} (τ : Fin m → Fin r → ℤ) : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ).FG := by
  have h := AddSubmonoid.fg_eqLocusM ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForms τ).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.posSubNeg r m)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.projInrInr r m)
  have hmap := h.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.posSubNeg r m)
  convert hmap using 1
  ext a
  constructor
  · intro ha
    let x : Fin (r + 1) ⊕ Fin (r + 1) ⊕ Fin m → ℕ := fun i => match i with
      | .inl j => (a j).toNat
      | .inr (.inl j) => (-a j).toNat
      | .inr (.inr s) => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a).toNat
    have hp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.posSubNeg r m x = a := by
      funext j; simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.posSubNeg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, x]; omega
    refine ⟨x, ?_, hp⟩
    show ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForms τ).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.posSubNeg r m)) x = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.projInrInr r m x
    rw [AddMonoidHom.comp_apply, hp]
    funext s
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForms, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.projInrInr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, x]
    exact (Int.toNat_of_nonneg (ha s)).symm
  · rintro ⟨x, hx, rfl⟩ s
    have hx' : ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForms τ).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.posSubNeg r m)) x = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.projInrInr r m x := hx
    have := congrFun hx' s
    simp only [AddMonoidHom.comp_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForms, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.projInrInr, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]; exact Nat.cast_nonneg _

theorem levelMonoidFG : ∀ (r m : ℕ) (τ : Fin m → Fin r → ℤ), (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ).FG := fun _ _ τ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid_fg τ

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
