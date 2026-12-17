import Mathlib
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding

theorem pow_surjective_units (κ : Type u) [Field κ] [IsAlgClosed κ] {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun a : κˣ => a ^ n) := by
  intro a
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : κ) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact a.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

theorem exists_hom_eq_one_and_eq_of_irrational (κ : Type u) [Field κ] [IsAlgClosed κ] (γ₀ : ℝ) (hγ₀ : Irrational γ₀) (l : κˣ) :
    ∃ χ : Multiplicative ℝ →* κˣ, χ (Multiplicative.ofAdd 1) = 1 ∧ χ (Multiplicative.ofAdd γ₀) = l := by
  let _ : DivisibleBy (Additive κˣ) ℤ := divisibleByOfSMulRightSurj (Additive κˣ) ℤ (fun {n} hn a => by
    obtain ⟨z, hz⟩ := pow_surjective_units κ (Int.natAbs_ne_zero.2 hn) (Additive.toMul a)
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul z, ?_⟩
      show n • Additive.ofMul z = a
      rw [h, natCast_zsmul]
      exact congrArg Additive.ofMul hz
    · refine ⟨Additive.ofMul z⁻¹, ?_⟩
      show n • Additive.ofMul z⁻¹ = a
      rw [h, neg_smul, natCast_zsmul, ofMul_inv, smul_neg, neg_neg]
      exact congrArg Additive.ofMul hz)
  have hB : Module.Baer ℤ (Additive κˣ) := Module.Baer.of_divisible _
  let f : ℤ × ℤ →+ ℝ :=
    { toFun := fun p => (p.1 : ℝ) + (p.2 : ℝ) * γ₀
      map_zero' := by simp
      map_add' := fun p q => by push_cast [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have h' : (a : ℝ) + (b : ℝ) * γ₀ = 0 := h
    by_cases hb : b = 0
    · subst hb
      have : (a : ℝ) = 0 := by simpa using h'
      have ha : a = 0 := by exact_mod_cast this
      rw [ha]; rfl
    · exfalso
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      apply hγ₀
      refine ⟨(-a : ℚ) / b, ?_⟩
      push_cast
      field_simp
      linarith
  let g : ℤ × ℤ →+ Additive κˣ :=
    { toFun := fun p => p.2 • Additive.ofMul l
      map_zero' := by simp
      map_add' := fun p q => by rw [Prod.snd_add, add_smul] }
  obtain ⟨h, hh⟩ := hB.extension_property_addMonoidHom f hf g
  refine ⟨{ toFun := fun x => Additive.toMul (h (Multiplicative.toAdd x))
            map_one' := by simp
            map_mul' := fun x y => by simp }, ?_, ?_⟩
  · have := congrArg (fun φ : ℤ × ℤ →+ Additive κˣ => φ (1, 0)) hh
    have e : f (1, 0) = 1 := by simp [f]
    simp only [AddMonoidHom.comp_apply, e] at this
    have e2 : g (1, 0) = 0 := by simp [g]
    rw [e2] at this
    exact congrArg Additive.toMul this
  · have := congrArg (fun φ : ℤ × ℤ →+ Additive κˣ => φ (0, 1)) hh
    have e : f (0, 1) = γ₀ := by simp [f]
    simp only [AddMonoidHom.comp_apply, e] at this
    have e2 : g (0, 1) = Additive.ofMul l := by simp [g]
    rw [e2] at this
    exact congrArg Additive.toMul this

end Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
