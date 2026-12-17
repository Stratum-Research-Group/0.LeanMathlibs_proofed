import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
import Desingularization.CompleteValuedFields.AmalgamationDefs
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.FiberSystems.GaussNorm

section
variable {A : Type u} [CommRing A] (v : Valuation A ℝ≥0)

lemma nonZeroDivisors_le_primeCompl_supp_onQuot : nonZeroDivisors (A ⧸ v.supp) ≤ (v.onQuot (le_refl v.supp)).supp.primeCompl := by
  intro s hs hs'
  have h0 : s ∈ (v.onQuot (le_refl v.supp)).supp := hs'
  rw [Valuation.supp_quot_supp] at h0
  exact nonZeroDivisors.ne_zero hs (by simpa using h0)

noncomputable def fractionValuation : Valuation (FractionRing (A ⧸ v.supp)) ℝ≥0 :=
  (v.onQuot (le_refl v.supp)).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_onQuot v) (FractionRing (A ⧸ v.supp))

noncomputable def fractionAbsoluteValue : AbsoluteValue (FractionRing (A ⧸ v.supp)) ℝ :=
  { toFun := fun x => (fractionValuation v x : ℝ)
    map_mul' := fun x y => by simp
    nonneg' := fun x => (fractionValuation v x).2
    eq_zero' := fun x => by
      rw [NNReal.coe_eq_zero]
      exact Valuation.zero_iff (fractionValuation v)
    add_le' := fun x y => by
      have := (fractionValuation v).map_add x y
      have h1 : ((fractionValuation v (x + y) : ℝ≥0) : ℝ) ≤ ((max (fractionValuation v x) (fractionValuation v y) : ℝ≥0) : ℝ) := by
        exact_mod_cast this
      rw [NNReal.coe_max] at h1
      exact h1.trans (max_le_add_of_nonneg (fractionValuation v x).2 (fractionValuation v y).2) }

lemma fractionAbsoluteValue_apply (x : FractionRing (A ⧸ v.supp)) : fractionAbsoluteValue v x = (fractionValuation v x : ℝ) := rfl

lemma fractionAbsoluteValue_add_le_max (x y : FractionRing (A ⧸ v.supp)) : fractionAbsoluteValue v (x + y) ≤ max (fractionAbsoluteValue v x) (fractionAbsoluteValue v y) := by
  rw [fractionAbsoluteValue_apply, fractionAbsoluteValue_apply, fractionAbsoluteValue_apply]
  have := (fractionValuation v).map_add x y
  have h1 : ((fractionValuation v (x + y) : ℝ≥0) : ℝ) ≤ ((max (fractionValuation v x) (fractionValuation v y) : ℝ≥0) : ℝ) := by
    exact_mod_cast this
  rwa [NNReal.coe_max] at h1

lemma fractionValuation_algebraMap_mk (a : A) :
    fractionValuation v (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp)) (Ideal.Quotient.mk _ a)) = v a := by
  unfold fractionValuation
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

lemma fractionValuation_fraction_eq_mul_inv (a : A ⧸ v.supp) (s : nonZeroDivisors (A ⧸ v.supp)) :
    fractionValuation v (IsLocalization.mk' (FractionRing (A ⧸ v.supp)) a s) =
      (v.onQuot (le_refl v.supp)) a * ((v.onQuot (le_refl v.supp)) s)⁻¹ := by
  unfold fractionValuation
  rw [Valuation.extendToLocalization_mk']

abbrev normedFractionField := WithAbs (fractionAbsoluteValue v)

noncomputable def toNormedFractionField : A →+* normedFractionField v :=
  (WithAbs.equiv (fractionAbsoluteValue v)).symm.toRingHom.comp
    ((algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp))).comp (Ideal.Quotient.mk _))

lemma norm_toNormedFractionField (a : A) : ‖toNormedFractionField v a‖ = v a := by
  have : ‖toNormedFractionField v a‖ = fractionAbsoluteValue v (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp))
      (Ideal.Quotient.mk _ a)) := rfl
  rw [this, fractionAbsoluteValue_apply, fractionValuation_algebraMap_mk]

instance instIsUltrametricDistNormedFractionField : IsUltrametricDist (normedFractionField v) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  exact fractionAbsoluteValue_add_le_max v (WithAbs.ofAbs x) (WithAbs.ofAbs y)

lemma onQuot_mk (a : A) : v.onQuot (le_refl v.supp) (Ideal.Quotient.mk _ a) = v a := rfl

theorem exists_isIsometric_lift {H : Type u} [NormedField H] (h : A →+* H) (hh : ∀ a, ‖h a‖ = v a) :
    ∃ φ : normedFractionField v →+* H, IsIsometric φ ∧ φ.comp (toNormedFractionField v) = h := by
  have hsupp : ∀ a ∈ v.supp, h a = 0 := by
    intro a ha
    rw [Valuation.mem_supp_iff] at ha
    have : ‖h a‖ = 0 := by rw [hh, ha]; rfl
    exact norm_eq_zero.1 this
  let h₁ : A ⧸ v.supp →+* H := Ideal.Quotient.lift v.supp h hsupp
  have hn1 : ∀ d, ‖h₁ d‖ = v.onQuot (le_refl v.supp) d := by
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk, onQuot_mk, hh]
  have inj : Function.Injective h₁ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.eq_zero_iff_mem, Valuation.mem_supp_iff]
    have : ‖h₁ (Ideal.Quotient.mk _ a)‖ = 0 := by rw [hd, norm_zero]
    rw [hn1, onQuot_mk] at this
    exact_mod_cast this
  let h₂ : FractionRing (A ⧸ v.supp) →+* H := IsFractionRing.lift inj
  refine ⟨h₂.comp (WithAbs.equiv (fractionAbsoluteValue v)).toRingHom, ?_, ?_⟩
  · intro x
    obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (A ⧸ v.supp))
      (WithAbs.ofAbs x)
    have e1 : ‖x‖ = fractionAbsoluteValue v (WithAbs.ofAbs x) := rfl
    have e2 : (h₂.comp (WithAbs.equiv (fractionAbsoluteValue v)).toRingHom) x = h₂ (WithAbs.ofAbs x) := rfl
    rw [e1, e2, ← hy, fractionAbsoluteValue_apply, fractionValuation_fraction_eq_mul_inv, IsFractionRing.lift_mk', norm_div, hn1, hn1]
    push_cast
    rw [div_eq_mul_inv]
  · ext a
    show h₂ (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp)) (Ideal.Quotient.mk _ a)) = h a
    rw [IsFractionRing.lift_algebraMap]
    rfl

end

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

lemma nonneg_of_mem_tensorSpectrum {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum C N N') (t : N ⊗[C] N') : 0 ≤ z t := by
  obtain ⟨hm, ha, ht⟩ := hz
  have h1 : z ((-1 : N) ⊗ₜ (1 : N')) = 1 := by rw [ht]; simp
  have hn : -t = ((-1 : N) ⊗ₜ (1 : N')) * t := by
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def, neg_one_mul]
  have h0 : z 0 = 0 := by
    have := ht 0 0
    rw [TensorProduct.zero_tmul] at this
    rw [this]; simp
  have := ha t (-t)
  rw [add_neg_cancel, h0, hn, hm, h1, one_mul, max_self] at this
  exact this

noncomputable def tensorSpectrumValuation {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum C N N') :
    Valuation (N ⊗[C] N') ℝ≥0 where
  toFun t := ⟨z t, nonneg_of_mem_tensorSpectrum hz t⟩
  map_zero' := NNReal.eq (by
    show z 0 = 0
    have := hz.2.2 0 0
    rw [TensorProduct.zero_tmul] at this
    simp [this])
  map_one' := NNReal.eq (by
    show z 1 = 1
    have := hz.2.2 1 1
    rw [← Algebra.TensorProduct.one_def] at this
    simp [this])
  map_mul' a b := NNReal.eq (by show z (a * b) = z a * z b; exact hz.1 a b)
  map_add_le_max' a b := by
    rcases le_total (z a) (z b) with h | h
    · exact le_max_of_le_right (NNReal.coe_le_coe.1
        (show z (a + b) ≤ z b from (hz.2.1 a b).trans (max_le h le_rfl)))
    · exact le_max_of_le_left (NNReal.coe_le_coe.1
        (show z (a + b) ≤ z a from (hz.2.1 a b).trans (max_le le_rfl h)))

lemma tensorSpectrumValuation_apply {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum C N N') (t : N ⊗[C] N') :
    (tensorSpectrumValuation hz t : ℝ) = z t := rfl

end
end Desingularization.LogResolution.FiberSystems.GaussNorm
