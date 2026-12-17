import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AmbientAlgebraicClosure
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation

section
variable {A : Type u} [CommRing A] (v : Valuation A ℝ≥0)

lemma bound_le : nonZeroDivisors (A ⧸ v.supp) ≤ (v.onQuot (le_refl v.supp)).supp.primeCompl := by
  intro s hs hs'
  have h0 : s ∈ (v.onQuot (le_refl v.supp)).supp := hs'
  rw [Valuation.supp_quot_supp] at h0
  exact nonZeroDivisors.ne_zero hs (by simpa using h0)

noncomputable def fractionValuation : Valuation (FractionRing (A ⧸ v.supp)) ℝ≥0 :=
  (v.onQuot (le_refl v.supp)).extendToLocalization (bound_le v) (FractionRing (A ⧸ v.supp))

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

lemma absoluteValueFractionField_apply (x : FractionRing (A ⧸ v.supp)) : fractionAbsoluteValue v x = (fractionValuation v x : ℝ) := rfl

lemma absoluteValueFractionField_le_max (x y : FractionRing (A ⧸ v.supp)) : fractionAbsoluteValue v (x + y) ≤ max (fractionAbsoluteValue v x) (fractionAbsoluteValue v y) := by
  rw [absoluteValueFractionField_apply, absoluteValueFractionField_apply, absoluteValueFractionField_apply]
  have h0 := (fractionValuation v).map_add x y
  have h1 : ((fractionValuation v (x + y) : ℝ≥0) : ℝ) ≤ ((max (fractionValuation v x) (fractionValuation v y) : ℝ≥0) : ℝ) := by
    exact_mod_cast h0
  rwa [NNReal.coe_max] at h1

lemma valuationFractionField_mk (a : A) :
    fractionValuation v (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp)) (Ideal.Quotient.mk _ a)) = v a := by
  unfold fractionValuation
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

lemma valuationFractionField_mk_eq_div (a : A ⧸ v.supp) (s : nonZeroDivisors (A ⧸ v.supp)) :
    fractionValuation v (IsLocalization.mk' (FractionRing (A ⧸ v.supp)) a s) =
      (v.onQuot (le_refl v.supp)) a * ((v.onQuot (le_refl v.supp)) s)⁻¹ := by
  unfold fractionValuation
  rw [Valuation.extendToLocalization_mk']

abbrev fractionField := WithAbs (fractionAbsoluteValue v)

noncomputable def gaussianFraction : A →+* fractionField v :=
  (WithAbs.equiv (fractionAbsoluteValue v)).symm.toRingHom.comp
    ((algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp))).comp (Ideal.Quotient.mk _))

lemma norm_generator (a : A) : ‖gaussianFraction v a‖ = v a := by
  have e : ‖gaussianFraction v a‖ = fractionAbsoluteValue v (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp))
      (Ideal.Quotient.mk _ a)) := rfl
  rw [e, absoluteValueFractionField_apply, valuationFractionField_mk]

instance instIsUltrametricDistFractionField : IsUltrametricDist (fractionField v) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  exact absoluteValueFractionField_le_max v (WithAbs.ofAbs x) (WithAbs.ofAbs y)

lemma quotientMap_mk (a : A) : v.onQuot (le_refl v.supp) (Ideal.Quotient.mk _ a) = v a := rfl

theorem exists_lift {H : Type u} [NormedField H] (h : A →+* H) (hh : ∀ a, ‖h a‖ = v a) :
    ∃ φ : fractionField v →+* H, iso φ ∧ φ.comp (gaussianFraction v) = h := by
  have hsupp : ∀ a ∈ v.supp, h a = 0 := by
    intro a ha
    rw [Valuation.mem_supp_iff] at ha
    have e : ‖h a‖ = 0 := by rw [hh, ha]; rfl
    exact norm_eq_zero.1 e
  let h₁ : A ⧸ v.supp →+* H := Ideal.Quotient.lift v.supp h hsupp
  have hn1 : ∀ d, ‖h₁ d‖ = v.onQuot (le_refl v.supp) d := by
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk, quotientMap_mk, hh]
  have inj : Function.Injective h₁ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.eq_zero_iff_mem, Valuation.mem_supp_iff]
    have e : ‖h₁ (Ideal.Quotient.mk _ a)‖ = 0 := by rw [hd, norm_zero]
    rw [hn1, quotientMap_mk] at e
    exact_mod_cast e
  let h₂ : FractionRing (A ⧸ v.supp) →+* H := IsFractionRing.lift inj
  refine ⟨h₂.comp (WithAbs.equiv (fractionAbsoluteValue v)).toRingHom, ?_, ?_⟩
  · intro x
    obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (A ⧸ v.supp))
      (WithAbs.ofAbs x)
    have e1 : ‖x‖ = fractionAbsoluteValue v (WithAbs.ofAbs x) := rfl
    have e2 : (h₂.comp (WithAbs.equiv (fractionAbsoluteValue v)).toRingHom) x = h₂ (WithAbs.ofAbs x) := rfl
    rw [e1, e2, ← hy, absoluteValueFractionField_apply, valuationFractionField_mk_eq_div, IsFractionRing.lift_mk', norm_div, hn1, hn1]
    push_cast
    rw [div_eq_mul_inv]
  · ext a
    show h₂ (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp)) (Ideal.Quotient.mk _ a)) = h a
    rw [IsFractionRing.lift_algebraMap]
    rfl

end

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

lemma specialValuation_nonneg {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.specPair C N N') (t : N ⊗[C] N') : 0 ≤ z t := by
  obtain ⟨hm, ha, ht⟩ := hz
  have h1 : z ((-1 : N) ⊗ₜ (1 : N')) = 1 := by rw [ht]; simp
  have hn : -t = ((-1 : N) ⊗ₜ (1 : N')) * t := by
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def, neg_one_mul]
  have h0 : z 0 = 0 := by
    have e := ht 0 0
    rw [TensorProduct.zero_tmul] at e
    rw [e]; simp
  have key := ha t (-t)
  rw [add_neg_cancel, h0, hn, hm, h1, one_mul, max_self] at key
  exact key

noncomputable def specializedValuation {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.specPair C N N') :
    Valuation (N ⊗[C] N') ℝ≥0 where
  toFun t := ⟨z t, specialValuation_nonneg hz t⟩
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

lemma specialValuation_apply {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.specPair C N N') (t : N ⊗[C] N') :
    (specializedValuation hz t : ℝ) = z t := rfl

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation
