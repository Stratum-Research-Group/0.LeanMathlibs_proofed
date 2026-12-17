import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.GoodReduction.GoodReduction
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def lift {K : IntermediateField k Ω} (f : K[X]) (hf : HasIntegralCoeffs w f) : (IsAdmissibleExtension w K)[X] :=
  f.toSubring (IsAdmissibleExtension w K) (fun c hc => by
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact hf i)

theorem map_lift {K : IntermediateField k Ω} (f : K[X]) (hf : HasIntegralCoeffs w f) :
    (lift f hf).map (IsAdmissibleExtension w K).subtype = f := Polynomial.map_toSubring _ _ _

theorem coe_aeval {K K' : IntermediateField k Ω} (h : K ≤ K') (z : IsAdmissibleExtension w K') (f : (IsAdmissibleExtension w K)[X]) :
    letI := valuationRingAlgebra w h
    (((aeval z f : IsAdmissibleExtension w K') : K') : Ω) = aeval ((z : K') : Ω) (f.map (IsAdmissibleExtension w K).subtype) := by
  letI := valuationRingAlgebra w h
  let φ : IsAdmissibleExtension w K' →+* Ω := (algebraMap K' Ω).comp (IsAdmissibleExtension w K').subtype
  change φ (aeval z f) = _
  rw [aeval_def, hom_eval₂, aeval_def, eval₂_map]
  rfl

theorem coe_inj {K : IntermediateField k Ω} {x y : IsAdmissibleExtension w K} (h : ((x : K) : Ω) = ((y : K) : Ω)) : x = y :=
  Subtype.ext (Subtype.ext h)

theorem le_one_of_isRoot {K : IntermediateField k Ω} {z : Ω} {g : K[X]} (hm : g.Monic) (hg : HasIntegralCoeffs w g) (h0 : aeval z g = 0) :
    w z ≤ 1 := by
  have hc : (↑(g.map (algebraMap K Ω)).coeffs : Set Ω) ⊆ w.integer := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    rw [coeff_map]; exact hg i
  have hi : IsIntegral w.integer z := by
    refine ⟨(g.map (algebraMap K Ω)).toSubring w.integer hc, (monic_toSubring _ _ _).2 (hm.map _), ?_⟩
    have : eval₂ (algebraMap w.integer Ω) z ((g.map (algebraMap K Ω)).toSubring w.integer hc)
        = eval z (((g.map (algebraMap K Ω)).toSubring w.integer hc).map w.integer.subtype) := by
      rw [eval_map]; rfl
    rw [this, map_toSubring, eval_map, ← aeval_def, h0]
  exact (Valuation.integer.integers w).mem_of_integral hi

theorem of_simpleExtension [CharZero k] : SimpleReductionComparison (k := k) w := by
  intro K K' hS
  obtain ⟨hle, H⟩ := hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI := valuationRingAlgebra w hle
  intro s
  classical
  obtain ⟨z, hzK, hzi, hzc, hs⟩ := H (s.image fun x : IsAdmissibleExtension w K' => ((x : K') : Ω)) (fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨(y : K').2, y.2⟩)
  have hz1 : w z ≤ 1 := le_one_of_isRoot (minpoly.monic hzi) hzc (minpoly.aeval K z)
  let z' : IsAdmissibleExtension w K' := ⟨⟨z, hzK⟩, hz1⟩
  have hinj : Function.Injective (IsAdmissibleExtension w K).subtype := Subtype.val_injective
  have hmon : (lift (minpoly K z) hzc).Monic := (monic_toSubring _ _ _).2 (minpoly.monic hzi)
  refine ⟨z', lift (minpoly K z) hzc, hmon, ?_, ?_, ?_, ?_⟩
  · apply coe_inj
    rw [coe_aeval hle, map_lift]
    exact minpoly.aeval K z
  · intro f hf
    rw [← Polynomial.map_dvd_map _ hinj hmon, map_lift]
    apply minpoly.dvd
    have := coe_aeval hle z' f
    rw [hf] at this
    exact this.symm
  · intro h0
    have h1 := coe_aeval hle z' (derivative (lift (minpoly K z) hzc))
    rw [h0, ← derivative_map, map_lift] at h1
    exact (minpoly.irreducible hzi).separable.aeval_derivative_ne_zero (minpoly.aeval K z) h1.symm
  · intro x hx
    obtain ⟨a, b, ha, hb, hb1, hab⟩ := hs _ (Finset.mem_image_of_mem _ hx)
    refine ⟨lift a ha, lift b hb, ?_, ?_⟩
    · rw [(Valuation.integer.integers (restrict w K')).isUnit_iff_valuation_eq_one]
      change w (((aeval z' (lift b hb) : IsAdmissibleExtension w K') : K') : Ω) = 1
      rw [coe_aeval hle, map_lift]; exact hb1
    · apply coe_inj
      change ((x : K') : Ω) * (((aeval z' (lift b hb) : IsAdmissibleExtension w K') : K') : Ω) = _
      rw [coe_aeval hle, coe_aeval hle, map_lift, map_lift]; exact hab

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
