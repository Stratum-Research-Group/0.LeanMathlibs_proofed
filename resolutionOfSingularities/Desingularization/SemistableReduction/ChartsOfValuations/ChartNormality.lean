import Desingularization.SemistableReduction.ChartsOfValuations.StandardPresentationDenominators
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.StandardCoordinates

theorem chartsIntegrallyClosed_of_monicStandardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [PerfectField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hS : ChartHasMonicStandardPresentation k Ω w) : ChartsIntegrallyClosed k Ω w := by
  intro K C f hfK hint
  obtain ⟨hind, θ, G, hGm, hGirr, hG0, hG1, hR⟩ := hS K C
  set B := Algebra.adjoin k (insert θ (Set.range C.coordinates)) with hBdef
  set P := Algebra.adjoin k (Set.range C.coordinates)
  rw [hR] at hint ⊢
  obtain ⟨s, hs, hs1, q, hqm, hqc, hq0⟩ := exists_clear_denominators_of_isIntegral hint
  have hBP : ∀ a, a ∈ B ↔ a ∈ Algebra.adjoin P {θ} := fun a => by
    have e : insert θ (Set.range C.coordinates) = Set.range C.coordinates ∪ {θ} := by
      rw [Set.insert_eq, Set.union_comm]
    rw [hBdef, e, Algebra.adjoin_union_eq_adjoin_adjoin]; rfl
  set ψ : MvPolynomial C.CoordinateIndex k →+* Ω := (MvPolynomial.aeval C.coordinates).toRingHom
  let τ : C.CoordinateIndex → P := fun i => ⟨C.coordinates i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hθint : IsIntegral P θ := by
    refine ⟨G.map (MvPolynomial.aeval (R := k) τ).toRingHom, hGm.map _, ?_⟩
    have hc : (algebraMap P Ω).comp (MvPolynomial.aeval (R := k) τ).toRingHom = ψ := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [ψ]
      · intro i; simp [ψ, τ]
    rw [eval₂_map, hc, ← eval_map]; exact hG0
  have : Algebra.IsIntegral P (Algebra.adjoin P {θ}) :=
    Algebra.IsIntegral.adjoin (by rintro x rfl; exact hθint)
  have hsfB : IsIntegral (Algebra.adjoin P {θ}) (s * f) := by
    have hl : q ∈ Polynomial.lifts (algebraMap (Algebra.adjoin P {θ}) Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, (hBP _).mp (hqc n)⟩, rfl⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hqm
    exact ⟨Q, hQm, by rw [← eval_map, hQ]; exact hq0⟩
  let Aθ := Algebra.adjoin P {θ}
  letI : Algebra Aθ Ω := Aθ.toAlgebra
  letI : Algebra P Ω := P.toAlgebra
  letI : Algebra P Aθ := Aθ.algebra
  letI : IsScalarTower P Aθ Ω :=
    IsScalarTower.of_algebraMap_eq (R := P) (S := Aθ) (A := Ω) fun _ => rfl
  have hsfP : IsIntegral P (s * f) := isIntegral_trans (R := P) (A := Aθ) (s * f) hsfB
  have hBK : B ≤ (IntermediateField.adjoin k (insert θ (Set.range C.coordinates))).toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin k _
  have hfK' : f ∈ IntermediateField.adjoin k (insert θ (Set.range C.coordinates)) := by
    obtain ⟨g, hg, h, hh, -, rfl⟩ := C.exists_eq_div hfK
    rw [hR] at hg hh
    exact div_mem (localizationAtCenterSubalgebra_le_intermediateField hBK hg) (localizationAtCenterSubalgebra_le_intermediateField hBK hh)
  have hsf : s * f ∈ IntermediateField.adjoin k (insert θ (Set.range C.coordinates)) :=
    mul_mem (hBK hs) hfK'
  set d := (derivative (G.map ψ)).eval θ
  have hd0 : d ≠ 0 := fun h0 => by
    have e := hG1; rw [h0, map_zero] at e; exact zero_ne_one e
  have hdsf := eval_derivative_mul_mem_adjoin_of_isIntegral hind hGm hGirr hG0 hd0 hsf hsfP
  have hθB : θ ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hdB : d ∈ B := Desingularization.SemistableReduction.LocalMonomialization.eval_mem (fun i => by
    rw [coeff_derivative, coeff_map]
    exact mul_mem (aeval_mem_of_forall_mem (R := B)
      (fun j => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)) _)
      (add_mem (B.natCast_mem _) (one_mem _))) hθB
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  refine ⟨d * (s * f), hdsf, d * s, mul_mem hdB hs, by rw [map_mul, hG1, hs1, one_mul], ?_⟩
  field_simp

end Desingularization.SemistableReduction.Charts
