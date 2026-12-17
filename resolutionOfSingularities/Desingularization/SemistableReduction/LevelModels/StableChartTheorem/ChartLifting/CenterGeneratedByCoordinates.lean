import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.CombinationOfCenterGenerators
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.PositiveCharUniformization Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter

variable {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}

theorem valuation_coeff_lt_one_of_isResidueAlgIndependent {s : ℕ} {W : Fin s → L} (hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC v W) (Q : MvPolynomial (Fin s) vC.integer)
    (h : v (MvPolynomial.aeval W Q) < 1) : ∀ d, vC ((Q.coeff d : vC.integer) : C) < 1 := by
  intro d
  by_contra hd
  have h1 : vC ((Q.coeff d : vC.integer) : C) = 1 := le_antisymm (Q.coeff d).2 (not_lt.1 hd)
  have key := hres (MvPolynomial.map (algebraMap vC.integer C) Q)
    (fun d' => by rw [MvPolynomial.coeff_map]; exact (Q.coeff d').2)
    ⟨d, by rw [MvPolynomial.coeff_map]; exact h1⟩
  rw [MvPolynomial.aeval_map_algebraMap] at key
  rw [key] at h
  exact lt_irrefl _ h

theorem exists_aeval_eq_algebraMap_mul_of_coeff_lt_one {s : ℕ} {W : Fin s → L} (E : Subalgebra vC.integer L) (hW : ∀ l, W l ∈ E) (Q : MvPolynomial (Fin s) vC.integer)
    (hQ : ∀ d, vC ((Q.coeff d : vC.integer) : C) < 1) :
    ∃ ϖ : C, vC ϖ < 1 ∧ ∃ a ∈ E, MvPolynomial.aeval W Q = algebraMap C L ϖ * a := by
  by_cases hne : Q.support.Nonempty
  · obtain ⟨d₀, hd₀, hmax⟩ :=
      Finset.exists_max_image Q.support (fun d => vC ((Q.coeff d : vC.integer) : C)) hne
    have h0 : ((Q.coeff d₀ : vC.integer) : C) ≠ 0 := fun h =>
      (MvPolynomial.mem_support_iff.1 hd₀) (Subtype.ext h)
    refine ⟨((Q.coeff d₀ : vC.integer) : C), hQ d₀,
      ∑ d ∈ Q.support, algebraMap C L (((Q.coeff d : vC.integer) : C) / ((Q.coeff d₀ : vC.integer) : C)) *
        ∏ i, W i ^ d i, ?_, ?_⟩
    · refine E.sum_mem fun d hd => E.mul_mem (algebraMap_mem_of_le_one E ?_) (E.prod_mem fun i _ => E.pow_mem (hW i) _)
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax d hd) zero_le'
    · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ h0]
      rfl
  · have hQ0 : Q = 0 := by
      rw [← MvPolynomial.support_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.1 hne
    exact ⟨0, by simp, 0, E.zero_mem, by simp [hQ0]⟩

theorem valuation_lt_one_of_isCombinationOfCenterGenerators (hv : ∀ a, v (algebraMap C L a) = vC a) {Rc : Subalgebra vC.integer L} (hRc : ∀ a ∈ Rc, v a ≤ 1) {r c : ℕ}
    {x : Fin (r + 1) → L} {y : Fin c → L} (hx : ∀ i, v (x i) < 1) (hy : ∀ j, v (y j) < 1) {g : L} (h : IsCombinationOfCenterGenerators Rc x y g) :
    v g < 1 := by
  obtain ⟨ϖ, a₀, a, b, h1, h2, h3, h4, rfl⟩ := h
  have m : ∀ {p q : L}, v p ≤ 1 → v q < 1 → v (p * q) < 1 := fun {p q} hp hq => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hp zero_le' hq
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · rw [mul_comm]; exact m (hRc _ h2) (by rw [hv]; exact h1)
  · exact Valuation.map_sum_lt _ one_ne_zero fun i _ => m (hRc _ (h3 i)) (hx i)
  · exact Valuation.map_sum_lt _ one_ne_zero fun j _ => m (hRc _ (h4 j)) (hy j)

set_option maxHeartbeats 1600000 in
theorem isCombinationOfCenterGenerators_of_isEtaleSemistableChart (hv : ∀ a, v (algebraMap C L a) = vC a) {r c s : ℕ} {π : vC.integer} {R : Subalgebra vC.integer L}
    {x : Fin (r + 1) → L} {y : Fin c → L} {W : Fin s → L} (h : IsEtaleSemistableChart vC v π R x y W) :
    ∀ g ∈ R, v g < 1 → IsCombinationOfCenterGenerators R x y g := by
  obtain ⟨-, -, ⟨E, f, hf, fx, fy, fW, hle, hR⟩, -, hx1, hy1, hres, -⟩ := h
  have hRc : R = localizationAtCenter v E := SetLike.ext fun g => hR g
  subst hRc
  let _ : Algebra (SemistablePolynomialRing vC.integer r c s π) E := f.toRingHom.toAlgebra
  have hE : Algebra.Etale (SemistablePolynomialRing vC.integer r c s π) E := hf
  have hU : Algebra.IsUnramifiedAt (SemistablePolynomialRing vC.integer r c s π) (centerIdeal E hle) := inferInstance
  let φ' : SemistablePolynomialRing vC.integer r c s π →ₐ[vC.integer] L := E.val.comp f
  have hE' : ∀ t, φ' t ∈ localizationAtCenter v E := fun t => le_localizationAtCenter E (f t).2
  refine maximalIdeal_induction_of_isUnramifiedAt E hle φ'.toRingHom (fun _ => rfl) hU (IsCombinationOfCenterGenerators (localizationAtCenter v E) x y) isCombinationOfCenterGenerators_zero (fun _ _ => isCombinationOfCenterGenerators_add)
    (fun e he _ => isCombinationOfCenterGenerators_mul he) ?_
  intro z hz
  obtain ⟨Q, hQ⟩ := exists_sub_aeval_residueVar_mem_span vC.integer r c s π z
  have hJ : IsCombinationOfCenterGenerators (localizationAtCenter v E) x y (φ' (z - MvPolynomial.aeval (SemistablePolynomialRing.residueVar vC.integer r c s π) Q)) := by
    refine Submodule.span_induction (p := fun j _ => IsCombinationOfCenterGenerators (localizationAtCenter v E) x y (φ' j)) ?_ ?_ ?_ ?_ hQ
    · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · have hxi : φ' (SemistablePolynomialRing.semistableVar vC.integer r c s π i) = x i := fx i
        rw [hxi]; exact isCombinationOfCenterGenerators_semistableVar i
      · have hyj : φ' (SemistablePolynomialRing.smallVar vC.integer r c s π j) = y j := fy j
        rw [hyj]; exact isCombinationOfCenterGenerators_smallVar j
    · rw [map_zero]; exact isCombinationOfCenterGenerators_zero
    · intro a b _ _ ha hb; rw [map_add]; exact isCombinationOfCenterGenerators_add ha hb
    · intro t a _ ha; rw [smul_eq_mul, map_mul]; exact isCombinationOfCenterGenerators_mul (hE' t) ha
  have hσ : φ' (MvPolynomial.aeval (SemistablePolynomialRing.residueVar vC.integer r c s π) Q) = MvPolynomial.aeval W Q := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext l; exact fW l
  have hsplit : φ' z = MvPolynomial.aeval W Q + φ' (z - MvPolynomial.aeval (SemistablePolynomialRing.residueVar vC.integer r c s π) Q) := by
    rw [map_sub, hσ]; ring
  have hlt := valuation_lt_one_of_isCombinationOfCenterGenerators hv (valuation_le_one_of_mem_localizationAtCenter hle) hx1 hy1 hJ
  have hQlt : v (MvPolynomial.aeval W Q) < 1 := by
    have heq : MvPolynomial.aeval W Q = φ' z - φ' (z - MvPolynomial.aeval (SemistablePolynomialRing.residueVar vC.integer r c s π) Q) := by
      rw [hsplit]; ring
    rw [heq]; exact Valuation.map_sub_lt _ hz hlt
  have hWE : ∀ l, W l ∈ E := fun l => by rw [← fW l]; exact (f _).2
  obtain ⟨ϖ, hϖ, a, ha, e⟩ := exists_aeval_eq_algebraMap_mul_of_coeff_lt_one (W := W) E hWE Q (valuation_coeff_lt_one_of_isResidueAlgIndependent hres Q hQlt)
  show IsCombinationOfCenterGenerators (localizationAtCenter v E) x y (φ' z)
  rw [hsplit, e]
  exact isCombinationOfCenterGenerators_add (isCombinationOfCenterGenerators_algebraMap_mul hϖ (le_localizationAtCenter E ha)) hJ

theorem chartCenterGeneratedByCoordinates (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : ChartCenterGeneratedByCoordinates k Ω w := by
  intro K r c s π R x y W h g hg hg1
  obtain ⟨ϖ, a₀, a, b, h1, h2, h3, h4, e⟩ := isCombinationOfCenterGenerators_of_isEtaleSemistableChart (fun _ => rfl) h g hg hg1
  refine ⟨ϖ, a₀, a 0, fun i => a i.succ, b, h1, h2, h3 0, fun i => h3 _, h4, ?_⟩
  rw [e, Fin.sum_univ_succ]
  ring

end Desingularization.SemistableReduction.LevelSubrings
