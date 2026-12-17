import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricChartAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem logDeriv_algebraMap_mul {L : IntermediateField k Ω} (D : Derivation k L Ω) (c : k) (hc : c ≠ 0) (g : L) (N : Ω)
    (hN : N = algebraMap k Ω c * (g : Ω)) :
    D (algebraMap k L c * g) / N = D g / (g : Ω) := by
  have hc' : algebraMap k Ω c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [← Algebra.smul_def, D.map_smul, hN, Algebra.smul_def, mul_div_mul_left _ _ hc']

theorem exists_equiv_valuation_det_dual_eq_one_of_const_mul {K L : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w L) {a : Ω} (ha : a ≠ 0)
    {κ : Type} [Fintype κ] [DecidableEq κ] (ψ : Option (Fin C.r) ≃ κ)
    (b : Module.Basis κ ℤ (Option (Fin C.r) → ℤ))
    (hmon : ∀ α, laurentMonomial (prependFrame C a) α = laurentMonomial (fun q => laurentMonomial (prependFrame C a) (b q)) (b.repr α))
    (E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex)
    (cc : κ → k) (hcc : ∀ q, cc q ≠ 0)
    (hE1 : ∀ q, C'.coord (E (Sum.inl (ψ.symm q))) = algebraMap k Ω (cc q) * laurentMonomial (prependFrame C a) (b q))
    (hE1' : ∀ q, w (C'.logScale (E (Sum.inl (ψ.symm q))) / (algebraMap k Ω (cc q) * laurentMonomial (prependFrame C a) (b q))) = 1)
    (hE2 : ∀ m, C'.coord (E (Sum.inr m)) = Sum.elim C.y C.W m) (hE2' : ∀ m, C'.logScale (E (Sum.inr m)) = 1) :
    ∃ e : Option C.CoordinateIndex ≃ C'.CoordinateIndex, ∀ d, C'.IsDualDerivationBasis d → ∀ τ : Option C.CoordinateIndex → L,
      (∀ o, (τ o : Ω) = Option.elim o a C.coord) →
      w (Matrix.det (Matrix.of fun i j => d (e j) (τ i) / Option.elim i a C.logScale)) = 1 := by
  classical
  set u := prependFrame C a with hu
  refine ⟨(optionSumEquiv C.r C.c C.s).symm.trans E, fun d hd τ hτ => ?_⟩
  rw [← Matrix.det_submatrix_equiv_self (optionSumEquiv C.r C.c C.s)]
  let σL : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → L := fun l => ⟨C'.coord (E l), C'.mem_field_of_mem_ring (C'.coord_mem _)⟩
  let gL : κ → L := fun q => (algebraMap k L (cc q))⁻¹ * σL (Sum.inl (ψ.symm q))
  let N : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) → Ω :=
    Sum.elim (fun o => algebraMap k Ω (cc (ψ o)) * laurentMonomial u (b (ψ o))) (fun _ => 1)
  let B : Matrix (Option (Fin C.r)) (Option (Fin C.r)) ℤ := Matrix.of fun o o' => b.repr (Pi.single o 1) (ψ o')
  let A : Matrix (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) (Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s)) ℤ :=
    Matrix.fromBlocks B 0 0 1
  have hA : IsUnit A.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact isUnit_det_basis_repr_single b ψ
  have hcL : ∀ q, ((algebraMap k L (cc q) : L) : Ω) = algebraMap k Ω (cc q) := fun q => rfl
  have hgL : ∀ q, (gL q : Ω) = laurentMonomial u (b q) := by
    intro q
    have hc' : algebraMap k Ω (cc q) ≠ 0 := (_root_.map_ne_zero _).2 (hcc q)
    change ((algebraMap k L (cc q))⁻¹ * σL (Sum.inl (ψ.symm q)) : L).val = _
    rw [IntermediateField.coe_mul, IntermediateField.coe_inv, hcL]
    change (algebraMap k Ω (cc q))⁻¹ * C'.coord (E (Sum.inl (ψ.symm q))) = _
    rw [hE1 q, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]
  have hσg : ∀ q, σL (Sum.inl (ψ.symm q)) = algebraMap k L (cc q) * gL q := by
    intro q
    have hc : (algebraMap k L (cc q)) ≠ 0 := (_root_.map_ne_zero _).2 (hcc q)
    simp only [gL, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hgL0 : ∀ q, gL q ≠ 0 := fun q h => by
    have := hgL q
    rw [h] at this
    exact laurentMonomial_ne_zero (prependFrame_ne_zero C ha) (b q) (by simpa using this.symm)
  have hN : ∀ l, w (C'.logScale (E l) / N l) = 1 := by
    rintro (o | m)
    · have := hE1' (ψ o)
      rwa [ψ.symm_apply_apply] at this
    · simp [N, hE2' m]
  have key : ∀ o, τ (optionSumEquiv C.r C.c C.s (Sum.inl o)) = ∏ q, gL q ^ (b.repr (Pi.single o 1) q) := by
    intro o
    apply Subtype.ext
    rw [hτ]
    change _ = L.val _
    rw [map_prod]
    simp only [map_zpow₀]
    change _ = ∏ q, (gL q : Ω) ^ _
    simp only [hgL]
    change _ = laurentMonomial (fun q => laurentMonomial u (b q)) (b.repr (Pi.single o 1))
    rw [← hmon, laurentMonomial_single]
    cases o <;> rfl
  have hratio : ∀ (D : Derivation k L Ω) q, D (σL (Sum.inl (ψ.symm q))) / N (Sum.inl (ψ.symm q)) =
      D (gL q) / (gL q : Ω) := by
    intro D q
    rw [hσg q]
    refine logDeriv_algebraMap_mul D (cc q) (hcc q) (gL q) _ ?_
    simp only [N, Sum.elim_inl, ψ.apply_symm_apply, hgL]
  have hD : ∀ (D : Derivation k L Ω) i, D (τ (optionSumEquiv C.r C.c C.s i)) / Option.elim (optionSumEquiv C.r C.c C.s i) a C.logScale =
      ∑ l, (A i l : Ω) * (D (σL l) / N l) := by
    intro D i
    rw [Fintype.sum_sum_type]
    rcases i with o | m
    · have hν : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inl o)) a C.logScale = ((∏ q, gL q ^ (b.repr (Pi.single o 1) q) : L) : Ω) := by
        rw [← key, hτ]; cases o <;> rfl
      rw [hν, key, logDeriv_prod_zpow D gL hgL0]
      simp only [A, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      refine (Fintype.sum_equiv ψ.symm _ _ fun q => ?_)
      rw [hratio D q]
      simp only [B, Matrix.of_apply, ψ.apply_symm_apply]
    · have hτm : τ (optionSumEquiv C.r C.c C.s (Sum.inr m)) = σL (Sum.inr m) := by
        apply Subtype.ext; rw [hτ]; exact (hE2 m).symm
      have hνm : Option.elim (optionSumEquiv C.r C.c C.s (Sum.inr m)) a C.logScale = 1 := rfl
      rw [hτm, hνm]
      simp only [A, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Int.cast_zero,
        zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply, N, Sum.elim_inr, div_one]
      rw [Finset.sum_eq_single m (fun m' _ h => by simp [Ne.symm h]) (by simp)]
      simp
  have := valuation_det_dual_eq_one_of_isUnit_det C' E A hA N σL (fun l => rfl) hN (fun i => τ (optionSumEquiv C.r C.c C.s i))
    (fun i => Option.elim (optionSumEquiv C.r C.c C.s i) a C.logScale) hD d hd
  convert this using 3
  ext i j
  simp

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts
