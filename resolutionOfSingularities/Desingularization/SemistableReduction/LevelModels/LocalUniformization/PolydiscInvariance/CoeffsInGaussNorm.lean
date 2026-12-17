import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CubeChartGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def CoeffsIn (S : Subalgebra vk.integer K) (P : MvPolynomial ι K) : Prop := ∀ d, P.coeff d ∈ S

theorem exists_coeffsIn_eval₂_eq_of_mem_adjoin (S : Subalgebra vk.integer K) (i : K →ₐ[k] K') (v : ι → K') {x : K'}
    (hx : x ∈ Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, CoeffsIn S P ∧ MvPolynomial.eval₂ (i : K →+* K') v P = x := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C f, fun d => ?_, by simp⟩
      rw [MvPolynomial.coeff_C]; split_ifs
      · exact hf
      · exact S.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by simp⟩
      rw [MvPolynomial.coeff_X']; split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap k K c), fun d => ?_, by simp; exact (IsScalarTower.algebraMap_apply vk.integer k K' c).symm⟩
    rw [MvPolynomial.coeff_C]; split_ifs
    · exact S.algebraMap_mem c
    · exact S.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add_apply]; exact S.add_mem (hP d) (hQ d), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, fun d => by
      rw [MvPolynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _), by simp⟩
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isBoundedOnPolydisc_zero {σ : Type} (w : SeminormPoint vk K) (ρ : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ K) t :=
  ⟨fun d => by rw [map_zero]; exact w.R.zero_mem, fun d => by rw [map_zero, toFun_zero, zero_mul]; exact ht⟩

theorem isBoundedOnPolydisc_one (hWeightedBoundProperties : WeightedBoundProperties vk) {σ : Type} (w : SeminormPoint vk K) {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) :
    IsBoundedOnPolydisc w ρ (1 : MvPowerSeries σ K) 1 := by
  have h := (hWeightedBoundProperties.const hρ).1 1 w.R.one_mem
  rw [map_one, w.one] at h
  exact h

theorem isBoundedOnPolydisc_pow (hWeightedBoundProperties : WeightedBoundProperties vk) {σ : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {F : MvPowerSeries σ K}
    {t : ℝ} (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact isBoundedOnPolydisc_one hWeightedBoundProperties w hρ
  | succ n ih => rw [pow_succ, pow_succ]; exact hWeightedBoundProperties.mul hρ ih hF

theorem isBoundedOnPolydisc_prod (hWeightedBoundProperties : WeightedBoundProperties vk) {σ α : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (s : Finset α) (F : α → MvPowerSeries σ K) (t : α → ℝ) (h : ∀ a ∈ s, IsBoundedOnPolydisc w ρ (F a) (t a)) :
    IsBoundedOnPolydisc w ρ (∏ a ∈ s, F a) (∏ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact isBoundedOnPolydisc_one hWeightedBoundProperties w hρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact hWeightedBoundProperties.mul hρ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isBoundedOnPolydisc_sum (hWeightedBoundProperties : WeightedBoundProperties vk) {σ α : Type} {w : SeminormPoint vk K} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (s : Finset α) (F : α → MvPowerSeries σ K) {t : ℝ} (ht : 0 ≤ t) (h : ∀ a ∈ s, IsBoundedOnPolydisc w ρ (F a) t) :
    IsBoundedOnPolydisc w ρ (∑ a ∈ s, F a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isBoundedOnPolydisc_zero w ρ ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWeightedBoundProperties.add hρ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).1

theorem radiusPow_one {σ : Type} (hWeightedBoundProperties : WeightedBoundProperties vk) (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  rw [hWeightedBoundProperties.rp_const, one_pow]

theorem gaussNorm_eq_of_isBoundedOnPolydisc (hWeightedBoundProperties : WeightedBoundProperties vk) {σ : Type} {w : SeminormPoint vk K} {F : MvPowerSeries σ K} {f : K}
    (hF : IsBoundedOnPolydisc w (fun _ => 1) F (w.v f)) (h0 : constantCoeff F = f) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F = w.v f := by
  have hle : ∀ d, w.v (coeff d F) ≤ w.v f := fun d => by
    have h := hF.2 d
    rwa [radiusPow_one hWeightedBoundProperties, mul_one] at h
  apply le_antisymm
  · exact ciSup_le hle
  · have h : w.v (coeff 0 F) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F := le_ciSup (f := fun d => w.v (coeff d F)) ⟨w.v f, by
      rintro _ ⟨d, rfl⟩; exact hle d⟩ 0
    rwa [coeff_zero_eq_constantCoeff_apply, h0] at h

theorem isBoundedOnPolydisc_of_gaussNorm_eq (hWeightedBoundProperties : WeightedBoundProperties vk) {σ : Type} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hc : w.HasCenter R) {F : MvPowerSeries σ K}
    {f : K} (hF : HasCoeffsIn R F) (hg : w.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F) : IsBoundedOnPolydisc w (fun _ => 1) F (w.v f) := by
  refine ⟨fun d => hc.1 (hF d), fun d => ?_⟩
  rw [radiusPow_one hWeightedBoundProperties, mul_one, hg]
  exact le_ciSup (f := fun d => w.v (coeff d F)) ⟨1, by rintro _ ⟨d, rfl⟩; exact (hc.2 _ (hF d)).1⟩ d
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
