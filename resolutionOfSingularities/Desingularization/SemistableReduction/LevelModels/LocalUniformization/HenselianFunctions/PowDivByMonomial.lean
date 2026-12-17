import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianLetterExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsPowDivByMonomial : Prop := ∀ (L : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) L) (z μ : Ω), z ∈ C.R → C.IsGroundMaximalIdealMultiple z → C.IsMonomial μ →
  ∃ E : ℕ, 0 < E ∧ z ^ E / μ ∈ C.R

def MemChartRingOfMemHenselization : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (f : Ω), f ∈ K → f ∈ localHenselization (normValuation Ω) C.R → f ∈ C.R

def GaussNormDividesCoeffs : Prop := ∀ (L : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) L) (N : ℕ) (a : Fin N → Ω) (j : Fin N),
  IsGaussTuple (normValuation Ω) L.val a 1 → ∀ (p : ℕ → Ω) (μ : Ω) (E : ℕ), (∀ e, p e ∈ C.R) → μ ∈ C.R → μ ≠ 0 →
  (∑ e ∈ Finset.range E, p e * a j ^ e) / μ ∈ productChartRing C a → ∀ e < E, p e / μ ∈ C.R
end

def McCoyTheoremUnitCoeff : Prop := ∀ (A : Type u) [CommRing A] (N : ℕ) (j : Fin N) (P : Polynomial A) (h : MvPolynomial (Fin N) A)
  (m : Fin N →₀ ℕ), IsUnit (h.coeff m) → Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin N) A) P * h = 0 → P = 0

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sub_sum_range_eq_pow_mul_div {z aj s : Ω} {d : ℕ → Ω} (hsum : HasSum (fun e => d e * (z * aj) ^ e) s) {E : ℕ} (hE : 0 < E) :
    s - ∑ e ∈ Finset.range E, d e * (z * aj) ^ e =
      z ^ E * ((s - ∑ e ∈ Finset.range E, d e * (z * aj) ^ e) / z ^ E) := by
  by_cases hz : z = 0
  · subst hz
    have h2 : HasSum (fun e => d e * ((0 : Ω) * aj) ^ e) (∑ e ∈ Finset.range E, d e * ((0 : Ω) * aj) ^ e) :=
      hasSum_sum_of_ne_finset_zero (fun e he => by
        have h0 : e ≠ 0 := by
          rintro rfl
          exact he (Finset.mem_range.2 hE)
        simp [h0])
    rw [hsum.unique h2]
    simp [hE.ne']
  · have h0 := pow_ne_zero E hz
    field_simp

theorem pow_mul_coeff_div_mem_ring_of_mem_localHenselization (hP1 : ExistsProductChart k Ω) (hLH : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω))
    (h1 : ExistsPowDivByMonomial k Ω) (h2 : MemChartRingOfMemHenselization k Ω) (h3 : GaussNormDividesCoeffs k Ω)
    (L : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) L) (N : ℕ) (a : Fin N → Ω) (j : Fin N) (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    (z : Ω) (hz : z ∈ C.R) (hzF : C.IsGroundMaximalIdealMultiple z) (d : ℕ → Ω) (s μ : Ω) (hd : ∀ e, d e ∈ C.R) (hμ : C.IsMonomial μ) (hμR : μ ∈ C.R)
    (hsum : HasSum (fun e => d e * (z * a j) ^ e) s)
    (hT : ∀ E, (s - ∑ e ∈ Finset.range E, d e * (z * a j) ^ e) / z ^ E ∈
      localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
    (hs : s / μ ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) (e : ℕ) :
    z ^ e * d e / μ ∈ C.R := by
  obtain ⟨C', hC', -⟩ := hP1 L C N a hGa
  obtain ⟨⟨S, hS', hCS, -, -⟩, -⟩ := hLH (adjoinParams L a) C'
  have hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := by
    rw [hS', hC']
    exact BallNormStability.localHenselization_centerSubalgebra _ _
  have hRC : ∀ x ∈ C.R, x ∈ C'.R := fun x hx => by
    rw [hC']
    exact BallNormStability.le_centerSubalgebra _ _ (Algebra.mem_sup_left hx)
  have haj : a j ∈ C'.R := by
    rw [hC']
    exact BallNormStability.le_centerSubalgebra _ _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨j, rfl⟩))
  obtain ⟨E, hE0, hE⟩ := h1 L C z μ hz hzF hμ
  have hμ0 : μ ≠ 0 := hμ.ne_zero
  have hsp := sub_sum_range_eq_pow_mul_div hsum hE0
  have hTEMem : _ ∈ (S : Set Ω) := hSe ▸ hT E
  have hsS : s / μ ∈ (S : Set Ω) := hSe ▸ hs
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ e ∈ Finset.range E, d e * (z * a j) ^ e := ⟨_, rfl⟩
  rw [← hP] at hsp hTEMem
  obtain ⟨T, hTd⟩ : ∃ T, T = (s - P) / z ^ E := ⟨_, rfl⟩
  rw [← hTd] at hsp hTEMem
  have hPS : P / μ ∈ S := by
    have e0 : P = s - z ^ E * T := by
      rw [← hsp]
      ring
    have e1 : P / μ = s / μ - z ^ E / μ * T := by
      rw [e0]
      ring
    rw [e1]
    exact S.sub_mem hsS (S.mul_mem (hCS (hRC _ hE)) hTEMem)
  have hPC : P ∈ C'.R := by
    rw [hP]
    exact sum_mem fun e _ => mul_mem (hRC _ (hd e)) (pow_mem (mul_mem (hRC _ hz) haj) e)
  have hPR : P / μ ∈ C'.R :=
    h2 (adjoinParams L a) C' _ (div_mem (C'.mem_field_of_mem_ring hPC) (C'.mem_field_of_mem_ring (hRC _ hμR))) (by rw [← hS']; exact hPS)
  have hP2 : P = ∑ e ∈ Finset.range E, (z ^ e * d e) * a j ^ e := by
    rw [hP]
    exact Finset.sum_congr rfl fun e _ => by rw [mul_pow]; ring
  rw [hC', hP2] at hPR
  rcases lt_or_ge e E with he | he
  · exact h3 L C N a j hGa (fun e => z ^ e * d e) μ E (fun e => mul_mem (pow_mem hz e) (hd e)) hμR hμ0 hPR e he
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
    have e2 : z ^ (E + t) * d (E + t) / μ = z ^ t * d (E + t) * (z ^ E / μ) := by
      rw [pow_add]
      ring
    rw [e2]
    exact mul_mem (mul_mem (pow_mem hz t) (hd _)) hE

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
