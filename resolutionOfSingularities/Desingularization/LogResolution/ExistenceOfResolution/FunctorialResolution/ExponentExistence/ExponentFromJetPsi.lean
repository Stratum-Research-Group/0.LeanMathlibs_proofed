import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.UniformIndexOnCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.ExponentFromJetPsi
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.lt_of_log_div_lt {t ψ : NNReal} (ht0 : 0 < t) (ht1 : t < 1) {M : ℕ}
    (h : Real.log ((max ψ (t ^ M) : NNReal) : ℝ) / Real.log (t : ℝ) < M) : t ^ M < ψ := by
  have hlt : Real.log (t : ℝ) < 0 := Real.log_neg (by exact_mod_cast ht0) (by exact_mod_cast ht1)
  rw [div_lt_iff_of_neg hlt] at h
  have htM : (0 : ℝ) < ((t ^ M : NNReal) : ℝ) := by positivity
  have h2 : Real.log ((t ^ M : NNReal) : ℝ) < Real.log ((max ψ (t ^ M) : NNReal) : ℝ) := by
    rw [NNReal.coe_pow, Real.log_pow]; linarith
  have h3 := (Real.log_lt_log_iff htM
    (lt_of_lt_of_le htM (by exact_mod_cast le_max_right ψ (t ^ M)))).1 h2
  have h4 : t ^ M < max ψ (t ^ M) := by exact_mod_cast h3
  rcases le_total ψ (t ^ M) with hle | hle
  · rw [max_eq_right hle] at h4; exact absurd h4 (lt_irrefl _)
  · rw [max_eq_left hle] at h4; exact h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.log_div_lt_of_lt {t ψ : NNReal} (ht0 : 0 < t) (ht1 : t < 1) {M : ℕ}
    (h : t ^ M < ψ) : Real.log ((max ψ (t ^ M) : NNReal) : ℝ) / Real.log (t : ℝ) < M := by
  have hlt : Real.log (t : ℝ) < 0 := Real.log_neg (by exact_mod_cast ht0) (by exact_mod_cast ht1)
  rw [div_lt_iff_of_neg hlt, max_eq_left h.le]
  have htM : (0 : ℝ) < ((t ^ M : NNReal) : ℝ) := by positivity
  have h2 : Real.log ((t ^ M : NNReal) : ℝ) < Real.log (ψ : ℝ) :=
    Real.log_lt_log htM (by exact_mod_cast h)
  rw [NNReal.coe_pow, Real.log_pow] at h2
  linarith

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_exponent_of_jetPsi_pos {p : ℕ} [Fact p.Prime] (hpos : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LinearJetMinorNormPosOnStrictCharts.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LogRatioExtendsToCompactSpace.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsJetExponent.{u} p := by
  intro Tr hTr E n hn hr
  obtain ⟨L, _, _, ev, hsurj, hcont⟩ := hL Tr hTr E n hn hr
  choose Λ hΛc hΛ using hcont
  let U : ℕ → Set L := fun M => ⋃ hM : 1 ≤ M, Λ M hM ⁻¹' Set.Iio (M : ℝ)
  have hU : ∀ M, IsOpen (U M) := fun M =>
    isOpen_iUnion fun hM => (hΛc M hM).isOpen_preimage _ isOpen_Iio
  have hψpos : ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E), P.IsAdmissible → 0 < P.topJetNorm := by
    rintro ⟨O, Vp, χ, j⟩ ⟨hA, hS, hst, hc, ha, hf, -, -⟩
    exact hpos E O Vp hA hS χ j hst hc ha hf
  have hcov : ∀ ℓ, ∃ M, ℓ ∈ U M := by
    intro ℓ
    obtain ⟨P, hP, rfl⟩ := hsurj ℓ
    obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.exists_pow_lt hP.2.2.2.2.2.2.2 (hψpos P hP)
    have hM1 : P.boundaryNorm ^ (M + 1) < P.topJetNorm :=
      lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.pow_le_pow_of_lt_one_of_le hP.2.2.2.2.2.2.2 (Nat.le_succ M)) hM
    refine ⟨M + 1, Set.mem_iUnion.2 ⟨Nat.succ_le_succ (Nat.zero_le M), ?_⟩⟩
    show Λ (M + 1) _ (ev P hP) < ((M + 1 : ℕ) : ℝ)
    rw [hΛ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.log_div_lt_of_lt hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2 hM1
  obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.exists_uniform_index_of_open_cover U hU hcov
  refine ⟨h + 1, ?_⟩
  intro O _ _ _ Vp hA hS χ j hst hc ha hf ht1
  let P : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint E := ⟨O, Vp, χ, j⟩
  have hψ : 0 < P.topJetNorm := hpos E O Vp hA hS χ j hst hc ha hf
  show P.boundaryNorm ^ (h + 1) < P.topJetNorm
  rcases eq_or_lt_of_le (show (0 : NNReal) ≤ P.boundaryNorm from zero_le) with ht0 | ht0
  · rw [← ht0, zero_pow (Nat.succ_ne_zero h)]; exact hψ
  · have hP : P.IsAdmissible := ⟨hA, hS, hst, hc, ha, hf, ht0, ht1⟩
    obtain ⟨M, hMh, hMU⟩ := hh (ev P hP)
    obtain ⟨hM1, hlt⟩ := Set.mem_iUnion.1 hMU
    have hlt' : Λ M hM1 (ev P hP) < (M : ℝ) := hlt
    rw [hΛ] at hlt'
    exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.pow_le_pow_of_lt_one_of_le ht1 (by omega)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.lt_of_log_div_lt ht0 ht1 hlt')

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentExistence.ExponentFromJetPsi
