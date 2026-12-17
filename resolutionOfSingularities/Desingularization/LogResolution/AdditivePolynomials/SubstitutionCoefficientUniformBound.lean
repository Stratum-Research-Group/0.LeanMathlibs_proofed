import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {K' : Subfield P}
  {C : Subring P} {D : ℕ → C → C} {r : ℕ}

lemma exists_norm_substPolynomialsCoeff_le_mul_lt_one (hD : IsLiftedGaAction K' C D) (hKC : K'.toSubring ≤ C)
    (hnorm : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ K', ‖x‖ = ρ) {aC : Fin r → C} {q : Fin r → Polynomial P}
    (hq : ∀ ν, IsCoeffLiftOfAction D (aC ν) (q ν)) {H : MvPowerSeries (Fin r) P} (hH : Desingularization.NonarchimedeanAnalysis.IsRestricted H)
    (hHK : ∀ I, coeff I H ∈ K') {s : ℝ} (hs : 0 ≤ s) (hHs : ∀ I, ‖coeff I H‖ ≤ s)
    (h0 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (aC ν : P)) H = 0) :
    ∃ β, 0 ≤ β ∧ β < 1 ∧ ∀ m, ‖substPolynomialsCoeff q H m‖ ≤ β * s := by
  have hqle : ∀ ν, CoeffsNormLeOne (q ν) := fun ν => (hq ν).2.1
  have ha : ∀ ν, ‖(aC ν : P)‖ ≤ 1 := fun ν => (hq ν).1
  rcases hs.eq_or_lt with hs0 | hspos
  · refine ⟨0, le_rfl, one_pos, fun m => ?_⟩
    have hz : ∀ I, coeff I H = 0 := fun I => norm_le_zero_iff.1 (hs0 ▸ hHs I)
    have : H = 0 := by ext I; simp [hz I]
    subst this; simp [substPolynomialsCoeff_zero hqle]
  obtain ⟨lam, hlK, hl⟩ := hnorm s⁻¹ (inv_nonneg.2 hs)
  set H' := lam • H
  have hH' : Desingularization.NonarchimedeanAnalysis.IsRestricted H' := isRestricted_smul lam hH
  have hH'K : ∀ I, coeff I H' ∈ K' ∧ ‖coeff I H'‖ ≤ 1 := fun I => by
    refine ⟨by rw [coeff_smul]; exact K'.mul_mem hlK (hHK I), ?_⟩
    rw [coeff_smul, norm_mul, hl]
    calc s⁻¹ * ‖coeff I H‖ ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left (hHs I) (inv_nonneg.2 hs)
      _ = 1 := inv_mul_cancel₀ hspos.ne'
  have h0' : (((0 : C)) : P) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (aC ν : P)) H' := by
    rw [evalTsum_smul ha, h0]; simp
  have hlt : ∀ m, ‖substPolynomialsCoeff q H' m‖ < 1 := fun m => by
    have h1 := norm_substPolynomialsCoeff_sub_lt_one hD hKC hq hH' hH'K 0 h0' m
    have h2 := (hD.le m 0 (by simp)).2 (by simp)
    have := IsUltrametricDist.norm_add_le_max (substPolynomialsCoeff q H' m - (D m 0 : P)) (D m 0 : P)
    rw [sub_add_cancel] at this
    exact this.trans_lt (max_lt h1 h2)
  obtain ⟨β, hβ0, hβ1, hβ⟩ := exists_uniform_bound_lt_one_of_tendsto_zero hlt (tendsto_norm_substPolynomialsCoeff hqle hH')
  refine ⟨β, hβ0, hβ1, fun m => ?_⟩
  have hm := hβ m
  rw [substPolynomialsCoeff_smul hqle lam H m, norm_mul, hl, inv_mul_le_iff₀ hspos] at hm
  rw [mul_comm]; exact hm

theorem exists_uniform_norm_substPolynomialsCoeff_le_lt_one (hT : TateSubmoduleNormedGenerators.{u}) (hK : IsClosed (K' : Set P)) (hD : IsLiftedGaAction K' C D)
    (hKC : K'.toSubring ≤ C) (hnorm : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ K', ‖x‖ = ρ) {aC : Fin r → C}
    {q : Fin r → Polynomial P} (hq : ∀ ν, IsCoeffLiftOfAction D (aC ν) (q ν)) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ H : MvPowerSeries (Fin r) P, Desingularization.NonarchimedeanAnalysis.IsRestricted H →
      (∀ I, coeff I H ∈ K' ∧ ‖coeff I H‖ ≤ 1) → Desingularization.NonarchimedeanAnalysis.evalTsum (fun ν => (aC ν : P)) H = 0 →
      ∀ m, ‖substPolynomialsCoeff q H m‖ ≤ ε := by
  classical
  have : CompleteSpace K' := hK.completeSpace_coe
  have hqle : ∀ ν, CoeffsNormLeOne (q ν) := fun ν => (hq ν).2.1
  have ha : ∀ ν, ‖(aC ν : P)‖ ≤ 1 := fun ν => (hq ν).1
  set a : Fin r → P := fun ν => (aC ν : P)
  let lift : MvPowerSeries (Fin r) K' →+* MvPowerSeries (Fin r) P := MvPowerSeries.map K'.subtype
  have hcl : ∀ c I, coeff I (lift c) = ((coeff I c : K') : P) := fun c I => rfl
  have hnK : ∀ x : K', ‖(x : P)‖ = ‖x‖ := fun x => rfl
  have hrl : ∀ c, Desingularization.NonarchimedeanAnalysis.IsRestricted c → Desingularization.NonarchimedeanAnalysis.IsRestricted (lift c) := fun c hc δ hδ => by
    exact hc δ hδ
  let M : Set (Fin 1 → MvPowerSeries (Fin r) K') :=
    {x | Desingularization.NonarchimedeanAnalysis.IsRestricted (x 0) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum a (lift (x 0)) = 0}
  have h0 : (0 : Fin 1 → MvPowerSeries (Fin r) K') ∈ M :=
    ⟨isRestricted_zero, by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]⟩
  have hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M := fun x hx y hy =>
    ⟨by simpa using isRestricted_add hx.1 hy.1, by
      simp only [Pi.add_apply, map_add]
      rw [evalTsum_add ha (hrl _ hx.1) (hrl _ hy.1), hx.2, hy.2, add_zero]⟩
  have hsmul : ∀ c : MvPowerSeries (Fin r) K', Desingularization.NonarchimedeanAnalysis.IsRestricted c → ∀ x ∈ M, c • x ∈ M := fun c hc x hx =>
    ⟨by simpa using isRestricted_mul hc hx.1, by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [evalTsum_mul ha (hrl _ hc) (hrl _ hx.1), hx.2, mul_zero]⟩
  have hMr : ∀ x ∈ M, ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (x i) := fun x hx i => by
    rw [Subsingleton.elim i 0]; exact hx.1
  obtain ⟨t, g, hgM, hdec⟩ := hT K' r 1 M hMr h0 hadd hsmul
  have hl : ∀ l, ∃ β, 0 ≤ β ∧ β < 1 ∧ ∀ m, ‖substPolynomialsCoeff q (lift (g l 0)) m‖ ≤ β * Desingularization.NonarchimedeanAnalysis.supNorm (g l 0) :=
    fun l => exists_norm_substPolynomialsCoeff_le_mul_lt_one hD hKC hnorm hq (hrl _ (hgM l).1)
      (fun I => by rw [hcl]; exact (coeff I (g l 0)).2) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      (fun I => by rw [hcl, hnK]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hgM l).1) I) (hgM l).2
  choose β hβ0 hβ1 hβ using hl
  obtain ⟨ε, hε0, hε1, hεβ⟩ := exists_uniform_bound_lt_one_fin β hβ1
  refine ⟨ε, hε0, hε1, fun H hH hHK hH0 m => ?_⟩
  let H' : MvPowerSeries (Fin r) K' := fun I => ⟨coeff I H, (hHK I).1⟩
  have hlH : lift H' = H := by ext I; rw [hcl]; rfl
  have hH'r : Desingularization.NonarchimedeanAnalysis.IsRestricted H' := fun δ hδ => hH δ hδ
  have hxM : (fun _ : Fin 1 => H') ∈ M := ⟨hH'r, by simp only; rw [hlH]; exact hH0⟩
  obtain ⟨c, hcr, hx, hcn⟩ := hdec _ hxM
  have hH'1 : Desingularization.NonarchimedeanAnalysis.supNorm H' ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => (hHK I).2
  have hxe : H = ∑ l, lift (c l) * lift (g l 0) := by
    have := congrFun hx 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← hlH, this, map_sum]
    simp only [map_mul]
  rw [hxe, substPolynomialsCoeff_sum hqle _ _ (fun l _ => isRestricted_mul (hrl _ (hcr l)) (hrl _ (hgM l).1))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun l _ => ?_
  rw [substPolynomialsCoeff_mul hqle (hrl _ (hcr l)) (hrl _ (hgM l).1), PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0 fun x _ => ?_
  rw [coeff_substPolynomials, coeff_substPolynomials, norm_mul]
  have hc1 : ‖substPolynomialsCoeff q (lift (c l)) x.1‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c l) :=
    norm_substPolynomialsCoeff_le hqle (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      (fun I => by rw [hcl, hnK]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hcr l)) I) _
  have hprod : Desingularization.NonarchimedeanAnalysis.supNorm (c l) * Desingularization.NonarchimedeanAnalysis.supNorm (g l 0) ≤ 1 := (hcn l 0).trans (by simpa using hH'1)
  calc ‖substPolynomialsCoeff q (lift (c l)) x.1‖ * ‖substPolynomialsCoeff q (lift (g l 0)) x.2‖
      ≤ Desingularization.NonarchimedeanAnalysis.supNorm (c l) * (β l * Desingularization.NonarchimedeanAnalysis.supNorm (g l 0)) :=
        mul_le_mul hc1 (hβ l x.2) (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    _ = β l * (Desingularization.NonarchimedeanAnalysis.supNorm (c l) * Desingularization.NonarchimedeanAnalysis.supNorm (g l 0)) := by ring
    _ ≤ β l * 1 := mul_le_mul_of_nonneg_left hprod (hβ0 l)
    _ ≤ ε := by rw [mul_one]; exact hεβ l

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
