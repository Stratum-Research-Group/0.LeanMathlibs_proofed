import Desingularization.SemistableReduction.PthRootSeries.Overconvergence
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.CompleteValuedFields.EvalTsum
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UltralimitExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_tsum_sub_sum_le {ι : Type*} {t : ι → P} (hs : Summable t) (F : Finset ι) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∉ F, ‖t i‖ ≤ B) : ‖∑' i, t i - ∑ i ∈ F, t i‖ ≤ B := by
  rw [← hs.sum_add_tsum_compl (s := F), add_sub_cancel_left]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun i => h i.1 fun hi => i.2 (Finset.mem_coe.2 hi)

noncomputable def degreeLeFinset (j N : ℕ) : Finset (Fin j →₀ ℕ) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset

lemma mem_degreeLeFinset {j N : ℕ} {I : Fin j →₀ ℕ} : I ∈ degreeLeFinset j N ↔ I.degree ≤ N := by simp [degreeLeFinset]

lemma norm_evalAt_sub_sum_degreeLeFinset_le {j : ℕ} {a : Fin j → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ha : ∀ m, ‖a m‖ ≤ ρ) {f : MvPowerSeries (Fin j) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (N : ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - ∑ I ∈ degreeLeFinset j N, coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  apply norm_tsum_sub_sum_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (fun m => (ha m).trans_lt hρ1) hf) _
    (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (pow_nonneg hρ0 _))
  intro I hI
  have hd : N + 1 ≤ I.degree := by rw [mem_degreeLeFinset] at hI; omega
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_monomialEval_le hρ0 ha hf I).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le hd) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {R : Subring (ℕ → P)}

def evalRingHom (R : Subring (ℕ → P)) (n : ℕ) : R →+* P := (Pi.evalRingHom (fun _ : ℕ => P) n).comp R.subtype

lemma evalRingHom_apply (n : ℕ) (x : R) : evalRingHom R n x = (x : ℕ → P) n := rfl

lemma evalAt_map_eq_ultralimit (Ψ : R →+* Q) (U : Ultrafilter ℕ) (ι : P →+* Q)
    (hlim : ∀ x : R, Tendsto (fun n => ‖(x : ℕ → P) n‖) U (𝓝 ‖Ψ x‖))
    (hconst : ∀ (c : P) (h : (fun _ : ℕ => c) ∈ R), Ψ ⟨fun _ => c, h⟩ = ι c)
    (hC : ∀ c : P, (fun _ : ℕ => c) ∈ R)
    {j : ℕ} {f : MvPowerSeries (Fin j) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : ℕ → Fin j → P) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ n m, ‖a n m‖ ≤ ρ) (aS : ∀ m, (fun n => a n m) ∈ R)
    (xS : (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum (a n) f) ∈ R) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f) = Ψ ⟨_, xS⟩ := by
  have ha₀ : ∀ m, ‖Ψ ⟨_, aS m⟩‖ ≤ ρ := fun m =>
    le_of_tendsto (hlim _) (Eventually.of_forall fun n => ha n m)
  have hιn : ∀ c : P, ‖ι c‖ = ‖c‖ := fun c => by
    rw [← hconst c (hC c)]; exact tendsto_nhds_unique (hlim _) tendsto_const_nhds
  have hbf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι f) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun I => by rw [coeff_map, hιn]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I⟩
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (map ι f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by rw [coeff_map, hιn]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I
  let s : ℕ → R := fun N => ∑ I ∈ degreeLeFinset j N, ⟨_, hC (coeff I f)⟩ * I.prod fun m e => (⟨_, aS m⟩ : R) ^ e
  have hΨs : ∀ N, Ψ (s N) = ∑ I ∈ degreeLeFinset j N, coeff I (map ι f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => Ψ ⟨_, aS m⟩) I :=
    fun N => by simp only [s, map_sum, map_mul, Finsupp.prod, map_prod, map_pow, hconst, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]
  have hev : ∀ N n, evalRingHom R n (s N) = ∑ I ∈ degreeLeFinset j N, coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (a n) I := fun N n => by
    simp only [s, map_sum, map_mul, Finsupp.prod, map_prod, map_pow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; rfl
  have hb : ∀ N, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f) - Ψ ⟨_, xS⟩‖ ≤
      2 * Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := fun N => by
    have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f) - Ψ (s N)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := by
      rw [hΨs]; exact (norm_evalAt_sub_sum_degreeLeFinset_le hρ0 hρ1 ha₀ hbf N).trans
        (mul_le_mul_of_nonneg_right hsup (pow_nonneg hρ0 _))
    have h2 : ‖Ψ (s N) - Ψ ⟨_, xS⟩‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := by
      rw [norm_sub_rev, ← map_sub]
      refine le_of_tendsto (hlim _) (Eventually.of_forall fun n => ?_)
      change ‖evalRingHom R n (⟨_, xS⟩ - s N)‖ ≤ _
      rw [map_sub, hev]
      exact norm_evalAt_sub_sum_degreeLeFinset_le hρ0 hρ1 (ha n) hf N
    linarith [norm_sub_le_norm_sub_add_norm_sub (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f)) (Ψ (s N))
      (Ψ ⟨_, xS⟩)]
  have hT : Tendsto (fun N : ℕ => 2 * Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (tendsto_add_atTop_nat 1)).const_mul (2 * Desingularization.NonarchimedeanAnalysis.supNorm f)
  have h0 := ge_of_tendsto' hT hb
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UltralimitExtension
