import Desingularization.SemistableReduction.LevelSubgroups.FiberRestriction
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {V : Type u} [NormedField V]
  [IsUltrametricDist V] [Algebra F V]

lemma isUltrametricNorm_of_norm_algebraMap (hF : ∀ a : F, ‖algebraMap F V a‖ = ‖a‖) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsUltrametricSeminorm (P := F) (fun x : V => ‖x‖) where
  add x y := IsUltrametricDist.norm_add_le_max x y
  smul a x := by rw [Algebra.smul_def, norm_mul, hF]

lemma norm_smul_of_norm_algebraMap (hF : ∀ a : F, ‖algebraMap F V a‖ = ‖a‖) (a : F) (x : V) : ‖a • x‖ = ‖a‖ * ‖x‖ :=
  (isUltrametricNorm_of_norm_algebraMap hF).smul a x

theorem exists_orthonormal_frame (hF : ∀ a : F, ‖algebraMap F V a‖ = ‖a‖) (hsph : Desingularization.AbsorbingWords.SphericallyComplete F)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : F, ‖c‖ = r) {r : ℕ} (e : Fin r → V) :
    ∃ (d : ℕ) (σ : Fin d → Fin r) (A : Matrix (Fin d) (Fin d) F) (B : Matrix (Fin r) (Fin d) F),
      (∀ (y : Fin d → F) (a : Fin d), ‖y a‖ ≤ ‖∑ b, y b • ∑ l, A b l • e (σ l)‖) ∧
      (∀ a, ‖∑ l, A a l • e (σ l)‖ = 1) ∧
      ∀ l, e l = ∑ a, B l a • ∑ l', A a l' • e (σ l') := by
  classical
  obtain ⟨κ, aκ, hinj, hspan, hli⟩ := exists_linearIndependent' F e
  haveI : Finite κ := Finite.of_injective aκ hinj
  letI := Fintype.ofFinite κ
  set d := Fintype.card κ
  let eκ : Fin d ≃ κ := (Fintype.equivFin κ).symm
  let σ : Fin d → Fin r := aκ ∘ eκ
  have hli' : LinearIndependent F (e ∘ σ) := hli.comp eκ eκ.injective
  have hspan' : Submodule.span F (Set.range (e ∘ σ)) = Submodule.span F (Set.range e) := by
    rw [← hspan]; congr 1
    exact (eκ.surjective.range_comp (e ∘ aκ))
  obtain ⟨f, hfspan, hforth⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_orthogonal_spanning_family hsph (isUltrametricNorm_of_norm_algebraMap hF) d (e ∘ σ)
  have hfli : LinearIndependent F f := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hfspan, finrank_span_eq_card hli']
  have hf0 : ∀ a, f a ≠ 0 := fun a => hfli.ne_zero a
  choose lam hlam using fun a => honto (‖f a‖⁻¹) (inv_nonneg.2 (norm_nonneg _))
  have hlam0 : ∀ a, lam a ≠ 0 := fun a h => by
    have := hlam a; rw [h, norm_zero] at this
    exact inv_ne_zero (norm_ne_zero_iff.2 (hf0 a)) this.symm
  have hmemA : ∀ a, ∃ c : Fin d → F, ∑ i, c i • (e ∘ σ) i = f a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun F).1 (hfspan ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose A' hA' using hmemA
  have hmemB : ∀ l, ∃ c : Fin d → F, ∑ i, c i • f i = e l := fun l =>
    (Submodule.mem_span_range_iff_exists_fun F).1
      (by rw [hfspan, hspan']; exact Submodule.subset_span ⟨l, rfl⟩)
  choose B' hB' using hmemB
  have hx : ∀ a, ∑ l, (lam a * A' a l) • e (σ l) = lam a • f a := by
    intro a; rw [← hA' a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul]; rfl
  refine ⟨d, σ, Matrix.of fun a l => lam a * A' a l, Matrix.of fun l a => B' l a * (lam a)⁻¹, ?_, ?_, ?_⟩
  · intro y a
    simp only [Matrix.of_apply, hx, smul_smul]
    have := hforth (fun b => y b * lam b) a
    rw [norm_mul, hlam a] at this
    rwa [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 a)), mul_one] at this
  · intro a
    simp only [Matrix.of_apply, hx]
    rw [norm_smul_of_norm_algebraMap hF, hlam a, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 a))]
  · intro l
    simp only [Matrix.of_apply, hx, smul_smul]
    rw [← hB' l]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, inv_mul_cancel₀ (hlam0 a), mul_one]

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension

namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {σ : Type} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q]

theorem norm_le_supNorm_sum_smul_map (ι : P →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {d : ℕ}
    (Z : Fin d → MvPowerSeries σ P) (hZ : ∀ b I, ‖coeff I (Z b)‖ ≤ 1)
    (hlow : ∀ (y : Fin d → P) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • Z b)) (c : Fin d → Q) (a : Fin d) :
    ‖c a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • map ι (Z b)) := by
  classical
  letI : Algebra P Q := ι.toAlgebra
  have hF : ∀ x : P, ‖algebraMap P Q x‖ = ‖x‖ := hι
  obtain ⟨f, hfspan, hforth⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_orthogonal_spanning_family hsph (isUltrametricNorm_of_norm_algebraMap hF) d c
  have hmem : ∀ b, ∃ lam : Fin d → P, ∑ i, lam i • f i = c b := fun b =>
    (Submodule.mem_span_range_iff_exists_fun P).1 (hfspan ▸ Submodule.subset_span ⟨b, rfl⟩)
  choose lam hlam using hmem
  set T := ∑ b, c b • map ι (Z b) with hT
  have hcoef : ∀ I, coeff I T = ∑ i, (∑ b, lam b i * coeff I (Z b)) • f i := by
    intro I
    simp only [hT, map_sum, MvPowerSeries.coeff_smul, coeff_map, smul_eq_mul]
    simp_rw [← hlam, Algebra.smul_def, Finset.sum_mul, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    show (algebraMap P Q) (lam b i) * f i * (algebraMap P Q) ((coeff I) (Z b)) = _
    ring
  have hTb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs T := by
    refine ⟨∑ b, ‖c b‖, fun I => ?_⟩
    simp only [hT, map_sum, MvPowerSeries.coeff_smul, coeff_map, smul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul, hι]
    exact mul_le_of_le_one_right (norm_nonneg _) (hZ b I)
  have hT0 : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm T := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg T
  have hkey : ∀ i, ‖f i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, lam b i • Z b) ≤ Desingularization.NonarchimedeanAnalysis.supNorm T := by
    intro i
    rcases (norm_nonneg (f i)).lt_or_eq with hfi | hfi
    · rw [← le_div_iff₀' hfi]
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (div_nonneg hT0 hfi.le) fun I => ?_
      rw [le_div_iff₀' hfi]
      have h1 := hforth (fun i => ∑ b, lam b i * coeff I (Z b)) i
      rw [← hcoef] at h1
      have h2 : coeff I (∑ b, lam b i • Z b) = ∑ b, lam b i * coeff I (Z b) := by
        simp [map_sum, MvPowerSeries.coeff_smul]
      rw [h2, mul_comm]
      exact h1.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hTb I)
    · rw [← hfi, zero_mul]; exact hT0
  rw [← hlam a]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hT0 fun i _ => ?_
  rw [norm_smul_of_norm_algebraMap hF, mul_comm]
  calc ‖f i‖ * ‖lam a i‖ ≤ ‖f i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, lam b i • Z b) :=
        mul_le_mul_of_nonneg_left (hlow (fun b => lam b i) a) (norm_nonneg _)
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm T := hkey i

end
end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
