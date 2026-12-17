import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

def IsBoundedCoeff (η : SeminormPoint vk K) {σ : Type} (F : MvPowerSeries σ K) : Prop := ∃ t, 0 ≤ t ∧ ∀ d, η.v (coeff d F) ≤ t

theorem radiusPow_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  simp [radiusPow, Finsupp.prod]

section
variable {η : SeminormPoint vk K} {P : K →ₐ[k] Ω}

theorem toFun_eq_norm_apply (hP : IsIsometricEmbedding η P) (f : K) : η.v f = ‖P f‖ := (hP.2.1 f).symm

theorem toFun_zero_of_isIsometricEmbedding (hP : IsIsometricEmbedding η P) : η.v 0 = 0 := by rw [toFun_eq_norm_apply hP]; simp

theorem toFun_eq_zero_iff (hP : IsIsometricEmbedding η P) {f : K} : η.v f = 0 ↔ f = 0 := by
  rw [toFun_eq_norm_apply hP, norm_eq_zero, _root_.map_eq_zero]

theorem le_gaussNorm {σ : Type} {F : MvPowerSeries σ K} (h : IsBoundedCoeff η F) (d : σ →₀ ℕ) : η.v (coeff d F) ≤ gaussNorm η F := by
  obtain ⟨t, -, ht⟩ := h
  exact le_ciSup (f := fun d => η.v (coeff d F)) ⟨t, by rintro _ ⟨d, rfl⟩; exact ht d⟩ d

theorem gaussNorm_le {σ : Type} {F : MvPowerSeries σ K} {t : ℝ} (h : ∀ d, η.v (coeff d F) ≤ t) : gaussNorm η F ≤ t :=
  ciSup_le h

theorem gaussNorm_nonneg {σ : Type} (F : MvPowerSeries σ K) : 0 ≤ gaussNorm η F :=
  Real.iSup_nonneg fun _ => η.nonneg _

theorem isBoundedCoeff_of_isBoundedOnPolydisc {σ : Type} {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => 1) F t) : IsBoundedCoeff η F := by
  refine ⟨max t 0, le_max_right _ _, fun d => ?_⟩
  have := h.2 d
  rw [radiusPow_one, mul_one] at this
  exact this.trans (le_max_left _ _)

theorem isBoundedCoeff_of_mem (hP : IsIsometricEmbedding η P) {σ : Type} {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : IsBoundedCoeff η F := by
  classical
  induction hF using Algebra.adjoin_induction with
  | mem x hx => exact isBoundedCoeff_of_isBoundedOnPolydisc hx.1.choose_spec
  | algebraMap c =>
    refine ⟨η.v (algebraMap k K c), η.nonneg _, fun d => ?_⟩
    rw [MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact le_rfl
    · rw [toFun_zero_of_isIsometricEmbedding hP]; exact η.nonneg _
  | add x y _ _ hx hy =>
    obtain ⟨s, hs0, hs⟩ := hx
    obtain ⟨t, ht0, ht⟩ := hy
    refine ⟨max s t, le_max_of_le_left hs0, fun d => ?_⟩
    rw [map_add, toFun_eq_norm_apply hP, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [← toFun_eq_norm_apply hP]; exact hs d
    · rw [← toFun_eq_norm_apply hP]; exact ht d
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs0, hs⟩ := hx
    obtain ⟨t, ht0, ht⟩ := hy
    refine ⟨s * t, mul_nonneg hs0 ht0, fun d => ?_⟩
    rw [coeff_mul, toFun_eq_norm_apply hP, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hs0 ht0) fun q _ => ?_
    rw [map_mul, norm_mul, ← toFun_eq_norm_apply hP, ← toFun_eq_norm_apply hP]
    exact mul_le_mul (hs _) (ht _) (η.nonneg _) hs0

theorem le_gaussNorm_of_mem (hP : IsIsometricEmbedding η P) {σ : Type} {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) (d : σ →₀ ℕ) :
    η.v (coeff d F) ≤ gaussNorm η F := le_gaussNorm (isBoundedCoeff_of_mem hP hF) d

theorem polynomialSubalgebra_mono {S S' : Subalgebra vk.integer K} (h : S ≤ S') (σ : Type) : polynomialSubalgebra S σ ≤ polynomialSubalgebra S' σ :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h))

theorem mem_boundedAlgebraicSeries_of_isAlgebraic {σ : Type} {F : MvPowerSeries σ K} {t : ℝ} (hb : IsBoundedOnPolydisc η (fun _ => 1) F t)
    (ha : IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) F) : F ∈ boundedAlgebraicSeries η σ := by
  obtain ⟨q, hq0, hq⟩ := ha
  refine ⟨⟨t, hb⟩, q.map (algebraMap _ _), ?_, fun i => ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (Subtype.val_injective)).2 hq0
  · rw [Polynomial.coeff_map]; exact (q.coeff i).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hq

theorem C_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (hP : IsIsometricEmbedding η P) {σ : Type} (f : K) : (C f : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ := by
  classical
  refine Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_isAlgebraic (t := η.v f) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩ ?_)
  · rw [radiusPow_one, mul_one, coeff_C]; split_ifs
    · exact le_rfl
    · rw [toFun_zero_of_isIsometricEmbedding hP]; exact η.nonneg _
  · exact isAlgebraic_algebraMap (⟨C f, Algebra.subset_adjoin (Or.inl ⟨f, trivial, rfl⟩)⟩ :
      polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ)

theorem X_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (hP : IsIsometricEmbedding η P) {σ : Type} (i : σ) : (X i : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ := by
  classical
  refine Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_isAlgebraic (t := 1) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩ ?_)
  · rw [radiusPow_one, mul_one, coeff_X]; split_ifs
    · rw [toFun_eq_norm_apply hP, map_one, norm_one]
    · rw [toFun_zero_of_isIsometricEmbedding hP]; exact zero_le_one
  · exact isAlgebraic_algebraMap (⟨X i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩ :
      polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ)

end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
