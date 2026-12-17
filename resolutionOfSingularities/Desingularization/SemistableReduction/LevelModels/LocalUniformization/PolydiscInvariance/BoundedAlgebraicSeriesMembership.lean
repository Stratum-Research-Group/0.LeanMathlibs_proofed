import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffDivisor
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ τ : Type}

section
variable {η : SeminormPoint vk K}

theorem mem_support_of_eq_top (hR : η.R = ⊤) (x : K) : x ∈ η.R := by
  rw [hR]
  exact Algebra.mem_top

theorem toFun_zero (hR : η.R = ⊤) : η.v 0 = 0 :=
  (η.supp 0 (mem_support_of_eq_top hR 0)).2 fun h => h.2.1 rfl

theorem eq_zero_of_toFun_eq_zero (hR : η.R = ⊤) {x : K} (h : η.v x = 0) : x = 0 := by
  by_contra hx
  exact (η.supp x (mem_support_of_eq_top hR x)).1 h ⟨mem_support_of_eq_top hR x, hx, mem_support_of_eq_top hR _⟩

theorem radiusPow_one (d : σ →₀ ℕ) : radiusPow (fun _ : σ => (1 : ℝ)) d = 1 := by
  simp [radiusPow, Finsupp.prod]

theorem isBoundedOnPolydisc_one_iff (hR : η.R = ⊤) {F : MvPowerSeries σ K} {t : ℝ} :
    IsBoundedOnPolydisc η (fun _ => 1) F t ↔ ∀ d, η.v (coeff d F) ≤ t := by
  simp only [IsBoundedOnPolydisc, radiusPow_one, mul_one]
  exact ⟨fun h => h.2, fun h => ⟨fun d => mem_support_of_eq_top hR _, h⟩⟩

theorem toFun_coeff_C_le (hR : η.R = ⊤) (c : K) (d : σ →₀ ℕ) : η.v (coeff d (C c : MvPowerSeries σ K)) ≤ η.v c := by
  classical
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · rw [toFun_zero hR]
    exact η.nonneg _

theorem toFun_coeff_X_le_one (hR : η.R = ⊤) (j : σ) (d : σ →₀ ℕ) : η.v (coeff d (X j : MvPowerSeries σ K)) ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs
  · rw [η.one]
  · rw [toFun_zero hR]
    exact zero_le_one

theorem C_mem_polynomialSubalgebra (c : K) : (C c : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ :=
  Algebra.subset_adjoin (Or.inl ⟨c, Algebra.mem_top, rfl⟩)

theorem X_mem_polynomialSubalgebra (S : Subalgebra vk.integer K) (j : σ) : (X j : MvPowerSeries σ K) ∈ polynomialSubalgebra S σ :=
  Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem polynomialSubalgebra_mono {S S' : Subalgebra vk.integer K} (h : S ≤ S') : polynomialSubalgebra S σ ≤ polynomialSubalgebra S' σ :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono h))

theorem mem_boundedAlgebraicSeries_of_eval_eq_zero (hR : η.R = ⊤) {F : MvPowerSeries σ K} (t : ℝ) (ht : ∀ d, η.v (coeff d F) ≤ t)
    (G : Polynomial (MvPowerSeries σ K)) (hG : G ≠ 0) (hc : ∀ i, G.coeff i ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ)
    (he : G.eval F = 0) : F ∈ boundedAlgebraicSeries η σ :=
  ⟨⟨t, (isBoundedOnPolydisc_one_iff hR).2 ht⟩, G, hG, hc, he⟩

theorem mem_boundedAlgebraicSeries_of_mem_polynomialSubalgebra (hR : η.R = ⊤) {F : MvPowerSeries σ K} (t : ℝ) (ht : ∀ d, η.v (coeff d F) ≤ t)
    (hF : F ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) : F ∈ boundedAlgebraicSeries η σ := by
  classical
  refine mem_boundedAlgebraicSeries_of_eval_eq_zero hR t ht (Polynomial.X - Polynomial.C F) (Polynomial.X_sub_C_ne_zero F) (fun i => ?_) (by simp)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  refine Subalgebra.sub_mem _ ?_ ?_
  · split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · split_ifs
    · exact hF
    · exact Subalgebra.zero_mem _

theorem C_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (c : K) : (C c : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ :=
  Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_mem_polynomialSubalgebra hR _ (toFun_coeff_C_le hR c) (C_mem_polynomialSubalgebra c))

theorem X_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (j : σ) : (X j : MvPowerSeries σ K) ∈ boundedAlgebraicSeriesAlgebra η σ :=
  Algebra.subset_adjoin (mem_boundedAlgebraicSeries_of_mem_polynomialSubalgebra hR _ (toFun_coeff_X_le_one hR j) (X_mem_polynomialSubalgebra _ j))

theorem polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (S : Subalgebra vk.integer K) : ∀ ⦃F : MvPowerSeries σ K⦄, F ∈ polynomialSubalgebra S σ → F ∈ boundedAlgebraicSeriesAlgebra η σ := by
  have h : polynomialSubalgebra S σ ≤ (boundedAlgebraicSeriesAlgebra η σ).restrictScalars vk.integer := by
    refine Algebra.adjoin_le ?_
    rintro F (⟨c, -, rfl⟩ | ⟨j, rfl⟩)
    · exact C_mem_boundedAlgebraicSeriesAlgebra hR c
    · exact X_mem_boundedAlgebraicSeriesAlgebra hR j
  exact fun F hF => (Subalgebra.mem_restrictScalars vk.integer).1 (h hF)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
