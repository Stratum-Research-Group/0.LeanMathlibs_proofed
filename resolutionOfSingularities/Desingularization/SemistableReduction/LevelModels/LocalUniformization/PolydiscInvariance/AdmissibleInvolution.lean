import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SubstitutionAlgHoms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeLocalSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

section
variable {η : SeminormPoint vk K} {σ : Type}

structure IsAdmissibleInvolution (η : SeminormPoint vk K) (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K) : Prop where
  invol : ∀ F, φ (φ F) = F
  bnd : ∀ F t, 0 ≤ t → (∀ e, η.v (coeff e F) ≤ t) → ∀ d, η.v (coeff d (φ F)) ≤ t
  alg : ∀ x ∈ polyGenerators vk K σ, IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (φ x)

variable {φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K}

theorem IsAdmissibleInvolution.inj (hg : IsAdmissibleInvolution η φ) : Function.Injective φ :=
  Function.LeftInverse.injective hg.invol

theorem isAlgebraic_of_eval_eq_zero {R₁ A : Type*} [CommRing R₁] [CommRing A] [Algebra R₁ A] (B : Subalgebra R₁ A) {x : A} {G : Polynomial A}
    (hG : G ≠ 0) (hc : ∀ i, G.coeff i ∈ B) (he : G.eval x = 0) : IsAlgebraic B x := by
  have hl : G ∈ Polynomial.lifts (algebraMap B A) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts _ |>.1 hl
  refine ⟨q, fun h0 => hG (by rw [← hq, h0, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq]; exact he

theorem apply_mem_boundedAlgebraicSeries (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) : φ F ∈ boundedAlgebraicSeries η σ := by
  obtain ⟨⟨t, hb⟩, G, hG0, hGc, hGe⟩ := hF
  have ht : ∀ e, η.v (coeff e F) ≤ t := fun e => by have := hb.2 e; rwa [radiusPow_one, mul_one] at this
  have ht0 : 0 ≤ t := (η.nonneg _).trans (ht 0)
  refine mem_boundedAlgebraicSeries_of_isAlgebraic (t := t) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩
    (isAlgebraic_map_of_injective φ hg.inj hg.alg (isAlgebraic_of_eval_eq_zero _ hG0 hGc hGe))
  rw [radiusPow_one, mul_one]; exact hg.bnd F t ht0 ht d

theorem apply_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : φ F ∈ boundedAlgebraicSeriesAlgebra η σ := by
  have : boundedAlgebraicSeriesAlgebra η σ ≤ (boundedAlgebraicSeriesAlgebra η σ).comap φ :=
    Algebra.adjoin_le fun x hx => Algebra.subset_adjoin (apply_mem_boundedAlgebraicSeries hR hg hx)
  exact this hF

theorem gaussNorm_apply_of_isAdmissibleInvolution {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) (hg : IsAdmissibleInvolution η φ) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) :
    gaussNorm η (φ F) = gaussNorm η F := by
  have hR : η.R = ⊤ := hP.1
  have h1 : ∀ G ∈ boundedAlgebraicSeriesAlgebra η σ, gaussNorm η (φ G) ≤ gaussNorm η G := fun G hG =>
    gaussNorm_le fun d => hg.bnd G (gaussNorm η G) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms.gaussNorm_nonneg G) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms.le_gaussNorm (isBoundedCoeff_of_mem hP hG)) d
  refine le_antisymm (h1 F hF) ?_
  have := h1 (φ F) (apply_mem_boundedAlgebraicSeriesAlgebra hR hg hF)
  rwa [hg.invol] at this

noncomputable def restrictBoundedAlgebraic (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] boundedAlgebraicSeriesAlgebra η σ :=
  (φ.comp (boundedAlgebraicSeriesAlgebra η σ).val).codRestrict (boundedAlgebraicSeriesAlgebra η σ) (fun F => apply_mem_boundedAlgebraicSeriesAlgebra hR hg F.2)

theorem coe_restrictBoundedAlgebraic (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) (F : boundedAlgebraicSeriesAlgebra η σ) : (restrictBoundedAlgebraic hR hg F : MvPowerSeries σ K) = φ F.1 := rfl
end

section
variable {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {R₀ S : Subalgebra vk.integer K} {p : LocalPresentation vk K}

theorem one_add_radius_mul_X_mem_polynomialSubalgebra (i : Fin p.N) : (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) :=
  add_mem (one_mem _) (mul_mem (Algebra.subset_adjoin (Or.inl ⟨p.T, trivial, rfl⟩))
    (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))

theorem neg_X_mem_polynomialSubalgebra (i : Fin p.N) : (-X i : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) :=
  neg_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem groupLawInverse_mul_one_add_radius_mul_X {i : Fin p.N} (h : p.ε i = true) : groupLawInverse p i * (1 + C p.T * X i) = -X i := by
  rw [groupLawInverse_eq_neg_X_mul_inv p h, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by rw [constantCoeff_one_add_radius_mul_X]; exact one_ne_zero), mul_one]

theorem isAlgebraic_groupLawInverse (i : Fin p.N) : IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N)) (groupLawInverse p i) := by
  have : IsDomain (MvPowerSeries (Fin p.N) K) := NoZeroDivisors.to_isDomain _
  by_cases h : p.ε i = true
  · have hu0 : (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ≠ 0 := fun h0 => by
      have := constantCoeff_one_add_radius_mul_X p i; rw [h0, map_zero] at this; exact zero_ne_one this
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu0)
      (isAlgebraic_algebraMap (⟨_, one_add_radius_mul_X_mem_polynomialSubalgebra i⟩ : polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N))) ?_
    rw [mul_comm, groupLawInverse_mul_one_add_radius_mul_X h]
    exact isAlgebraic_algebraMap (⟨_, neg_X_mem_polynomialSubalgebra i⟩ : polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N))
  · rw [groupLawInverse_eq_neg_X p (by simpa using h)]
    exact isAlgebraic_algebraMap (⟨_, neg_X_mem_polynomialSubalgebra i⟩ : polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N))

theorem groupLawInverse_mem_coeffSubalgebra_unitBall (hP : IsIsometricEmbedding η P) (hF : IsFamilyAt η R₀ S p) (i : Fin p.N) : groupLawInverse p i ∈ coeffSubalgebra (unitBall hP) (Fin p.N) := by
  by_cases h : p.ε i = true
  · rw [groupLawInverse_eq_neg_X_mul_inv p h]
    refine mul_mem (neg_mem (X_mem_coeffSubalgebra _ i)) (inv_mem_coeffSubalgebra ?_ (constantCoeff_one_add_radius_mul_X p i))
    exact add_mem (one_mem _) (mul_mem (C_mem_coeffSubalgebra hF.T_le) (X_mem_coeffSubalgebra _ i))
  · rw [groupLawInverse_eq_neg_X p (by simpa using h)]; exact neg_mem (X_mem_coeffSubalgebra _ i)

theorem isAdmissibleInvolution_inverseSubstAlgHom (hP : IsIsometricEmbedding η P) (hF : IsFamilyAt η R₀ S p) : IsAdmissibleInvolution η (inverseSubstAlgHom p) where
  invol := inverseSubstAlgHom_inverseSubstAlgHom p
  bnd F t ht hFt d := by
    rw [inverseSubstAlgHom_apply]; exact valuation_coeff_subst_le hP (constantCoeff_groupLawInverse p) (groupLawInverse_mem_coeffSubalgebra_unitBall hP hF) ht hFt d
  alg := by
    rintro _ (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
    · rw [inverseSubstAlgHom_C]
      exact isAlgebraic_algebraMap (⟨C f, Algebra.subset_adjoin (Or.inl ⟨f, trivial, rfl⟩)⟩ :
        polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N))
    · rw [inverseSubstAlgHom_X]; exact isAlgebraic_groupLawInverse i

theorem isAdmissibleInvolution_substMapAlgHom (hP : IsIsometricEmbedding η P) (hF : IsFamilyAt η R₀ S p) : IsAdmissibleInvolution η (substMapAlgHom p) where
  invol := substMapAlgHom_substMapAlgHom p hF.grp
  bnd F t ht hFt d := by
    have hR : η.R = ⊤ := hP.1
    rw [substMapAlgHom_apply]
    refine valuation_coeff_subst_le hP (constantCoeff_sumElimXInverse p) (fun i => ?_) ht (fun D => ?_) d
    · cases i with
      | inl j => exact X_mem_coeffSubalgebra _ j
      | inr j => exact groupLawInverse_mem_coeffSubalgebra_unitBall hP hF j
    · rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.coeff_flattenMapCoeffsAlgHom]
      have := (hF.isInvariantUnderUnitPolydisc (coeff (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv (Fin p.N) (Fin p.N) D).2 F) (by rw [hR]; trivial)).2 (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions.exponentSumAddEquiv (Fin p.N) (Fin p.N) D).1
      rw [radiusPow_one, mul_one] at this
      exact this.trans (hFt _)
  alg := by
    rintro _ (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
    · rw [substMapAlgHom_C]; exact isAlgebraic_expansion hF f
    · rw [substMapAlgHom_X]; exact isAlgebraic_groupLawInverse i
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DegreeLocalSubstitution
