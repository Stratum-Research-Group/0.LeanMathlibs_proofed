import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InverseSubstitutionAlgHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FlattenComposeExpansions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {p : LocalPresentation vk K} {η : SeminormPoint vk K}

theorem inverseSubstAlgHom_mem_boundedAlgebraicSeries (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeries η (Fin p.N)) : inverseSubstAlgHom p F ∈ boundedAlgebraicSeries η (Fin p.N) := by
  classical
  obtain ⟨⟨t, hBd⟩, G, hG0, hGc, hAuxSeriesVanishes⟩ := hF
  have hb : ∀ d, η.v (coeff d F) ≤ t := fun d => by
    have := hBd.2 d
    rwa [radiusPow_one, mul_one] at this
  have ht : 0 ≤ t := (η.nonneg _).trans (hb 0)
  refine ⟨⟨t, fun d => by rw [hR]; trivial, fun d => ?_⟩, ?_⟩
  · rw [radiusPow_one, mul_one, inverseSubstAlgHom_apply]
    exact toFun_coeff_subst_inverseSubst_le hR hT ht hb d
  have hex : ∀ j, ∃ n : ℕ, commonDenominator p ^ n * inverseSubstAlgHom p (G.coeff j) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (Fin p.N) :=
    fun j => exists_commonDenominator_pow_mul_mem (polynomialSubalgebra_mono le_top _ (hGc j))
  choose n hn using hex
  set M := ∑ j ∈ Finset.range (G.natDegree + 1), n j
  set φr : MvPowerSeries (Fin p.N) K →+* MvPowerSeries (Fin p.N) K := (inverseSubstAlgHom p).toRingHom
  refine ⟨Polynomial.C (commonDenominator p ^ M) * G.map φr, ?_, fun j => ?_, ?_⟩
  · refine mul_ne_zero (Polynomial.C_ne_zero.2 (pow_ne_zero _ commonDenominator_ne_zero)) ?_
    intro h
    apply hG0
    exact Polynomial.map_injective φr inverseSubstAlgHom_injective (by rw [h, Polynomial.map_zero])
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hj : G.coeff j = 0
    · rw [hj, map_zero, mul_zero]
      exact zero_mem _
    have hle : n j ≤ M :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hj)))
    have e : commonDenominator p ^ M * φr (G.coeff j) = commonDenominator p ^ (M - n j) * (commonDenominator p ^ n j * inverseSubstAlgHom p (G.coeff j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]; rfl
    rw [e]
    exact mul_mem (pow_mem commonDenominator_mem_polynomialSubalgebra _) (hn j)
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
    have : Polynomial.eval₂ φr (inverseSubstAlgHom p F) G = φr (G.eval F) := Polynomial.eval₂_hom φr F
    rw [this, hAuxSeriesVanishes, map_zero, mul_zero]

theorem inverseSubstAlgHom_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)) : inverseSubstAlgHom p F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) := by
  have h1 : inverseSubstAlgHom p F ∈ (boundedAlgebraicSeriesAlgebra η (Fin p.N)).map (inverseSubstAlgHom p) := ⟨F, hF, rfl⟩
  rw [boundedAlgebraicSeriesAlgebra, AlgHom.map_adjoin] at h1
  refine Algebra.adjoin_mono ?_ h1
  rintro _ ⟨G, hG, rfl⟩
  exact inverseSubstAlgHom_mem_boundedAlgebraicSeries hR hT hG

theorem gaussNorm_inverseSubstAlgHom_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)) : gaussNorm η (inverseSubstAlgHom p F) ≤ gaussNorm η F := by
  refine gaussNorm_le fun d => ?_
  rw [inverseSubstAlgHom_apply]
  exact toFun_coeff_subst_inverseSubst_le hP.1 hT (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms.gaussNorm_nonneg F) (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms.le_gaussNorm (isBoundedCoeff_of_mem hP hF)) d

theorem gaussNorm_inverseSubstAlgHom {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)) : gaussNorm η (inverseSubstAlgHom p F) = gaussNorm η F := by
  refine le_antisymm (gaussNorm_inverseSubstAlgHom_le hP hT hF) ?_
  have := gaussNorm_inverseSubstAlgHom_le hP hT (inverseSubstAlgHom_mem_boundedAlgebraicSeriesAlgebra hP.1 hT hF)
  rwa [inverseSubstAlgHom_inverseSubstAlgHom] at this

noncomputable def inverseSubstOnBoundedAlgebraic (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
  ((inverseSubstAlgHom p).comp (boundedAlgebraicSeriesAlgebra η (Fin p.N)).val).codRestrict (boundedAlgebraicSeriesAlgebra η (Fin p.N)) (fun x => inverseSubstAlgHom_mem_boundedAlgebraicSeriesAlgebra hR hT x.2)

theorem coe_inverseSubstOnBoundedAlgebraic_apply (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) (x : boundedAlgebraicSeriesAlgebra η (Fin p.N)) :
    (inverseSubstOnBoundedAlgebraic hR hT x : MvPowerSeries (Fin p.N) K) = inverseSubstAlgHom p x.1 := rfl

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
