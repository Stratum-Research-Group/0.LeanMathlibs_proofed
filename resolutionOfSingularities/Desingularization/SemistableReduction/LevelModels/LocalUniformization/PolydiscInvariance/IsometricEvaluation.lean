import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EvaluationIntoImageField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundedAlgebraicSeries
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem existsIsometricEvaluation_of_weightedBoundProperties (hG : WeightedBoundProperties vk) : ExistsIsometricEvaluation vk := by
  intro K _ _ Ω _ _ _ _ N η P L a hEmb hBig hIso hImg hEss hGa
  obtain ⟨hR, hP, hk⟩ := hIso
  have := hEss
  obtain ⟨ι0, hι0⟩ := hEmb (FractionFieldBoundedSeries η (Fin N)) (trdeg_fractionFieldBoundedSeries_lt_alephZero hR) (gaussValuationFractionField hG hR) (fun c => gaussValuationFractionField_algebraMap_baseField hG hR hk c)
  have hnE : ∀ x : boundedAlgebraicSeriesAlgebra η (Fin N), ‖ι0 (algebraMap _ (FractionFieldBoundedSeries η (Fin N)) x)‖ = gaussNorm η x.1 := fun x => by
    rw [← coe_gaussValuationFractionField_algebraMap hG hR x, ← hι0, coe_nnnorm]
  let φ1 : MvPolynomial (Fin N) K →ₐ[k] Ω := ι0.comp (coeFractionFieldAlgHom hR)
  have n1 : ∀ p, ‖φ1 p‖ = gaussNorm η (p : MvPowerSeries (Fin N) K) := fun p => hnE (coeBoundedAlgHom hR p)
  have n2 : ∀ p, ‖evalAlgHom P a p‖ = gaussNorm η (p : MvPowerSeries (Fin N) K) := fun p =>
    (gaussNorm_coe_eq_norm_evalAlgHom hP L hImg hGa p).symm
  have i1 : Function.Injective φ1 := ι0.toRingHom.injective.comp (coeFractionFieldAlgHom_injective hR)
  have i2 : Function.Injective (evalAlgHom P a) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : gaussNorm η (p : MvPowerSeries (Fin N) K) = 0 := by rw [← n2, hp, norm_zero]
    exact MvPolynomial.coe_injective _ _
      (by rw [eq_zero_of_gaussNorm_eq_zero hR (boundedAlgebraicSeriesAlgebra_le_boundedSubalgebra hG hR (coe_mem_boundedAlgebraicSeriesAlgebra hR p)) h0, MvPolynomial.coe_zero])
  let l1 : FractionFieldMvPolynomial K (Fin N) →ₐ[k] Ω := IsFractionRing.liftAlgHom i1
  let l2 : FractionFieldMvPolynomial K (Fin N) →ₐ[k] Ω := IsFractionRing.liftAlgHom i2
  have hl1 : ∀ p, l1 (algebraMap _ _ p) = φ1 p := fun p =>
    IsFractionRing.lift_algebraMap (g := φ1.toRingHom) (K := FractionFieldMvPolynomial K (Fin N)) i1 p
  have hl2 : ∀ p, l2 (algebraMap _ _ p) = evalAlgHom P a p := fun p =>
    IsFractionRing.lift_algebraMap (g := (evalAlgHom P a).toRingHom) (K := FractionFieldMvPolynomial K (Fin N)) i2 p
  have hn : ∀ x, ‖l2 x‖ = ‖l1 x‖ := by
    intro x
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin N) K) x
    rw [map_div₀, map_div₀, hl1, hl1, hl2, hl2, norm_div, norm_div, n1, n1, n2, n2]
  let e := l1.equivFieldRange
  let sg : l1.fieldRange →ₐ[k] Ω := l2.comp e.symm.toAlgHom
  have hsg' : ∀ x, sg (e x) = l2 x := fun x => by
    simp only [sg, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  have hsg : ∀ z : l1.fieldRange, ‖sg z‖ = ‖(z : Ω)‖ := by
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [hsg', hn, AlgHom.equivFieldRange_apply_coe]
  have htr : Algebra.trdeg k l1.fieldRange < Cardinal.aleph0 := by
    rw [← e.trdeg_eq]; exact trdeg_fractionFieldMvPolynomial_lt_alephZero (Fin N)
  obtain ⟨j, hjn, hj⟩ := hBig.ext _ htr sg hsg
  let ι : boundedAlgebraicSeriesAlgebra η (Fin N) →ₐ[k] Ω :=
    ((j : Ω →ₐ[k] Ω).comp ι0).comp (IsScalarTower.toAlgHom k _ (FractionFieldBoundedSeries η (Fin N)))
  have key : ∀ p, ι (coeBoundedAlgHom hR p) = evalAlgHom P a p := by
    intro p
    have h1 : ι0 (algebraMap _ (FractionFieldBoundedSeries η (Fin N)) (coeBoundedAlgHom hR p)) = (e (algebraMap _ _ p) : Ω) := by
      rw [AlgHom.equivFieldRange_apply_coe, hl1]; rfl
    show j (ι0 (algebraMap _ _ (coeBoundedAlgHom hR p))) = _
    rw [h1, hj, hsg', hl2]
  refine ⟨ι, fun f h => ?_, fun i h => ?_, fun F => ?_⟩
  · have : (⟨C f, h⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) = coeBoundedAlgHom hR (MvPolynomial.C f) :=
      Subtype.ext (by rw [coe_coeBoundedAlgHom, MvPolynomial.coe_C])
    rw [this, key, evalAlgHom_apply, MvPolynomial.eval₂_C]; rfl
  · have : (⟨X i, h⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) = coeBoundedAlgHom hR (MvPolynomial.X i) :=
      Subtype.ext (by rw [coe_coeBoundedAlgHom, MvPolynomial.coe_X])
    rw [this, key, evalAlgHom_apply, MvPolynomial.eval₂_X]
  · show ‖j (ι0 (algebraMap _ _ F))‖ = _
    rw [hjn, hnE]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
