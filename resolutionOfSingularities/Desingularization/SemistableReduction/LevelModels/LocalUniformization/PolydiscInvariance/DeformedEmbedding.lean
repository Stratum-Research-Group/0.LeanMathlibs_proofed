import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedTaylorMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ]
include hWeightedBoundProperties hR

theorem C_mem_boundedSeries (f : K) : (C f : MvPowerSeries σ K) ∈ boundedSeries hWeightedBoundProperties η hR σ :=
  ⟨_, (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 f (by simp [hR])⟩

theorem X_mem_boundedSeries (i : σ) : (X i : MvPowerSeries σ K) ∈ boundedSeries hWeightedBoundProperties η hR σ :=
  ⟨_, (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).2 i⟩

noncomputable def constRingHom : K →+* boundedSeries hWeightedBoundProperties η hR σ :=
  (C : K →+* MvPowerSeries σ K).codRestrict (boundedSeries hWeightedBoundProperties η hR σ).toSubring (C_mem_boundedSeries hWeightedBoundProperties η hR)

theorem coe_constRingHom (f : K) : ((constRingHom hWeightedBoundProperties η hR f : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) = C f := rfl

noncomputable def deformationToBoundedSeries (ω : PowerSeriesHom vk K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) : K →+* boundedSeries hWeightedBoundProperties η hR σ :=
  (ω : K →+* MvPowerSeries σ K).codRestrict (boundedSeries hWeightedBoundProperties η hR σ).toSubring
    (fun f => ⟨_, hfix f (by simp [hR])⟩)

theorem coe_deformationToBoundedSeries (ω : PowerSeriesHom vk K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) (f : K) :
    ((deformationToBoundedSeries hWeightedBoundProperties η hR ω hfix f : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) = ω f := rfl

theorem gaussNorm_apply_of_isDeformationMap (ω : PowerSeriesHom vk K σ) (hω : IsDeformationMap ω) (hfix : IsInvariantUnderUnitPolydisc η ω) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (ω f) = η.v f := by
  apply le_antisymm
  · exact gaussNorm_le_of_isBoundedOnPolydisc hWeightedBoundProperties η hR (hfix f (by simp [hR]))
  · have := le_gaussNorm hWeightedBoundProperties η hR (⟨_, hfix f (by simp [hR])⟩ : ω f ∈ boundedSeries hWeightedBoundProperties η hR σ) 0
    rwa [coeff_zero_eq_constantCoeff_apply, hω f] at this

variable (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ)

noncomputable def baseEmbedding : K →+* A.Ω := (boundedToAmbient hWeightedBoundProperties η hR A).comp (constRingHom hWeightedBoundProperties η hR)

noncomputable def deformedEmbedding (ω : PowerSeriesHom vk K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) : K →+* A.Ω := (boundedToAmbient hWeightedBoundProperties η hR A).comp (deformationToBoundedSeries hWeightedBoundProperties η hR ω hfix)

noncomputable def variableImage (i : σ) : A.Ω := boundedToAmbient hWeightedBoundProperties η hR A ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩

theorem valuation_deformedEmbedding (ω : PowerSeriesHom vk K σ) (hω : IsDeformationMap ω) (hfix : IsInvariantUnderUnitPolydisc η ω) (f : K) :
    A.w.v (deformedEmbedding hWeightedBoundProperties η hR A ω hfix f) = η.v f := by
  rw [deformedEmbedding, RingHom.comp_apply, valuation_boundedToAmbient, coe_deformationToBoundedSeries, gaussNorm_apply_of_isDeformationMap hWeightedBoundProperties η hR ω hω hfix]

theorem baseEmbedding_algebraMap (c : k) : baseEmbedding hWeightedBoundProperties η hR A (algebraMap k K c) = algebraMap k A.Ω c := by
  rw [baseEmbedding, RingHom.comp_apply, boundedToAmbient, RingHom.comp_apply]
  have : constRingHom hWeightedBoundProperties η hR (algebraMap k K c) = algebraMap k (boundedSeries hWeightedBoundProperties η hR σ) c := by
    apply Subtype.ext
    rw [coe_constRingHom, coe_algebraMap_boundedSeries]
  rw [this, ← IsScalarTower.algebraMap_apply]
  exact A.ι.commutes c

noncomputable def baseEmbeddingAlgHom : K →ₐ[k] A.Ω := { baseEmbedding hWeightedBoundProperties η hR A with commutes' := baseEmbedding_algebraMap hWeightedBoundProperties η hR A }

noncomputable def imageBaseField : IntermediateField k A.Ω := (baseEmbeddingAlgHom hWeightedBoundProperties η hR A).fieldRange

noncomputable def equivImageBaseField : K ≃+* imageBaseField hWeightedBoundProperties η hR A :=
  RingEquiv.ofBijective ((baseEmbedding hWeightedBoundProperties η hR A).codRestrict (imageBaseField hWeightedBoundProperties η hR A).toSubalgebra.toSubring
      (fun f => ⟨f, rfl⟩))
    ⟨fun x y h => (baseEmbedding hWeightedBoundProperties η hR A).injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩

theorem algebraicIndependent_boundedToAmbient {ι : Type} (x : ι → boundedSeries hWeightedBoundProperties η hR σ)
    (hx : AlgebraicIndependent K (fun i => (x i : MvPowerSeries σ K))) :
    AlgebraicIndependent (imageBaseField hWeightedBoundProperties η hR A) (fun i => boundedToAmbient hWeightedBoundProperties η hR A (x i)) := by
  rw [algebraicIndependent_iff] at hx ⊢
  intro P hP
  set P0 := P.map (equivImageBaseField hWeightedBoundProperties η hR A).symm.toRingHom
  have hPEqMap : P = P0.map (equivImageBaseField hWeightedBoundProperties η hR A).toRingHom := by
    simp only [P0, MvPolynomial.map_map]
    rw [show (equivImageBaseField hWeightedBoundProperties η hR A).toRingHom.comp (equivImageBaseField hWeightedBoundProperties η hR A).symm.toRingHom = RingHom.id _ from by
      ext c; simp, MvPolynomial.map_id]
  have h1 : MvPolynomial.aeval (fun i => boundedToAmbient hWeightedBoundProperties η hR A (x i)) P =
      boundedToAmbient hWeightedBoundProperties η hR A (MvPolynomial.eval₂Hom (constRingHom hWeightedBoundProperties η hR) x P0) := by
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, MvPolynomial.aeval_def, hPEqMap, MvPolynomial.eval₂_map]
    rfl
  have h2 : ((MvPolynomial.eval₂Hom (constRingHom hWeightedBoundProperties η hR) x P0 : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) =
      MvPolynomial.aeval (fun i => (x i : MvPowerSeries σ K)) P0 := by
    rw [← Subalgebra.coe_val, ← RingHom.coe_coe, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom,
      MvPolynomial.aeval_def]
    rfl
  have h3 : MvPolynomial.eval₂Hom (constRingHom hWeightedBoundProperties η hR) x P0 = 0 := by
    apply boundedToAmbient_injective hWeightedBoundProperties η hR A
    rw [← h1, hP, map_zero]
  have h4 : P0 = 0 := hx P0 (by rw [← h2, h3]; rfl)
  rw [hPEqMap, h4, map_zero]

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
