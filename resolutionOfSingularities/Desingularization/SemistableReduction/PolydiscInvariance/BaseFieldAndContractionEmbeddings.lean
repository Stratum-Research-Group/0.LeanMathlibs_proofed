import Desingularization.SemistableReduction.PolydiscInvariance.TaylorShiftBounds
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties k) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ]
include hWeightedBoundProperties hR

theorem C_mem_boundedSeries (f : K) : (C f : MvPowerSeries σ K) ∈ boundedSeries hWeightedBoundProperties η hR σ :=
  ⟨_, (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).1 f (by simp [hR])⟩

theorem X_mem_boundedSeries (i : σ) : (X i : MvPowerSeries σ K) ∈ boundedSeries hWeightedBoundProperties η hR σ :=
  ⟨_, (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ => (1 : ℝ)) (fun _ => zero_le_one)).2 i⟩

noncomputable def constBounded : K →+* boundedSeries hWeightedBoundProperties η hR σ :=
  (C : K →+* MvPowerSeries σ K).codRestrict (boundedSeries hWeightedBoundProperties η hR σ).toSubring (C_mem_boundedSeries hWeightedBoundProperties η hR)

theorem coe_constBounded (f : K) : ((constBounded hWeightedBoundProperties η hR f : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) = C f := rfl

noncomputable def contractionBounded (ω : SeriesAlgHom k K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) : K →+* boundedSeries hWeightedBoundProperties η hR σ :=
  (ω : K →+* MvPowerSeries σ K).codRestrict (boundedSeries hWeightedBoundProperties η hR σ).toSubring
    (fun f => ⟨_, hfix f (by simp [hR])⟩)

theorem coe_contractionBounded (ω : SeriesAlgHom k K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) (f : K) :
    ((contractionBounded hWeightedBoundProperties η hR ω hfix f : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) = ω f := rfl

theorem gaussNorm_apply_of_isDeformation (ω : SeriesAlgHom k K σ) (hω : IsDeformation ω) (hfix : IsInvariantUnderUnitPolydisc η ω) (f : K) : Desingularization.SemistableReduction.BallPresentations.gaussNorm η (ω f) = η.v f := by
  apply le_antisymm
  · exact gaussNorm_le_of_isBoundedOnPolydisc hWeightedBoundProperties η hR (hfix f (by simp [hR]))
  · have := le_gaussNorm hWeightedBoundProperties η hR (⟨_, hfix f (by simp [hR])⟩ : ω f ∈ boundedSeries hWeightedBoundProperties η hR σ) 0
    rwa [coeff_zero_eq_constantCoeff_apply, hω f] at this

variable (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ)

noncomputable def baseFieldEmbedding : K →+* A.Ω := (boundedToExtension hWeightedBoundProperties η hR A).comp (constBounded hWeightedBoundProperties η hR)

noncomputable def contractionEmbedding (ω : SeriesAlgHom k K σ) (hfix : IsInvariantUnderUnitPolydisc η ω) : K →+* A.Ω := (boundedToExtension hWeightedBoundProperties η hR A).comp (contractionBounded hWeightedBoundProperties η hR ω hfix)

noncomputable def variableImage (i : σ) : A.Ω := boundedToExtension hWeightedBoundProperties η hR A ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩

theorem valuation_contractionEmbedding (ω : SeriesAlgHom k K σ) (hω : IsDeformation ω) (hfix : IsInvariantUnderUnitPolydisc η ω) (f : K) :
    A.w.v (contractionEmbedding hWeightedBoundProperties η hR A ω hfix f) = η.v f := by
  rw [contractionEmbedding, RingHom.comp_apply, valuation_boundedToExtension, coe_contractionBounded, gaussNorm_apply_of_isDeformation hWeightedBoundProperties η hR ω hω hfix]

theorem baseFieldEmbedding_algebraMap (c : k) : baseFieldEmbedding hWeightedBoundProperties η hR A (algebraMap k K c) = algebraMap k A.Ω c := by
  rw [baseFieldEmbedding, RingHom.comp_apply, boundedToExtension, RingHom.comp_apply]
  have : constBounded hWeightedBoundProperties η hR (algebraMap k K c) = algebraMap k (boundedSeries hWeightedBoundProperties η hR σ) c := by
    apply Subtype.ext
    rw [coe_constBounded, Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]
  rw [this, ← IsScalarTower.algebraMap_apply]
  exact A.ι.commutes c

noncomputable def baseFieldAlgHom : K →ₐ[k] A.Ω := { baseFieldEmbedding hWeightedBoundProperties η hR A with commutes' := baseFieldEmbedding_algebraMap hWeightedBoundProperties η hR A }

noncomputable def baseFieldImage : IntermediateField k A.Ω := (baseFieldAlgHom hWeightedBoundProperties η hR A).fieldRange

noncomputable def baseFieldEquivImage : K ≃+* baseFieldImage hWeightedBoundProperties η hR A :=
  RingEquiv.ofBijective ((baseFieldEmbedding hWeightedBoundProperties η hR A).codRestrict (baseFieldImage hWeightedBoundProperties η hR A).toSubalgebra.toSubring
      (fun f => ⟨f, rfl⟩))
    ⟨fun x y h => (baseFieldEmbedding hWeightedBoundProperties η hR A).injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩

theorem coe_baseFieldEquivImage (f : K) : ((baseFieldEquivImage hWeightedBoundProperties η hR A f : baseFieldImage hWeightedBoundProperties η hR A) : A.Ω) = baseFieldEmbedding hWeightedBoundProperties η hR A f := rfl

theorem algebraicIndependent_boundedToExtension {ι : Type} (x : ι → boundedSeries hWeightedBoundProperties η hR σ)
    (hx : AlgebraicIndependent K (fun i => (x i : MvPowerSeries σ K))) :
    AlgebraicIndependent (baseFieldImage hWeightedBoundProperties η hR A) (fun i => boundedToExtension hWeightedBoundProperties η hR A (x i)) := by
  rw [algebraicIndependent_iff] at hx ⊢
  intro P hP
  set P0 := P.map (baseFieldEquivImage hWeightedBoundProperties η hR A).symm.toRingHom
  have hPEqMap : P = P0.map (baseFieldEquivImage hWeightedBoundProperties η hR A).toRingHom := by
    simp only [P0, MvPolynomial.map_map]
    rw [show (baseFieldEquivImage hWeightedBoundProperties η hR A).toRingHom.comp (baseFieldEquivImage hWeightedBoundProperties η hR A).symm.toRingHom = RingHom.id _ from by
      ext c; simp, MvPolynomial.map_id]
  have h1 : MvPolynomial.aeval (fun i => boundedToExtension hWeightedBoundProperties η hR A (x i)) P =
      boundedToExtension hWeightedBoundProperties η hR A (MvPolynomial.eval₂Hom (constBounded hWeightedBoundProperties η hR) x P0) := by
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, MvPolynomial.aeval_def, hPEqMap, MvPolynomial.eval₂_map]
    rfl
  have h2 : ((MvPolynomial.eval₂Hom (constBounded hWeightedBoundProperties η hR) x P0 : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ K) =
      MvPolynomial.aeval (fun i => (x i : MvPowerSeries σ K)) P0 := by
    rw [← Subalgebra.coe_val, ← RingHom.coe_coe, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom,
      MvPolynomial.aeval_def]
    rfl
  have h3 : MvPolynomial.eval₂Hom (constBounded hWeightedBoundProperties η hR) x P0 = 0 := by
    apply boundedToExtension_injective hWeightedBoundProperties η hR A
    rw [← h1, hP, map_zero]
  have h4 : P0 = 0 := hx P0 (by rw [← h2, h3]; rfl)
  rw [hPEqMap, h4, map_zero]

end
end Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
