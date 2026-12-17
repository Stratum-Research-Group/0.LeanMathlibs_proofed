import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]
structure KrullDomainProperty : Prop where
  mem : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {x : K}, IsChartPoint R →
    (x ∈ R ↔ ∀ ξ ∈ spec R, IsDiscreteValuationRing ξ → x ∈ ξ)
  fin : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {f : K}, IsNoetherianRing A → f ∈ A → f ≠ 0 →
    {ξ | ξ ∈ spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f}.Finite
  minimal : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R ξ : Subalgebra k K} {f : K}, IsChartPoint R → f ∈ R → f ≠ 0 → ξ ∈ spec R →
    ¬ IsUnitIn ξ f → (IsDiscreteValuationRing ξ ↔ ∀ ξ' ∈ spec ξ, ¬ IsUnitIn ξ' f → ξ' = ξ)
  ex : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} {f : K}, IsChartPoint R → f ∈ nonUnitsIn R → f ≠ 0 →
    ∃ ξ ∈ spec R, IsDiscreteValuationRing ξ ∧ ¬ IsUnitIn ξ f
  val : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {ξ : Subalgebra k K}, IsFractionField ξ → IsDiscreteValuationRing ξ → IsValuationSubalgebra ξ
def IdealNormsSeparatePoints : Prop := ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {w w' : LocalSeminorm k K},
  F.IsBlowupModel W → IsOpenSubspace V W → w ∈ F.tube V → w' ∈ F.tube V → idealNorm F.X F.π w < 1 →
  (∀ J, IsCoherentIdeal V J → IsCosupportedIn V J (pullback F.X F.π) → idealNorm V J w = idealNorm V J w') → w = w'
def ChartTubeIsCompact : Prop := ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} {A},
  F.IsBlowupModel W → IsNormalAffineChart A → spec A ⊆ W → @IsCompact _ F.topology (F.normSphere ∩ F.tube (spec A))
structure TubeTopologyContinuity : Prop where
  cont : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} {J}, F.IsBlowupModel W → IsCoherentIdeal W J →
    @ContinuousOn _ _ F.topology _ (idealNorm W J) F.normSphere
  cont_open : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {J}, F.IsBlowupModel W →
    IsOpenSubspace V W → IsCoherentIdeal V J → @ContinuousOn _ _ F.topology _ (idealNorm V J) (F.normSphere ∩ F.tube V)
  cont_fun : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W : PointSpace k K} {A} {f : K}, F.IsBlowupModel W →
    IsNormalAffineChart A → spec A ⊆ W → f ∈ A → @ContinuousOn _ _ F.topology _ (fun w => w.v f) (F.normSphere ∩ F.tube (spec A))
  compact : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K}, F.IsBlowupModel W → IsOpenSubspace V W →
    @IsCompact _ F.topology (F.normSphere ∩ F.tube V)
  lcompact : SeminormSpaceCompactTubesClosed k
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
