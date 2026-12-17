import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k]
structure KrullProperty : Prop where
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x : K}, IsPoint R →
    (x ∈ R ↔ ∀ ξ ∈ Desingularization.LogRegularModels.spec R, IsDiscreteValuationRing ξ → x ∈ ξ)
  fin : ∀ {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {f : K}, IsNoetherianRing A → f ∈ A → f ≠ 0 →
    {ξ | ξ ∈ Desingularization.LogRegularModels.spec A ∧ IsDiscreteValuationRing ξ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ f}.Finite
  minimal : ∀ {K : Type u} [Field K] [Algebra k K] {R ξ : Subalgebra k K} {f : K}, IsPoint R → f ∈ R → f ≠ 0 → ξ ∈ Desingularization.LogRegularModels.spec R →
    ¬ Desingularization.LogRegularModels.IsUnitIn ξ f → (IsDiscreteValuationRing ξ ↔ ∀ ξ' ∈ Desingularization.LogRegularModels.spec ξ, ¬ Desingularization.LogRegularModels.IsUnitIn ξ' f → ξ' = ξ)
  ex : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {f : K}, IsPoint R → f ∈ Desingularization.LogRegularModels.nonUnits R → f ≠ 0 →
    ∃ ξ ∈ Desingularization.LogRegularModels.spec R, IsDiscreteValuationRing ξ ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ f
  val : ∀ {K : Type u} [Field K] [Algebra k K] {ξ : Subalgebra k K}, SpansFractionField ξ → IsDiscreteValuationRing ξ → IsValuationSubalgebra ξ
def TubePointsSeparatedByIdealNorms : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} {w w' : Desingularization.LogRegularModels.SeminormPoint k K},
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → w ∈ F.tube V → w' ∈ F.tube V → Desingularization.LogRegularModels.idealNorm F.X F.π w < 1 →
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal V J → Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) → Desingularization.LogRegularModels.idealNorm V J w = Desingularization.LogRegularModels.idealNorm V J w') → w = w'
def IsCompactCentredOnChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K} {A},
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.spec A ⊆ W → @IsCompact _ F.normTopology (F.link ∩ F.tube (Desingularization.LogRegularModels.spec A))
structure TubeTopology : Prop where
  cont : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K} {J}, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    @ContinuousOn _ _ F.normTopology _ (Desingularization.LogRegularModels.idealNorm W J) F.link
  cont_open : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} {J}, F.IsNormalizedBlowupModel W →
    Desingularization.LogRegularModels.IsOpenSubspace V W → Desingularization.LogRegularModels.IsCoherentIdeal V J → @ContinuousOn _ _ F.normTopology _ (Desingularization.LogRegularModels.idealNorm V J) (F.link ∩ F.tube V)
  cont_fun : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W : Desingularization.LogRegularModels.Model k K} {A} {f : K}, F.IsNormalizedBlowupModel W →
    Desingularization.LogRegularModels.IsAffineChart A → Desingularization.LogRegularModels.spec A ⊆ W → f ∈ A → @ContinuousOn _ _ F.normTopology _ (fun w => w.v f) (F.link ∩ F.tube (Desingularization.LogRegularModels.spec A))
  compact : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K}, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W →
    @IsCompact _ F.normTopology (F.link ∩ F.tube V)
  lcompact : ValuationSpaceCompact k
end Desingularization.SemistableReduction.BirationalAlgebra
