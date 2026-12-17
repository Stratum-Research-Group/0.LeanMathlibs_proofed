import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialIdealStability
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStrictlyStable_iff_isStable_and_strictlyStabilizesIdeal (hT : TorusPresentationProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W →
    (IsStrictlyStable c W J ↔ IsStable c W J ∧ ∀ m ∈ c.M, m.StrictlyStabilizesIdeal W J) :=
  isStrictlyStable_iff_forall_families hT hI

theorem isStrictlyStable_integralClosureIdeal_and_radicalIdeal (hT : TorusPresentationProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W → IsStable c W J →
    IsStrictlyStable c W (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) ∧ IsStrictlyStable c W (radicalIdeal J) :=
  isStrictlyStable_integralClosureIdeal_and_radicalIdeal_of_isStable hT hB hV hK hId hI

theorem isStable_and_isStrictlyStable_add_mul_pow (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W I J}, IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → IsEquivariant c W →
    (IsStable c W I → IsStable c W J → IsStable c W (addIdeal I J) ∧ IsStable c W (mulIdeal I J) ∧ ∀ n, IsStable c W (powIdeal I n)) ∧
    (IsStrictlyStable c W I → IsStrictlyStable c W J → IsStrictlyStable c W (addIdeal I J) ∧ IsStrictlyStable c W (mulIdeal I J) ∧ ∀ n, IsStrictlyStable c W (powIdeal I n)) :=
  isStable_and_isStrictlyStable_add_mul_pow_of_isEquivariant hK hId hI

theorem isStable_and_isStrictlyStable_pullback (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hK : PreservationProperties k) (hId : IdealSheafProperties k) (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {W J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety W → F.G.IsCoveredByGradedCharts W → LiesOver W V →
    IsEquivariant c W → (IsStable c V J → IsStable c W (pullback V J)) ∧ (IsStrictlyStable c V J → IsStrictlyStable c W (pullback V J)) :=
  isStable_pullback hB hV hK hId hI

theorem isStrictlyStable_extendFromOpen (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hCh : ChainProperties k) (hCG : ClosureExtensionOfIdeal k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {V' J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsNormalSeparatedVariety V' → IsStrictlyStable c V' J → IsStrictlyStable c V (extendFromOpen V' J) :=
  isStrictlyStable_extendFromOpen_of_isStrictlyStable hB hV hCh hCG

theorem isMember_of_le (hB : SubalgebraSpecProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {R R' p}, IsNormalSeparatedVariety V → R ∈ V → IsLocalSubalgebra R' → R ≤ R' →
    IsMember c R p → IsMember c R' p :=
  isMember_of_le_of_isLocalSubalgebra hB

theorem isStrictlyStable_of_isMonomialIdeal (hV : VarietyProperties k) (hK : PreservationProperties k) (hM : ModelProperties k) (hCh : ChainProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ V₁ J, IsOpenIn V₁ V → IsCoherentIdeal V₁ J → (∀ R ∈ V₁, IsMonomialIdeal (pullback F.X F.π) J R) → IsStrictlyStable c V₁ J :=
  isStrictlyStable_of_isCoherentIdeal_of_isMonomialIdeal hV hK hM hCh

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictStability
