import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.NormalizedBlowupModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.TranscendenceDegreeFunctionField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RelativeResolutionInitialFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.OpenRegularLocus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraRegularity
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.IntegrallyClosedStalksVariety
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.CoherentIdealSheaf
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.InitialFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ValuationCenterOnFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.TwoBlowupsToRegular
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingIntegrallyClosed
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ModelPointLocality
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.UniqueDominatedModelPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.IdealSheafOfIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.PullbackIdealSheaf
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormula
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupValuativeSpace
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartTorusProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.TwoBlowupsRegularSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ExistenceOfBlowupModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ProperNormalModel
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
open Desingularization.SingleBlowup
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def integralClosureSpanPow (A : Subalgebra k K) (S : Set K) (d : ℕ) : Set K :=
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K)

def spanPowMulIntegralClosurePow (O A : Subalgebra k K) (c S : Set K) (s d : ℕ) : Set K :=
  {f | ∃ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), ∃ h ∈ integralClosureSpanPow A S d, f = x * h}
end

variable (k : Type u) [Field k]

def BlowupChartPointIsNormalizedBlowupChartPoint : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O A T : Subalgebra k K) (S c : Set K) (j : K)
  (d s : ℕ), O ≤ A → S.Finite → S ⊆ A → 0 < d → c ⊆ O →
  (∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪ (fun f => f / a ^ d) '' integralClosureSpanPow A S d)) →
  (∀ f ∈ spanPowMulIntegralClosurePow O A c S s d, f ∈ O) →
  (∀ a ∈ S, a ≠ 0 → ∀ T' ∈ spec (normalizedBlowupChart A S a), ∃ g ∈ c, g ≠ 0 ∧ spanIn T' c = spanIn T' {g}) →
  j ∈ spanIn O (spanPowMulIntegralClosurePow O A c S s d) → j ≠ 0 →
  T ∈ spec (Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' spanIn O (spanPowMulIntegralClosurePow O A c S s d))) →
  ∃ a ∈ S, a ≠ 0 ∧ T ∈ spec (normalizedBlowupChart A S a)

def ConductorContainsPow : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O : Subalgebra k K) (c : Set K),
  O.FG → IsFractionSubalgebra O → c.Finite → c ⊆ O →
  (∀ R ∈ spec O, (∃ g ∈ c, IsUnitIn R g) → ∀ z : K, IsIntegral R z → z ∈ R) →
  ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span O c ^ s : Submodule O K) : Set K), ∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization O, x * h ∈ O

def BlowupChartOfLocalRingDescendsToAffine : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O R T : Subalgebra k K) (E : Set K) (j : K),
  R ∈ spec O → E ⊆ O → j ∈ spanIn R E → j ≠ 0 →
  T ∈ spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' spanIn R E)) →
  ∃ j' ∈ spanIn O E, j' ≠ 0 ∧ T ∈ spec (Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j') '' spanIn O E))

def PowMulIntegralClosurePowEqSpanAt : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O A R' : Subalgebra k K) (c S : Set K) (s d : ℕ)
  (I J : IdealSheaf k K), O ≤ A → R' ∈ spec A → c ⊆ O → S ⊆ A →
  I R' = spanIn R' c → J R' = spanIn R' S →
  mulIdeal (powIdeal I s) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (powIdeal J d)) R' = spanIn R' (spanPowMulIntegralClosurePow O A c S s d)

def IdealOfSheafEqSpanSectionsOnAffine : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData) (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) (x : S), x ∈ (U : S.Opens) →
  M.idealOfSheaf I (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) (SectionSubalgebras.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens))))

def IdealOfPushforwardEqSpanOnAffine : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K) (hNF : NormalizationFinite k) (Jb : IdealSheaf k K) (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M hNF).space)
  (hJb : IsCoherentIdeal (NormalizationModels.normalizationModel M hNF).space Jb) (U : S.Opens) (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) (E : Set K),
  E ⊆ SectionSubalgebras.sectionsSubalgebra M U hη → (∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M U hη), ∀ e ∈ E, h * e ∈ E) →
  (∀ x' : NormalizationModels.normalization S, NormalizationModels.normalizationMap S x' ∈ U → Jb ((NormalizationModels.normalizationModel M hNF).stalkSubalgebra x') = spanIn ((NormalizationModels.normalizationModel M hNF).stalkSubalgebra x') E) →
  ∀ x ∈ U, M.idealOfSheaf ((SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M hNF) hV hJb).map (NormalizationModels.normalizationMap S)) (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) E

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
