import Mathlib
import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements
import Foliation.AllRanks.Global.Assembly.DerivationNotionComparison
import Foliation.AllRanks.Global.DimensionInduction.Statement

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

namespace Foliation.AllRanks.Global.Assembly

def HasCompatibleTopKummerCharts {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) {sX : ℕ} (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K) : Prop :=
  ∃ (s1 : ℕ) (A1 : Fin s1 → Subalgebra k K),
    IsCompleteModel k A1 ∧ IsNormalModel k A1 ∧ ModelDominates k A1 AX ∧ IsIsoOffVanishingLocus π A1 AX ∧
    (∀ R ∈ spaceOfAffineCharts A1, ∃ g : K, g ≠ 0 ∧ pullback (spaceOfAffineCharts AX) π R = spanIn R {g}) ∧
    ∃ (nc : ℕ) (A : Fin nc → Subalgebra k K) (f : Fin nc → K) (L : Fin nc → IntermediateField k E),
      (∀ c, IsGoodKummerChart K F AX π A1 (A c) (f c) (L c)) ∧
      (∀ c c', KummerChartsCompatible K (A c) (L c) (A c') (L c')) ∧
      ∀ R ∈ spaceOfAffineCharts A1, ∃ c, R ∈ spec (A c)

theorem existsCompatibleGoodKummerCharts_iff : ExistsCompatibleGoodKummerCharts.{u} ↔
    ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
      (K : IntermediateField k E), Algebra.IsAlgebraic K E →
    ∀ (F : Submodule K (Derivation k K K)) (sX : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K),
      CompleteSmoothModelHypotheses K F AX π → HasCompatibleTopKummerCharts K F AX π := Iff.rfl

def ExistsCompatibleTopKummerChartsOfRadical : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K),
    CompleteSmoothModelHypotheses K F AX π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) → HasCompatibleTopKummerCharts K F AX π

def FoliationSettingOfRadicalIdeal : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (sX : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K),
    CompleteSmoothModelHypotheses K F AX π → (∀ R ∈ spaceOfAffineCharts AX, radical R (π R) = π R) →
    LocalGoodness.FoliationSetting K F (spaceOfAffineCharts AX) π

def ExistsNormalizedBlowupFrame : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K),
    LocalGoodness.FoliationSetting K F X π →
    ∃ ff : LocalGoodness.FrameData K F X π, ff.model = normalizedBlowup X π ∧ ff.ξ = ⊤ ∧ ff.numEquations = 0 ∧ ff.rootDegree = 1

def ExistsListedPieceInEverySetting : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K), DimensionInduction.ExistsListedPiece K F X π

def NormalizedBlowupModelIsCompleteNormal : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (sX : ℕ)
    (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K),
    IsCompleteModel k AX → IsSmoothModel k AX → IsCoherentIdeal (spaceOfAffineCharts AX) π →
    ∀ W' : Model k K, IsNormalizedBlowupModel (spaceOfAffineCharts AX) π W' →
    ∃ (s1 : ℕ) (A1 : Fin s1 → Subalgebra k K), spaceOfAffineCharts A1 = W' ∧ IsCompleteModel k A1 ∧ IsNormalModel k A1 ∧
      ModelDominates k A1 AX ∧ IsIsoOffVanishingLocus π A1 AX

def TrivializedKummerCoverExists : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (sX : ℕ) (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K),
    LocalGoodness.FoliationSetting K F (spaceOfAffineCharts AX) π →
    ∀ ff : LocalGoodness.FrameData K F (spaceOfAffineCharts AX) π, ff.ξ = ⊤ → ff.numEquations = 0 →
    ∀ (W' : Model k K) (La : LocalGoodness.DivisorList k K), IsNormalizedBlowupModel (spaceOfAffineCharts AX) π W' → ff.IsFrameOpenIn W' W' →
      LocalGoodness.IsListedPiece ff W' La →
    ∀ (s1 : ℕ) (A1 : Fin s1 → Subalgebra k K), spaceOfAffineCharts A1 = W' →
    ∃ (nc : ℕ) (A : Fin nc → Subalgebra k K) (f : Fin nc → K) (h : Fin nc → Fin La.length → K),
      (∀ c, LocalGoodness.IsTrivializedAffine W' La (A c) (h c) ∧
        IsGoodKummerChart K F AX π A1 (A c) (f c) (LocalGoodness.frameKummerField ff La (h c))) ∧
      ∀ R ∈ W', ∃ c, R ∈ spec (A c)

def KummerChartsCompatibleOnList : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K),
    LocalGoodness.FoliationSetting K F X π → ∀ (ff : LocalGoodness.FrameData K F X π) (V : Model k K) (La : LocalGoodness.DivisorList k K),
    LocalGoodness.IsFrameList ff V La →
    ∀ (A : Subalgebra k K) (h : Fin La.length → K) (A' : Subalgebra k K) (h' : Fin La.length → K),
      LocalGoodness.IsTrivializedAffine V La A h → LocalGoodness.IsTrivializedAffine V La A' h' →
      KummerChartsCompatible K A (LocalGoodness.frameKummerField ff La h) A' (LocalGoodness.frameKummerField ff La h')

end Foliation.AllRanks.Global.Assembly
