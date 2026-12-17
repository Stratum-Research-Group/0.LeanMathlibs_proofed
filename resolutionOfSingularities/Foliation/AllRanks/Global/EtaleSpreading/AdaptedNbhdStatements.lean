import Foliation.AllRanks.Global.LocalGoodness.ListedPieceStatements
namespace Foliation.AllRanks.Global.LocalGoodness.FrameData end Foliation.AllRanks.Global.LocalGoodness.FrameData

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Lemma4

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

structure StrongVGPoint where
  model : Model k K
  isNormalizedBlowupModel : IsNormalizedBlowupModel X π model
  isNormalVariety : IsNormalVariety model
  point : Subalgebra k K
  point_mem : point ∈ model
  numEquations : ℕ
  equations : Fin numEquations → K
  rootDegree : ℕ
  roots : Fin numEquations → E
  fπ : K
  hfπ : pullback X π point = spanIn point {fπ}
  isStronglyVeryGood_roots : IsStronglyVeryGood K F (Statement.mapToExtension K point) (toEFamily equations) roots rootDegree (fπ : E)

variable {K F X π}

def IsAdaptedNbhd (P : StrongVGPoint K F X π) (V : Model k K) : Prop :=
  IsOpenSubspace V P.model ∧ P.point ∈ V ∧ IsAdaptedToKummerRoots K F X π V P.roots P.rootDegree

theorem isAdapted_of_subset {V N : Model k K} {r' : ℕ} {n : Fin r' → E} {m : ℕ} (h : IsAdaptedToKummerRoots K F X π V n m)
    (hN : N ⊆ V) : IsAdaptedToKummerRoots K F X π N n m :=
  ⟨fun R hR => h.1 R (hN hR), fun R hR => h.2.1 R (hN hR), fun R hR => h.2.2.1 R (hN hR),
    fun i R₁ h₁ R₂ h₂ => h.2.2.2 i R₁ (hN h₁) R₂ (hN h₂)⟩

variable (K F X π)

def offZ (W : Model k K) : Model k K := {R | R ∈ W ∧ (1 : K) ∈ pullback X π R}

def AdaptedNbhdExists : Prop :=
  FoliationSetting K F X π → ∀ P : StrongVGPoint K F X π,
    (∃ V, IsAdaptedNbhd P V) ∧ (P.numEquations = 0 → IsAdaptedNbhd P (offZ K X π P.model))

def AdaptedNbhdOfSubset : Prop :=
  ∀ (P : StrongVGPoint K F X π) (V N : Model k K), IsAdaptedNbhd P V → IsOpenSubspace N P.model → P.point ∈ N → N ⊆ V →
    IsAdaptedNbhd P N

theorem adaptedNbhdOfSubset : AdaptedNbhdOfSubset K F X π :=
  fun _ _ _ hV hN hy hNV => ⟨hN, hy, isAdapted_of_subset hV.2.2 hNV⟩

def AdaptedNbhdPointsAreStrongVG : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V → ∀ y' ∈ V,
    (∃ fπ' : K, pullback X π y' = spanIn y' {fπ'}) ∧
      ∀ (r'' : ℕ) (e : Fin r'' ↪ Fin P.numEquations), (∀ i, i ∈ Set.range e ↔ P.equations i ∈ nonUnits y') →
        ∀ fπ' : K, pullback X π y' = spanIn y' {fπ'} →
          IsStronglyVeryGood K F (Statement.mapToExtension K y') (toEFamily (P.equations ∘ e)) (P.roots ∘ e) P.rootDegree (fπ' : E)

def AdaptedNbhdIsPreGood : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V →
    InvariantIdeals.IsPreGood K F (pullback X π) V ∧
    ∀ y' ∈ V, ∃ A : Subalgebra k K, IsAffineChart A ∧ y' ∈ spec A ∧ spec A ⊆ V ∧
      InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (InvariantIdeals.normalizationIn (Statement.mapToExtension K A) (kummerExtension K P.roots P.rootDegree)) (piGens K X π A)

def AdaptedNbhdBoundaryDecomposition : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V →
    (∀ R ∈ V, ((1 : K) ∉ pullback X π R ↔ ∃ i, P.equations i ∈ nonUnits R)) ∧
    ∀ i, (∀ R ∈ V, P.equations i ∈ R) ∧
      ∃ Pi ∈ V, ringKrullDim Pi = 1 ∧ P.point ≤ Pi ∧ ∀ R ∈ V, (P.equations i ∈ nonUnits R ↔ R ≤ Pi)

def GeneratorIsUnitTimesRootMonomial : Prop :=
  FoliationSetting K F X π → ∀ (P : StrongVGPoint K F X π) (V : Model k K), IsAdaptedNbhd P V →
    ∃ a : Fin P.numEquations → ℕ, (∀ i, 0 < a i) ∧ ∀ R ∈ V, ∀ f : K, pullback X π R = spanIn R {f} →
      ∀ M : Ideal (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree), M.IsMaximal →
        ∃ u ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) M, u⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) M ∧
          (f : E) = u * ∏ i, P.roots i ^ a i

def AdaptedNbhdProperties : Prop :=
  AdaptedNbhdExists K F X π ∧ AdaptedNbhdOfSubset K F X π ∧ AdaptedNbhdPointsAreStrongVG K F X π ∧ AdaptedNbhdIsPreGood K F X π ∧ AdaptedNbhdBoundaryDecomposition K F X π ∧
    GeneratorIsUnitTimesRootMonomial K F X π

end Lemma4

section Frame

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

def _root_.Foliation.AllRanks.Global.LocalGoodness.FrameData.toStrongVGPoint (ff : FrameData K F X π) : StrongVGPoint K F X π :=
  ⟨ff.model, ff.isNormalizedBlowupModel, ff.isNormalVariety, ff.ξ, ff.hξ, ff.numEquations, ff.equations, ff.rootDegree, ff.roots, ff.fπ, ff.hfπ, ff.isStronglyVeryGood_atCenter⟩

theorem frame_isAdaptedNbhd (ff : FrameData K F X π) : IsAdaptedNbhd ff.toStrongVGPoint ff.Vξ :=
  ⟨ff.isOpenIn_adaptedNbhd, ff.mem_adaptedNbhd, ff.adapted⟩

variable (K F X π)

def BoundaryLocusIsFrame : Prop :=
  FoliationSetting K F X π → ∀ ff : FrameData K F X π,
    ff.residualLocus ⊆ ff.Y ∧ ff.ξ ∉ ff.residualLocus ∧ (∀ R ∈ ff.residualLocus, (1 : K) ∉ pullback X π R) ∧
    (∀ R ∈ ff.model, (R ∈ ff.residualLocus ↔ (1 : K) ∉ ff.β R)) ∧
    (ff.residualLocus.Nonempty → Statement.RationalCharts.IsFrame X π ff.model ff.β)

def BoundaryEquationsUnitOffZ : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (W' V : Model k K), ff.residualLocus.Nonempty → ff.IsFrameOpenIn W' V →
    ∀ i, ∀ R ∈ V, (1 : K) ∈ pullback X π R → IsUnitIn R (ff.equations i)

def NormalizationEtaleOffZ : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (W' V : Model k K), ff.residualLocus.Nonempty → ff.IsFrameOpenIn W' V →
    ∀ R ∈ V, (1 : K) ∈ pullback X π R → InvariantIdeals.IsEtaleOver (Statement.mapToExtension K R) (kummerNormalization K (Statement.mapToExtension K R) ff.roots ff.rootDegree)

theorem isAdapted_offB (ff : FrameData K F X π) (W' V : Model k K) (hB : ff.residualLocus.Nonempty)
    (hV : ff.IsFrameOpenIn W' V) :
    IsAdaptedToKummerRoots K F X π {R | R ∈ V ∧ ¬ ff.IsOverResidualLocus R} ff.roots ff.rootDegree :=
  isAdapted_of_subset ff.adapted (fun R hR => (hV.1 hB).2.2 R hR.1 hR.2)

def NormalizedBlowupIsOpenInFrameBlowupModel : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (W' V : Model k K) (c₁ : IdealSheaf k K),
    ff.residualLocus.Nonempty → ff.IsFrameOpenIn W' V → IsCoherentIdeal V c₁ → IsCosupportedIn V c₁ (pullback ff.model ff.β) →
    ∃ W'₁ : Model k K, IsFrameBlowupModel ff.model ff.β W'₁ ∧
      (∃ J' : IdealSheaf k K, IsCoherentIdeal W' J' ∧ IsCosupportedIn W' J' (pullback ff.model ff.β) ∧ W'₁ = normalizedBlowup W' J') ∧
      normalizedBlowup V c₁ = {R₁ | R₁ ∈ W'₁ ∧ ∃ R ∈ V, Dominates R₁ R} ∧ IsOpenSubspace (normalizedBlowup V c₁) W'₁ ∧
      {R | R ∈ normalizedBlowup V c₁ ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ V ∧ ¬ ff.IsOverResidualLocus R} ∧
      tube ff.model ff.β (normalizedBlowup V c₁) = tube ff.model ff.β V

def ListedStructureOfNormalizedBlowup : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc : Set (AnalyticFrameLocus ff.model ff.β)) (W' V : Model k K) (La La₁ : DivisorList k K)
    (c₁ : IdealSheaf k K), IsListedStructure ff Kc W' V La → IsCoherentIdeal V c₁ → IsCosupportedIn V c₁ (pullback ff.model ff.β) →
    IsListedPiece ff (normalizedBlowup V c₁) La₁ →
    ∃ W'₁ : Model k K, IsListedStructure ff Kc W'₁ (normalizedBlowup V c₁) La₁

def ListedStructureOfInvariantBlowup : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc : Set (AnalyticFrameLocus ff.model ff.β)) (W' V : Model k K) (La : DivisorList k K)
    (c : IdealSheaf k K), IsListedStructure ff Kc W' V La → IsCoherentIdeal V c → IsCosupportedIn V c (pullback ff.model ff.β) →
    InvariantIdeals.IsInvariantIdeal K F (pullback X π) V c →
    IsListedPiece ff (normalizedBlowup V c) (La.pullback V) ∧
    {R | R ∈ normalizedBlowup V c ∧ ¬ ff.IsOverResidualLocus R} = {R | R ∈ V ∧ ¬ ff.IsOverResidualLocus R} ∧
    tube ff.model ff.β (normalizedBlowup V c) = tube ff.model ff.β V ∧
    ∃ W'₁ : Model k K, IsListedStructure ff Kc W'₁ (normalizedBlowup V c) (La.pullback V)

def ListedStructureOfLargerList : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc : Set (AnalyticFrameLocus ff.model ff.β)) (W' V : Model k K) (La La' : DivisorList k K),
    IsListedStructure ff Kc W' V La → IsFrameList ff V La' → La.LeOn V La' → IsListedStructure ff Kc W' V La'

def ListedStructureOfOpen : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Kc : Set (AnalyticFrameLocus ff.model ff.β)) (W' V V₁ : Model k K) (La : DivisorList k K),
    IsListedStructure ff Kc W' V La → IsOpenSubspace V₁ V → tube ff.model ff.β V₁ ∈ nhdsSet Kc →
    IsListedStructure ff Kc W' V₁ La

end Frame

end Foliation.AllRanks.Global.EtaleSpreading
