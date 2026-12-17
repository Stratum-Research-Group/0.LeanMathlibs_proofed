import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNbhdStatements

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Rel

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {s : ℕ} (AX : Fin s → Subalgebra k K)
  (π : IdealSheaf k K)

structure RelativeResolutionSituation where
  model : Model k K
  β : IdealSheaf k K
  isFrame : Statement.RationalCharts.IsFrame (spaceOfAffineCharts AX) π model β
  valuationPoint : SeminormPoint k K
  valuationPoint_mem : valuationPoint ∈ (GradedVarietyWithBoundary.ofVariety model isFrame.2.1 β isFrame.2.2.1).normalizedTubePoints
  chartRing : Subalgebra k K
  isChart_chartRing : IsAffineChart chartRing
  spec_chartRing_subset : spec chartRing ⊆ model
  exists_center_mem_spec : ∃ R₀ ∈ spec chartRing, valuationPoint.HasCenter R₀
  fπ : K
  hfπ : fπ ∈ chartRing
  pull_eq_span_generator : ∀ R ∈ spec chartRing, pullback (spaceOfAffineCharts AX) π R = spanIn R {fπ}
  numRoots : ℕ
  boundaryEquations : Fin numRoots → K
  rootDegree : ℕ
  roots : Fin numRoots → E
  isStronglyVeryGood_roots : IsStronglyVeryGood K F (Statement.mapToExtension K valuationPoint.R) (toEFamily boundaryEquations) roots rootDegree (fπ : E)
  centerIdeal : Ideal (Statement.mapToExtension K chartRing)
  mem_centerIdeal_iff : ∀ a : Statement.mapToExtension K chartRing, a ∈ centerIdeal ↔ ∃ b ∈ nonUnits valuationPoint.R, ((b : K) : E) = a
  unitElements : Finset (Statement.mapToExtension K chartRing)
  unitElements_not_mem : ∀ a ∈ unitElements, a ∉ centerIdeal
  vanishingElements : Finset (Statement.mapToExtension K chartRing)
  vanishingElements_mem : ∀ a ∈ vanishingElements, a ∈ centerIdeal
  positiveValues : Finset ℝ
  positiveValues_spec : ∀ γ ∈ positiveValues, 0 < γ ∧ ∃ N : ℕ, 0 < N ∧ ∃ a ∈ chartRing, ∃ b ∈ chartRing, IsUnitIn valuationPoint.R a ∧ IsUnitIn valuationPoint.R b ∧
    (N : ℝ) * γ = Real.log (valuationPoint.v b) - Real.log (valuationPoint.v a)

variable {K F AX π}

def resolutionDataOfSituation (S : RelativeResolutionSituation K F AX π) {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (n' : Fin S.numRoots → E) (ρ : Statement.mapToExtension K S.chartRing →ₐ[k] Ω) : UniformizationData k Ω E where
  K := K
  F := F
  A := Statement.mapToExtension K S.chartRing
  supportPrime := S.centerIdeal
  numBoundary := S.numRoots
  rootOrder := S.rootDegree
  G := fun i => n' i ^ S.rootDegree
  n := n'
  ρ := ρ
  monomials := S.unitElements
  positiveValues := S.positiveValues
  divisorEquations := S.vanishingElements

variable (K F AX π)

def ExistsValidRelativeResolutionData : Prop :=
  FoliationSetting K F (spaceOfAffineCharts AX) π → Statement.CompleteModels.IsCompleteModel k AX → Statement.CompleteModels.IsSmoothModel k AX →
  (∀ Y ∈ F, ∀ Z ∈ F, ⁅Y, Z⁆ ∈ F) → ∀ nd rk : ℕ, Algebra.trdeg k K = nd → Module.finrank K F = rk →
  ∀ S : RelativeResolutionSituation K F AX π,
    ∃ ups n' : Fin S.numRoots → E, (∀ i, n' i = ups i * S.roots i) ∧
      (∀ i, ups i ^ S.rootDegree ∈ Statement.mapToExtension K S.valuationPoint.R ∧ ups i ^ S.rootDegree ≠ 0 ∧ (ups i ^ S.rootDegree)⁻¹ ∈ Statement.mapToExtension K S.valuationPoint.R) ∧
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (ρ : Statement.mapToExtension K S.chartRing →ₐ[k] Ω),
      (resolutionDataOfSituation S n' ρ).IsValid nd rk ∧ IsLinkedToModel (resolutionDataOfSituation S n' ρ) S.model S.chartRing S.valuationPoint ∧
      IsStronglyVeryGood K F (resolutionDataOfSituation S n' ρ).localRing (resolutionDataOfSituation S n' ρ).G n' S.rootDegree (S.fπ : E)

theorem isFrameBlowupModel_of_gradedVarietyWithBoundary {K₀ : Type u} [Field K₀] [Algebra k K₀] {W W₁ : Model k K₀} {β : IdealSheaf k K₀}
    (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (h : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsModel W₁) : IsFrameBlowupModel W β W₁ := by
  obtain ⟨J, ⟨hJ, -, hc⟩, rfl⟩ := h
  refine ⟨J, ⟨hJ, fun R hR f hf => hc R hR ?_⟩, rfl⟩
  exact Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, hf⟩

def IsRelativeResolutionOutput {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (D : UniformizationData k Ω E) (nd rk : ℕ)
    {s : ℕ} (AX : Fin s → Subalgebra k D.K) (π : IdealSheaf k D.K) (W : Model k D.K) (β : IdealSheaf k D.K)
    (AK : Subalgebra k D.K) (w : SeminormPoint k D.K) (W₁ : Model k D.K) (Mon' : Finset D.A) (Pos' : Finset ℝ)
    (Div' : Finset D.A) (C : RationalChart (D.withLists Mon' Pos' Div')) (y₁ : Subalgebra k D.K) : Prop :=
  IsFrameBlowupModel W β W₁ ∧ D.monomials ⊆ Mon' ∧ D.positiveValues ⊆ Pos' ∧ D.divisorEquations ⊆ Div' ∧
    (D.withLists Mon' Pos' Div').IsValid nd rk ∧ (D.withLists Mon' Pos' Div').StandingConventions ∧
    C.IsOfRationalType ∧ C.IsFreeStronglyGood ∧ y₁ ∈ W₁ ∧ w.HasCenter y₁ ∧

    ((Statement.mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) ∧

    (∀ i, C.kummerRadicands i ∈ D.K) ∧
    (∃ fπ₁ ∈ y₁, pullback (spaceOfAffineCharts AX) π y₁ = spanIn y₁ {fπ₁} ∧
      IsStronglyVeryGood D.K D.F (Statement.mapToExtension D.K y₁) C.kummerRadicands C.kummerRoots C.chartRootOrder (fπ₁ : E)) ∧

    C.FrameIdealInMonomialIdeal W β w ∧

    ∀ h ∈ y₁, ∃ f ∈ AK, ∃ g ∈ AK, g ≠ 0 ∧ h = f / g ∧ C.IsUnitMulMonomial ((g : D.K) : E)

def RelativeResolutionExists : Prop :=
  FoliationSetting K F (spaceOfAffineCharts AX) π → Statement.CompleteModels.IsCompleteModel k AX → Statement.CompleteModels.IsSmoothModel k AX →
  (∀ Y ∈ F, ∀ Z ∈ F, ⁅Y, Z⁆ ∈ F) → ∀ nd rk : ℕ, Algebra.trdeg k K = nd → Module.finrank K F = rk →
  ∀ S : RelativeResolutionSituation K F AX π,
    ∃ ups n' : Fin S.numRoots → E, (∀ i, n' i = ups i * S.roots i) ∧
      (∀ i, ups i ^ S.rootDegree ∈ Statement.mapToExtension K S.valuationPoint.R ∧ ups i ^ S.rootDegree ≠ 0 ∧ (ups i ^ S.rootDegree)⁻¹ ∈ Statement.mapToExtension K S.valuationPoint.R) ∧
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : Algebra k Ω) (ρ : Statement.mapToExtension K S.chartRing →ₐ[k] Ω),
      (resolutionDataOfSituation S n' ρ).IsValid nd rk ∧ IsLinkedToModel (resolutionDataOfSituation S n' ρ) S.model S.chartRing S.valuationPoint ∧
      ∃ (W₁ : Model k K) (Mon' : Finset (Statement.mapToExtension K S.chartRing)) (Pos' : Finset ℝ) (Div' : Finset (Statement.mapToExtension K S.chartRing))
        (C : RationalChart ((resolutionDataOfSituation S n' ρ).withLists Mon' Pos' Div')) (y₁ : Subalgebra k K),
        IsRelativeResolutionOutput (resolutionDataOfSituation S n' ρ) nd rk AX π S.model S.β S.chartRing S.valuationPoint W₁ Mon' Pos' Div' C y₁

def RelativeOutputGivesChangeOfFrame : Prop :=
  FoliationSetting K F (spaceOfAffineCharts AX) π → ∀ (ff : FrameData K F (spaceOfAffineCharts AX) π) (S : RelativeResolutionSituation K F AX π),
    S.model = ff.model → S.β = ff.β → ∀ (IT : Finset (Fin ff.numEquations)), (∀ i, i ∈ IT ↔ ff.equations i ∈ nonUnits S.valuationPoint.R) →
    ∀ hr : S.numRoots = IT.card, (∀ j, S.boundaryEquations j = ff.equations (IT.equivFin.symm (Fin.cast hr j))) →
    (∀ j, S.roots j = ff.roots (IT.equivFin.symm (Fin.cast hr j))) → S.rootDegree = ff.rootDegree →
    ∀ (nd rk : ℕ) (ups n' : Fin S.numRoots → E), (∀ i, n' i = ups i * S.roots i) →
      (∀ i, ups i ^ S.rootDegree ∈ Statement.mapToExtension K S.valuationPoint.R ∧ ups i ^ S.rootDegree ≠ 0 ∧ (ups i ^ S.rootDegree)⁻¹ ∈ Statement.mapToExtension K S.valuationPoint.R) →
    ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (ρ : Statement.mapToExtension K S.chartRing →ₐ[k] Ω),
      (resolutionDataOfSituation S n' ρ).IsValid nd rk → IsLinkedToModel (resolutionDataOfSituation S n' ρ) S.model S.chartRing S.valuationPoint →
    ∀ (W₁ : Model k K) (Mon' : Finset (Statement.mapToExtension K S.chartRing)) (Pos' : Finset ℝ) (Div' : Finset (Statement.mapToExtension K S.chartRing))
      (C : RationalChart ((resolutionDataOfSituation S n' ρ).withLists Mon' Pos' Div')) (y₁ : Subalgebra k K),
      IsRelativeResolutionOutput (resolutionDataOfSituation S n' ρ) nd rk AX π S.model S.β S.chartRing S.valuationPoint W₁ Mon' Pos' Div' C y₁ →
    ∀ (ff₁ : FrameData K F (spaceOfAffineCharts AX) π) (h₁ : ff₁.numEquations = C.r + S.numRoots), ff₁.model = W₁ → ff₁.ξ = y₁ → ff₁.rootDegree = C.chartRootOrder →
      (∀ j, ((ff₁.equations j : K) : E) = C.kummerRadicands (Fin.cast h₁ j)) →

      S.valuationPoint.R ∈ ff.Vξ → ¬ ff.IsOverResidualLocus S.valuationPoint.R → S.valuationPoint.R ∈ ff₁.Vξ → ff₁.ξ ≤ S.valuationPoint.R → IsFrameBlowupModel ff.model ff.β ff₁.model →
      (∀ R ∈ ff₁.Vξ, ¬ ff.IsOverResidualLocus R → R ∈ ff.Vξ) → (∀ R ∈ ff₁.model, ff₁.IsOverResidualLocus R → ff.IsOverResidualLocus R) →
      ∃ cs : FrameChangeData K F (spaceOfAffineCharts AX) π ff ff₁, cs.ξT = S.valuationPoint.R ∧ cs.nonunitIndices = IT ∧ cs.numCoords = C.r ∧ cs.innerRootDegree = C.chartRootOrder

def ExistsValidRelativeResolutionData' : Prop := ExistsValidRelativeResolutionData K F AX π

end Rel

end Foliation.AllRanks.Global.EtaleSpreading
