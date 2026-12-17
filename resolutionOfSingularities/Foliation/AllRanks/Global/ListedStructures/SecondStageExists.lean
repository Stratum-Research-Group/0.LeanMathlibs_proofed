import Foliation.AllRanks.Global.ListedStructures.GluingStatements
import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.FoliationFreePatching.PatchingLemmas
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.ChartsAndPositiveParts

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem secondStageExists_kummerResolutionRel_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece (hβI : FrameReducedIdealIsIdeal.{u}) (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn)
    (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hL3b : ListedPieceRestrictOpen K F X π) :
    SecondStageExists K F X π (kummerResolutionRel K F X π) := by
  intro hS ff G
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨hJ₀, hs₀, he₀⟩ := G.listedStructure₀
  obtain ⟨hW₀v, hW₀m⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW (⟨G.ideal₀, hJ₀, rfl⟩ : IsFrameBlowupModel ff.model ff.β (normalizedBlowup ff.model G.ideal₀))
  have hV₀o : IsOpenSubspace G.V₀ (normalizedBlowup ff.model G.ideal₀) := (hs₀.2.2.1.1 hs₀.1).2.1
  have h2 : (2 : ℚ) ∈ thresholdLevels := by simp [thresholdLevels]
  have hs2 := G.seeψ₀ 2 h2
  have hneg : SeesPresentation ff.model ff.β G.V₀ (G.pψ 2).neg :=
    ⟨⟨hs2.1.1.2.1, hs2.1.1.1, hs2.1.1.2.2⟩, fun R hR => ⟨(hs2.1.2 R hR).2, (hs2.1.2 R hR).1⟩⟩
  have ho1 : IsOpenSubspace G.chiNonneg₀ (normalizedBlowup ff.model G.ideal₀) := GluingBlowupData.isOpenIn_posPart hW hW₀v hW₀m.1 hV₀o G.seeχ₀.1
  have ho2 : IsOpenSubspace (G.psiLe₀ 2) (normalizedBlowup ff.model G.ideal₀) := GluingBlowupData.isOpenIn_posPart hW hW₀v hW₀m.1 hV₀o hneg
  have hV₀'o : IsOpenSubspace G.enlargedV₀ (normalizedBlowup ff.model G.ideal₀) := by
    refine ⟨Set.union_subset ho1.1 ho2.1, fun R hR => ?_⟩
    rcases hR with hR | hR
    · obtain ⟨A, hA, hRA, hAV⟩ := ho1.2 R hR
      exact ⟨A, hA, hRA, hAV.trans Set.subset_union_left⟩
    · obtain ⟨A, hA, hRA, hAV⟩ := ho2.2 R hR
      exact ⟨A, hA, hRA, hAV.trans Set.subset_union_right⟩
  have hsub : G.enlargedV₀ ⊆ G.V₀ := Set.union_subset (GluingBlowupData.posPart_subset _ _ _) (GluingBlowupData.posPart_subset _ _ _)
  have hV₀'V₀ : IsOpenSubspace G.enlargedV₀ G.V₀ := ⟨hsub, fun R hR => hV₀'o.2 R hR⟩
  have hVV : IsOpenSubspace G.enlargedV₀ G.enlargedV₀ := ⟨subset_rfl, fun R hR => hV₀'o.2 R hR⟩
  have hLP : IsListedPiece ff G.enlargedV₀ G.list₀ := hL3b hS ff G.V₀ G.enlargedV₀ G.list₀ hs₀.2.2.2.1 hV₀'V₀
  have hEff : G.list₀.IsEffective G.enlargedV₀ := fun a R hR => he₀ a R (hsub hR)
  refine ⟨hLP, hEff, ?_⟩

  have hpJ1 := (ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hW₀v) hW₀m.1 G.listedStructure₁.1.1
  have hI1 : IsCoherentIdeal G.enlargedV₀ (pullback ff.model G.ideal₁) := fun A hA hAV => hpJ1.1 A hA (hAV.trans hV₀'o.1)
  have hC1 : IsCosupportedIn G.enlargedV₀ (pullback ff.model G.ideal₁) (pullback ff.model ff.β) :=
    fun R hR => hpJ1.2.1 _ G.listedStructure₁.1.2 R (hV₀'o.1 hR)
  obtain ⟨⟨-, -, -, -, M, hM⟩, -⟩ :=
    normalizedBlowupStaysOpenInModel k K ff.model ff.β hW hβ _ G.enlargedV₀ ⟨_, hJ₀, rfl⟩ hV₀'o _ hI1 hC1
  have hN : 0 < (G.pψ 2).N := hs2.1.1.2.2
  have hCpos : 0 < (G.pψ 2).N * (⌈M⌉₊ + 1) := Nat.mul_pos hN (Nat.succ_pos _)
  have hCdvd : (G.pψ 2).N ∣ (G.pψ 2).N * (⌈M⌉₊ + 1) := dvd_mul_right _ _
  have hss : SeesPresentationStrongly ff.model ff.β G.enlargedV₀ (G.pψ 2) (G.pψm 2) :=
    ⟨⟨hs2.1.1, fun R hR => hs2.1.2 R (hsub hR)⟩, ⟨hs2.2.1.1, fun R hR => hs2.2.1.2 R (hsub hR)⟩, hs2.2.2⟩
  obtain ⟨-, hD4⟩ := cutOffIdealsExist k K ff.model ff.β hW hβ _ G.enlargedV₀ ⟨_, hJ₀, rfl⟩ hV₀'o G.ψ 2 (G.pψ 2) (G.pψm 2)
    (G.ψ_N 2 h2) hss (G.ψ_fn 2 h2)
  obtain ⟨⟨hbI, hbC, -⟩, -⟩ := hD4 _ hCpos hCdvd
  have hIa := ((ChartProperties.idealSheafAxioms k).ops hI1 hbI).2.1
  have hCa := ((ChartProperties.idealSheafAxioms k).ops_cos hVV hI1 hbI hC1).2.1
  obtain ⟨⟨CS, hKS, hCP, -⟩, -⟩ := hL4 hS ff G.enlargedV₀ G.list₀ _ hLP hIa hCa
  obtain ⟨Y', La', hres⟩ :=
    FieldCriterion.exists_resolutionAlongIdeal K F X π hRES hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 ff G.enlargedV₀ G.list₀ _ CS hKS hCP
  refine ⟨{ first := G, cutConstant := (G.pψ 2).N * (⌈M⌉₊ + 1), cutConstant_pos := hCpos, dvd_cutConstant := hCdvd, val_le_cutConstant := ?_,
            resolvedPiece := Y', resolvedList := La', isResolution := hres }, rfl⟩
  intro w hw
  have h1 : ⌈M⌉₊ ≤ (G.pψ 2).N * (⌈M⌉₊ + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hN)
  calc negLogIdealNorm G.enlargedV₀ (pullback ff.model G.ideal₁) w.pt ≤ M := hM w hw
    _ ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    _ ≤ (((G.pψ 2).N * (⌈M⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h1

end Foliation.AllRanks.Global.ListedStructures
