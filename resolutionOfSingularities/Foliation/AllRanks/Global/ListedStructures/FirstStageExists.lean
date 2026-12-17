import Foliation.AllRanks.Global.ListedStructures.GluingStatements
import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.FoliationFreePatching.PatchingLemmas
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice
import Foliation.Curves.GlobalStep.BoundaryValuationSpaceCompact
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Classical

universe u

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isFrameSupportedIdeal_idealListProd {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) :
    ∀ l : List (IdealSheaf k K), (∀ I ∈ l, IsFrameSupportedIdeal W β I) → IsFrameSupportedIdeal W β (idealListProd l)
  | [], _ => FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ
  | a :: l, h => by
    show IsFrameSupportedIdeal W β (mulIdeal a (idealListProd l))
    exact FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (h a (List.mem_cons_self ..)) (isFrameSupportedIdeal_idealListProd hW hβ l fun I hI => h I (List.mem_cons_of_mem _ hI))

theorem isFrameSupportedIdeal_self {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) : IsFrameSupportedIdeal W β β := by
  refine ⟨hβ, fun R hR f hf => ⟨((ChartProperties.idealSheafAxioms k).at_pt (FrameOfVariety.isOpenIn_self hW) hβ hR).1 hf, 1, ?_⟩⟩
  simpa [spanIn] using (Submodule.subset_span hf : f ∈ Submodule.span R (β R))

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem firstStageExists_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece_listedStructureSeesIdeals (hβI : FrameReducedIdealIsIdeal.{u}) (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn)
    (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hL5 : FieldCriterion.ListedStructureSeesIdeals K F X π) : FirstStageExists K F X π := by
  intro hS ff Kc₀ Kc₁ J₀ J₁ V₀ V₁ La₀ La₁ hK₀ hK₁ hJ₀ hs₀ hJ₁ hs₁
  have : IsAlgClosed k := hS.1
  have : CharZero k := hS.2.1
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  have st : ∀ {Kc : Set (AnalyticFrameLocus ff.model ff.β)} {J : IdealSheaf k K} {V : Model k K} {La : DivisorList k K}, IsFrameSupportedIdeal ff.model ff.β J →
      IsListedStructure ff Kc (normalizedBlowup ff.model J) V La → IsStructureNear ff.model ff.β Kc (normalizedBlowup ff.model J) V :=
    fun hJ hs => ⟨⟨_, hJ, rfl⟩, (hs.2.2.1.1 hs.1).2.1, hs.2.2.2.2⟩
  obtain ⟨ψ, hψ, χ, hχ, hneg, hbig, hmc, hms, hpos, hsub⟩ :=
    separatingFunctionsExist k K ff.model ff.β hW hβ Kc₀ Kc₁ hK₀ hK₁ _ V₀ _ V₁ (st hJ₀ hs₀) (st hJ₁ hs₁)
  have hψq : ∀ q : ℚ, ∃ p : IdealQuotientPresentation k K, p.IsFrameSupported ff.model ff.β ∧ (fun w => ψ w - (q : ℝ)) = p.toFun ff.model ff.β := by
    intro q
    exact (FrameOfVariety.mem_rationalIdealFunctions_iff hW hβ _).1 (Submodule.sub_mem _ hψ (FrameOfVariety.const_mem_rationalIdealFunctions hW hβ q))
  choose pψ hpψB hpψfn using hψq
  obtain ⟨pχ, hpχB, hpχfn⟩ := (FrameOfVariety.mem_rationalIdealFunctions_iff hW hβ χ).1 hχ
  let l : List (IdealQuotientPresentation k K) := pχ :: thresholdLevels.toList.map pψ
  let JL : List (IdealSheaf k K) := ff.β :: oneIdeal :: l.flatMap (fun p => [p.J₁, p.J₂, addIdeal p.J₁ p.J₂])
  have hlB : ∀ p ∈ l, p.IsFrameSupported ff.model ff.β := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hpχB
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      exact hpψB q
  have memJ : ∀ p ∈ l, p.J₁ ∈ JL ∧ p.J₂ ∈ JL ∧ addIdeal p.J₁ p.J₂ ∈ JL := by
    intro p hp
    refine ⟨?_, ?_, ?_⟩ <;>
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))
  have hJLB : ∀ I ∈ JL, IsFrameSupportedIdeal ff.model ff.β I := by
    intro I hI
    rcases List.mem_cons.1 hI with rfl | hI
    · exact isFrameSupportedIdeal_self hW hβ
    rcases List.mem_cons.1 hI with rfl | hI
    · exact FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ
    obtain ⟨p, hp, hIp⟩ := List.mem_flatMap.1 hI
    have hB := hlB p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIp
    rcases hIp with rfl | rfl | rfl
    · exact hB.1
    · exact hB.2.1
    · exact FrameOfVariety.isFrameSupportedIdeal_addIdeal hW hB.1 hB.2.1
  have repl : ∀ (Kc : Set (AnalyticFrameLocus ff.model ff.β)) (J : IdealSheaf k K) (V : Model k K) (La : DivisorList k K),
      IsFrameSupportedIdeal ff.model ff.β J → IsListedStructure ff Kc (normalizedBlowup ff.model J) V La →
      ∃ (J' : IdealSheaf k K) (V' : Model k K) (La' : DivisorList k K), IsFrameSupportedIdeal ff.model ff.β J' ∧
        IsListedStructure ff Kc (normalizedBlowup ff.model J') V' La' ∧ La'.IsEffective V' ∧
        tube ff.model ff.β V' = tube ff.model ff.β V ∧
        ∀ I ∈ JL, ∀ R ∈ V', ∃ g : K, g ≠ 0 ∧ pullback ff.model I R = spanIn R {g} := by
    intro Kc J V La hJ hs
    have hP : IsFrameSupportedIdeal ff.model ff.β (idealListProd (List.ofFn JL.get)) := by
      refine isFrameSupportedIdeal_idealListProd hW hβ _ ?_
      intro I hI
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hI
      exact hJLB _ (List.get_mem _ _)
    obtain ⟨hWJv, hWJm⟩ := Seeing.isFrameBlowupModel_isVariety_modif hW (⟨J, hJ, rfl⟩ : IsFrameBlowupModel ff.model ff.β (normalizedBlowup ff.model J))
    have hVsub : V ⊆ normalizedBlowup ff.model J := (hs.2.2.1.1 hs.1).2.1.1
    have hpI := (ChartProperties.idealSheafAxioms k).pull_idl hW (FrameOfVariety.isOpenIn_self hWJv) hWJm.1 hP.1
    have hI : IsCoherentIdeal V (pullback ff.model (idealListProd (List.ofFn JL.get))) :=
      fun A hA hAV => hpI.1 A hA (hAV.trans hVsub)
    have hC : IsCosupportedIn V (pullback ff.model (idealListProd (List.ofFn JL.get))) (pullback ff.model ff.β) :=
      fun R hR => hpI.2.1 _ hP.2 R (hVsub hR)
    obtain ⟨⟨CS, hKS, hCP, -⟩, -⟩ := hL4 hS ff V La _ hs.2.2.2.1 hI hC
    obtain ⟨Y', La', hres⟩ := FieldCriterion.exists_resolutionAlongIdeal K F X π hRES hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 ff V La _ CS hKS hCP
    obtain ⟨W'', hW''B, -, -, hYt, -, hYJ, Lae, hLae, -, hsY⟩ := hL5 hS ff Kc _ V La hs JL.length JL.get
      (fun i => hJLB _ (List.get_mem _ _)) ⟨⟨0, by simp [JL]⟩, rfl⟩ Y' La' hres
    obtain ⟨J', hJ', rfl⟩ := hW''B
    refine ⟨J', Y', Lae, hJ', hsY, hLae, hYt, ?_⟩
    intro I hI R hR
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hI
    exact hYJ i R hR
  have pr : ∀ (V' : Model k K), (∀ I ∈ JL, ∀ R ∈ V', ∃ g : K, g ≠ 0 ∧ pullback ff.model I R = spanIn R {g}) →
      ∀ I ∈ JL, ∀ R ∈ V', IsPrincipalAt (pullback ff.model I) R := fun V' hV' I hI R hR => by
    obtain ⟨g, -, hg⟩ := hV' I hI R hR
    exact ⟨g, hg⟩
  have seeS : ∀ (V' : Model k K), (∀ I ∈ JL, ∀ R ∈ V', ∃ g : K, g ≠ 0 ∧ pullback ff.model I R = spanIn R {g}) →
      ∀ p ∈ l, SeesPresentationStrongly ff.model ff.β V' p p.minZero := by
    intro V' hV' p hp
    have hB := hlB p hp
    obtain ⟨m1, m2, m3⟩ := memJ p hp
    refine ⟨⟨hB, fun R hR => ⟨pr V' hV' _ m1 R hR, pr V' hV' _ m2 R hR⟩⟩,
      ⟨⟨FrameOfVariety.isFrameSupportedIdeal_addIdeal hW hB.1 hB.2.1, hB.2.1, hB.2.2⟩, fun R hR => ⟨pr V' hV' _ m3 R hR, pr V' hV' _ m2 R hR⟩⟩, ?_⟩
    exact minZero_fn hW hβ hB
  have seeB : ∀ (V' : Model k K), (∀ I ∈ JL, ∀ R ∈ V', ∃ g : K, g ≠ 0 ∧ pullback ff.model I R = spanIn R {g}) →
      SeesPresentation ff.model ff.β V' (frameIdealPresentation ff.β) := by
    intro V' hV'
    refine ⟨⟨isFrameSupportedIdeal_self hW hβ, FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ, Nat.one_pos⟩, fun R hR => ⟨pr V' hV' _ ?_ R hR, pr V' hV' _ ?_ R hR⟩⟩
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨J₀', V₀', La₀', hJ₀', hs₀', he₀, ht₀, hp₀⟩ := repl Kc₀ J₀ V₀ La₀ hJ₀ hs₀
  obtain ⟨J₁', V₁', La₁', hJ₁', hs₁', he₁, ht₁, hp₁⟩ := repl Kc₁ J₁ V₁ La₁ hJ₁ hs₁
  have hI₀ : interiorTube ff.model ff.β V₀' = interiorTube ff.model ff.β V₀ := by unfold interiorTube; rw [ht₀]
  have hI₁ : interiorTube ff.model ff.β V₁' = interiorTube ff.model ff.β V₁ := by unfold interiorTube; rw [ht₁]
  have hχl : pχ ∈ l := List.mem_cons_self ..
  have hψl : ∀ q ∈ thresholdLevels, pψ q ∈ l := fun q hq =>
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  let G : FirstGluingStage ff :=
    { set₀ := Kc₀, set₁ := Kc₁, ideal₀ := J₀', ideal₁ := J₁', V₀ := V₀', V₁ := V₁', list₀ := La₀', list₁ := La₁', ψ := ψ,
      χ := χ, pχ := pχ, pχm := pχ.minZero, pψ := pψ, pψm := fun q => (pψ q).minZero, isCompact_set₀ := hK₀, isCompact_set₁ := hK₁,
      listedStructure₀ := ⟨hJ₀', hs₀', he₀⟩, listedStructure₁ := ⟨hJ₁', hs₁', he₁⟩, ψ_QQ := hψ, χ_QQ := hχ,
      ψ_neg := by rw [hI₁]; exact hneg,
      ψ_big := by rw [hI₀]; exact hbig,
      isCompact_middle := hmc,
      middle_subset_interiors := by rw [hI₀, hI₁]; exact hms,
      χ_pos := hpos,
      χ_sub := by rw [hI₀, hI₁]; exact hsub,
      χ_fn := hpχfn.symm, χ_N := rfl,
      ψ_fn := fun q _ => (hpψfn q).symm, ψ_N := fun q _ => rfl,
      seeβ₀ := seeB V₀' hp₀, seeβ₁ := seeB V₁' hp₁,
      seeχ₀ := seeS V₀' hp₀ pχ hχl, seeχ₁ := seeS V₁' hp₁ pχ hχl,
      seeψ₀ := fun q hq => seeS V₀' hp₀ (pψ q) (hψl q hq),
      seeψ₁ := fun q hq => seeS V₁' hp₁ (pψ q) (hψl q hq) }
  exact ⟨G, rfl, rfl, ht₀, ht₁⟩

end Foliation.AllRanks.Global.ListedStructures
