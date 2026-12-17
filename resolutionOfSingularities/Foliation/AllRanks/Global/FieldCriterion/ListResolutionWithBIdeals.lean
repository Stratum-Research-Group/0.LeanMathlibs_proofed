import Foliation.AllRanks.Global.FieldCriterion.ListResolutionEmptyExtraList
import Foliation.AllRanks.Global.JoinOfModels.GluingIdealFactorsInvertible
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section gen
variable {k K₀ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K₀] [Algebra k K₀]

theorem isFrameSupportedIdeal_idealListProd {W : Model k K₀} {β : IdealSheaf k K₀} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) :
    ∀ l : List (IdealSheaf k K₀), (∀ I ∈ l, IsFrameSupportedIdeal W β I) → IsFrameSupportedIdeal W β (JoinOfModels.idealListProd l)
  | [], _ => FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ
  | a :: l, h => by
    show IsFrameSupportedIdeal W β (mulIdeal a (JoinOfModels.idealListProd l))
    exact FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (h a (List.mem_cons_self ..)) (isFrameSupportedIdeal_idealListProd hW hβ l fun I hI => h I (List.mem_cons_of_mem _ hI))

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listedStructureSeesIdeals_of_resolutionAlongIdealIsPiece (hβI : JoinOfModels.FrameReducedIdealIsIdeal.{u}) (h4 : ResolutionAlongIdealIsPiece K F X π) (hL2c : EffectiveListIsListedPiece K F X π) :
    ListedStructureSeesIdeals K F X π := by
  intro hS ff Kc W' V La hLS t J hJ hβJ Y' La' hres
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  obtain ⟨hBne, hW'B, hOT, hLP, htube⟩ := hLS
  obtain ⟨-, hVo, hoff⟩ := hOT.1 hBne
  have hPB : IsFrameSupportedIdeal ff.model ff.β (JoinOfModels.idealListProd (List.ofFn J)) := by
    refine isFrameSupportedIdeal_idealListProd ff.isNormalVariety hβ _ ?_
    intro I hI
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hI
    exact hJ i
  obtain ⟨hW'v, hW'm⟩ := Seeing.isFrameBlowupModel_isVariety_modif ff.isNormalVariety hW'B
  have hpI := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_idl ff.isNormalVariety (FrameOfVariety.isOpenIn_self hW'v) hW'm.1 hPB.1
  have hI : IsCoherentIdeal V (pullback ff.model (JoinOfModels.idealListProd (List.ofFn J))) :=
    fun A hA hAV => hpI.1 A hA (hAV.trans hVo.1)
  have hC : IsCosupportedIn V (pullback ff.model (JoinOfModels.idealListProd (List.ofFn J))) (pullback ff.model ff.β) :=
    fun R hR => hpI.2.1 _ hPB.2 R (hVo.1 hR)
  obtain ⟨-, h4r⟩ := h4 hS ff V La _ hLP hI hC
  obtain ⟨-, ⟨a, ha1, ha2, hYa⟩, htY, hinv, -, hLPY, -, -⟩ := h4r Y' La' hres
  subst hYa
  obtain ⟨⟨W'', hW''B, hopen⟩, hiff, -⟩ :=
    (FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W' V hW'B hVo a ha1 ha2).1
  obtain ⟨hW''v, -⟩ := Seeing.isFrameBlowupModel_isVariety_modif ff.isNormalVariety hW''B
  have hOT'' : ff.IsFrameOpenIn W'' (normalizedBlowup V a) := by
    refine ⟨fun _ => ⟨hW''B, hopen, fun R hR hnot => ?_⟩, fun h => absurd h hBne.ne_empty⟩
    have hRV := (hiff R).1 ⟨hR, not_not.1 hnot⟩
    exact hoff R hRV.1 (not_not.2 hRV.2)

  have hJinv : ∀ l, ∀ R ∈ normalizedBlowup V a, ∃ g : K, g ≠ 0 ∧ pullback ff.model (J l) R = spanIn R {g} := by
    intro l R hR
    obtain ⟨g, hg0, hg⟩ := hinv R hR
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_of_mem_nbl hR
    have hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_variety hW''v (hopen.1 hR)
    have hR₀loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R₀ := isLocalSubalgebra_of_mem_variety hW'v (hVo.1 hR₀)
    obtain ⟨J₀, -, hW'eq⟩ := hW'B
    have hR₀n : R₀ ∈ normalizedBlowup ff.model J₀ := by rw [← hW'eq]; exact hVo.1 hR₀
    obtain ⟨R₂, hR₂, hd₂⟩ := exists_dominated_of_mem_nbl hR₀n
    have e1 : pullback V (pullback ff.model (JoinOfModels.idealListProd (List.ofFn J))) R =
        spanIn R (pullback ff.model (JoinOfModels.idealListProd (List.ofFn J)) R₀) := pull_eq_of_dominates hW'v hVo.1 _ hRloc hR₀ hd
    have e2 : pullback ff.model (JoinOfModels.idealListProd (List.ofFn J)) R₀ = spanIn R₀ (JoinOfModels.idealListProd (List.ofFn J) R₂) :=
      pull_eq_of_dominates ff.isNormalVariety subset_rfl _ hR₀loc hR₂ hd₂
    have e3 : pullback ff.model (JoinOfModels.idealListProd (List.ofFn J)) R = spanIn R (JoinOfModels.idealListProd (List.ofFn J) R₂) :=
      pull_eq_of_dominates ff.isNormalVariety subset_rfl _ hRloc hR₂ (LocalGoodness.dominates_trans hd hd₂)
    have hP : pullback ff.model (JoinOfModels.idealListProd (List.ofFn J)) R = spanIn R {g} := by
      rw [e3, ← spanIn_spanIn hd.1, ← e2, ← e1, hg]
    exact JoinOfModels.principal_pull_of_mem_of_principal_pull_idealListProd ff.isNormalVariety hRloc ⟨R₂, hR₂, LocalGoodness.dominates_trans hd hd₂⟩ _ g hg0 hP (J l)
      (List.mem_ofFn.2 ⟨l, rfl⟩)
  have hβinv : ∀ R ∈ normalizedBlowup V a, ∃ g : K, g ≠ 0 ∧ pullback ff.model ff.β R = spanIn R {g} := by
    obtain ⟨l₀, hl₀⟩ := hβJ
    intro R hR
    rw [← hl₀]
    exact hJinv l₀ R hR
  obtain ⟨C₀, hC₀⟩ := hL2c hS ff (normalizedBlowup V a) La' hLPY hβinv
  obtain ⟨-, hEff, hDom, hLPe⟩ := hC₀ C₀ le_rfl
  have htube' : tube ff.model ff.β (normalizedBlowup V a) ∈ nhdsSet Kc := by rw [htY]; exact htube
  exact ⟨W'', hW''B, hopen, ⟨hBne, hW''B, hOT'', hLPY, htube'⟩, htY, fun R hR => exists_dominated_of_mem_nbl hR,
    hJinv, _, hEff, hDom, ⟨hBne, hW''B, hOT'', hLPe, htube'⟩⟩

end Foliation.AllRanks.Global.FieldCriterion
