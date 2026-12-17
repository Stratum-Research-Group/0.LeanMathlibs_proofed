import Foliation.Curves.GaloisCharts.ResolutionAsModelOfField

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem resolutionLocalRingsContainBase : ResolutionLocalRingsContainBase.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF _
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  intro O hO d hd
  obtain ⟨y, rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O).1 hO
  show (d : L) ∈ ((resolutionTopModel R hR.1 k Dd hD hF).stalkSubalgebra y : Set L)
  rw [resolutionTopModel_pt_coe]
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  refine ⟨(ruleResolutionSeq R k Dd hD).top.germToFunctionField ⊤ ((ruleResolutionSeq R k Dd hD).topMap.appTop
    ((Scheme.ΓSpecIso (.of Dd)).inv ⟨d, hd⟩)), ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField
      (X := (ruleResolutionSeq R k Dd hD).top) (U := ⊤) (Set.mem_univ y) _⟩, ?_⟩
  exact functionFieldTopToField_germ R hR.1 k Dd hD hF ⟨d, hd⟩

theorem resolutionLocalRingsSeparated : ResolutionLocalRingsSeparated.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF _
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  intro V hV O₁ h₁ O₂ h₂ d₁ d₂
  obtain ⟨x, rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O₁).1 h₁
  obtain ⟨y, rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O₂).1 h₂
  have e := eq_of_dominated_by_valuationRing k L _ (resolutionTopModel R hR.1 k Dd hD hF) x y (GlobalStep.subalgebraOfValuationSubring V hV)
    (GlobalStep.mem_or_inv_mem_subalgebraOfValuationSubring V hV)
    ((GlobalStep.ringDominates_iff_dominates (S := GlobalStep.subalgebraOfValuationSubring V hV)).1 d₁)
    ((GlobalStep.ringDominates_iff_dominates (S := GlobalStep.subalgebraOfValuationSubring V hV)).1 d₂)
  rw [e]

theorem resolutionLocalRingsRegular : ResolutionLocalRingsRegular.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF _
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  intro O hO
  obtain ⟨x, rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O).1 hO
  have hs : Smooth (resolutionTopModel R hR.1 k Dd hD hF).s := (ruleResolutionSeq_isResolution R k Dd hD hR.1).1
  exact ((stalkRegularIntegrallyClosedIff k L _ (resolutionTopModel R hR.1 k Dd hD hF) x).1).1
    (Hironaka.isRegularLocalRing_stalk_of_smooth' _ hs x)

end Foliation.Curves.GaloisCharts
