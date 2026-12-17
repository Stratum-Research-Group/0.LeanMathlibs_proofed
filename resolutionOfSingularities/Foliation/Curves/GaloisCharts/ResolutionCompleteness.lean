import Foliation.Curves.GaloisCharts.ResolutionAsModelOfField

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
  [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top] (hF : HasFractionField k Dd)

def toValuationSubringOfLE (V : ValuationSubring L) (hV : (Dd : Set L) ⊆ V) : Dd →+* V :=
  (algebraMap Dd L).codRestrict V (fun d => hV d.2)

theorem resolutionTop_valuation_square_comm (V : ValuationSubring L) (hV : (Dd : Set L) ⊆ V) :
    (Spec.map (SeparatedModels.functionFieldToFieldHom (resolutionTopModel R hR k Dd hD hF)) ≫ (ruleResolutionSeq R k Dd hD).top.fromSpecStalk
      (genericPoint (ruleResolutionSeq R k Dd hD).top)) ≫ (ruleResolutionSeq R k Dd hD).topMap =
    Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ Spec.map (CommRingCat.ofHom (toValuationSubringOfLE k Dd V hV)) := by
  rw [← cancel_mono (Spec (.of Dd)).toSpecΓ, Category.assoc, Category.assoc,
    Scheme.toSpecΓ_naturality, Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom]
  simp only [← Spec.map_comp]
  congr 1
  ext c
  obtain ⟨d, rfl⟩ : ∃ d, (Scheme.ΓSpecIso (CommRingCat.of Dd)).inv.hom d = c :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of Dd)).hom.hom c, by simp⟩
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  have h := functionFieldTopToField_germ R hR k Dd hD hF d
  simp only [SeparatedModels.functionFieldToFieldHom, toValuationSubringOfLE, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Iso.inv_hom_id_apply]
  exact h

theorem exists_resolutionTop_centre_of_valuationSubring (V : ValuationSubring L) (hV : (Dd : Set L) ⊆ V) :
    ∃ x : (ruleResolutionSeq R k Dd hD).top, RingDominates ((resolutionTopModel R hR k Dd hD hF).stalkSubalgebra x : Set L) (V : Set L) := by
  have : UniversallyClosed (ruleResolutionSeq R k Dd hD).topMap := (ruleResolutionSeq_isResolution R k Dd hD hR).2.1.toUniversallyClosed
  have hE : ValuativeCriterion.Existence (ruleResolutionSeq R k Dd hD).topMap := by
    have h1 : @UniversallyClosed _ _ (ruleResolutionSeq R k Dd hD).topMap := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h1
    exact h1.1
  set M := resolutionTopModel R hR k Dd hD hF with hM
  let X := (ruleResolutionSeq R k Dd hD).top
  let sq : ValuativeCommSq (ruleResolutionSeq R k Dd hD).topMap :=
    { R := V, K := L,
      i₁ := Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ X.fromSpecStalk (genericPoint X),
      i₂ := Spec.map (CommRingCat.ofHom (toValuationSubringOfLE k Dd V hV)),
      commSq := ⟨resolutionTop_valuation_square_comm R hR k Dd hD hF V hV⟩ }
  obtain ⟨⟨l, hl, -⟩⟩ := (hE sq).exists_lift
  have hl2 : Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ l =
      Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ X.fromSpecStalk (genericPoint X) := hl
  set x := l (IsLocalRing.closedPoint (CommRingCat.of V)) with hx
  let ψ := Scheme.stalkClosedPointTo l
  have hl' : Spec.map ψ ≫ X.fromSpecStalk x = l := Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  have key : ψ ≫ CommRingCat.ofHom (algebraMap V L) = stalkToFunctionField x ≫ SeparatedModels.functionFieldToFieldHom M := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc, hl', hl2, Spec.map_comp,
      Category.assoc, stalkToFunctionField, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hpt : ∀ t, ((ψ.hom t : V) : L) = SeparatedModels.stalkToField M x t := fun t => congrArg (fun h => h.hom t) key
  refine ⟨x, ?_⟩
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range M x]
  have hVr : (V : Set L) = Set.range V.subtype := Subtype.range_coe.symm
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [← hpt]
    exact (ψ.hom t).2
  · rintro _ ⟨t, rfl⟩
    rw [isNonunitIn_range_of_injective_iff_not_isUnit _ (SeparatedModels.stalkToField_injective M x), ← hpt, hVr]
    rw [show ((ψ.hom t : V) : L) = V.subtype (ψ.hom t) from rfl,
      isNonunitIn_range_of_injective_iff_not_isUnit _ Subtype.val_injective, isUnit_map_iff]

end

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem resolutionLocalRingsComplete : ResolutionLocalRingsComplete.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF _
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  intro V _ hDV
  obtain ⟨x, hx⟩ := exists_resolutionTop_centre_of_valuationSubring R hR.1 k Dd hD hF V hDV
  exact ⟨_, (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF _).2 ⟨x, rfl⟩, hx⟩

end Foliation.Curves.GaloisCharts
