import Foliation.Statement.AnyRankReductionStabilizers
import Foliation.AllRanks.Global.Assembly.ReductionHypothesisFree

open AlgebraicGeometry CategoryTheory Topology Foliation.Statement RationalCharts Foliation.Curves.GaloisCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem hasReductionOverWithFreeAction_of_resolution (hA : FoliationReductionAnyRankWithFreeAction.{u}) (hRS : RegularPointIsSmooth.{u})
    (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f]
    (F : letI := functionFieldAlgebra f; Submodule X.functionField (Derivation k X.functionField X.functionField))
    (hF : letI := functionFieldAlgebra f; ∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F)
    (Z : Set X) (hZ : IsClosed Z) (hne : Z ≠ Set.univ)
    (hreg : ∀ x : X, x ∉ Z → IsRegularLocalRing (X.presheaf.stalk x))
    (hgood : ∀ (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] (π1 : Y ⟶ X), Smooth (π1 ≫ f) → ∀ (S : X.Opens), IsIso (π1 ∣_ S) →
      ∀ (e : X.functionField ≃+* Y.functionField)
      (he : ∀ (U : X.Opens) [Nonempty U] [Nonempty (π1 ⁻¹ᵁ U)] (s : Γ(X, U)),
        e (X.germToFunctionField U s) = Y.germToFunctionField (π1 ⁻¹ᵁ U) (π1.app U s)),
      ∀ y : Y, π1 y ∉ Z → π1 y ∈ S →
        letI := functionFieldAlgebra f
        letI := functionFieldAlgebra (π1 ≫ f)
        IsFreeStronglyGoodStalk (π1 ≫ f) (foliationTransportRingEquiv e (functionFieldEquiv_algebraMap_of_germ_compat f π1 e he) F) y) :
    HasReductionOverWithFreeAction f F Z hZ := by
  letI := functionFieldAlgebra f

  obtain ⟨Y, π1, hsmY, hprop, hiso, hdense⟩ := Hironaka.weakResolutionOfSingularitiesCharZero_holds k X f
  haveI := hprop
  haveI := hsmY
  let S := f.smoothLocus
  have hSne : (S : Set X).Nonempty := ⟨genericPoint X, f.genericPoint_mem_smoothLocus_of_perfectField⟩
  haveI : AlgebraicGeometry.IsReduced Y := Hironaka.isReduced_of_smooth' (π1 ≫ f) hsmY
  haveI : AlgebraicGeometry.IsIntegral Y := isIntegral_of_isIso_restrict_of_dense π1 S hiso hSne hdense
  obtain ⟨e, he⟩ := exists_functionFieldEquiv_germ_of_isIso_restrict π1 S hSne hiso
  letI := functionFieldAlgebra (π1 ≫ f)
  have hek := functionFieldEquiv_algebraMap_of_germ_compat f π1 e he

  have hF' := foliationTransportRingEquiv_lie_mem e hek F hF
  have hUS : ∀ x : X, x ∉ Z → x ∈ S := fun x hx => hRS k X f x (hreg x hx)
  have hZ' : IsClosed ((⇑π1) ⁻¹' Z) := hZ.preimage π1.continuous
  have hgenX : genericPoint X ∉ Z := fun h =>
    hne (Set.eq_univ_of_univ_subset (((genericPoint_spec X).mem_closed_set_iff hZ).1 h))
  have hmapgen : π1 (genericPoint Y) = genericPoint X := map_genericPoint_of_isIso_restrict π1 S hSne hiso
  have hZ'ne : (⇑π1) ⁻¹' Z ≠ Set.univ := by
    intro h
    have hmem : genericPoint Y ∈ (⇑π1) ⁻¹' Z := h ▸ Set.mem_univ _
    exact hgenX (hmapgen ▸ hmem)
  have hGG' : ∀ y : Y, y ∉ (⇑π1) ⁻¹' Z → IsFreeStronglyGoodStalk (π1 ≫ f) (foliationTransportRingEquiv e hek F) y :=
    fun y hy => hgood Y π1 hsmY S hiso e he y hy (hUS _ hy)

  obtain ⟨W, π', hprop', hiso', hdense', ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hcov, hch⟩ :=
    hA k Y (π1 ≫ f) (foliationTransportRingEquiv e hek F) hF' _ hZ' hZ'ne hGG'
  haveI := hprop'
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hUle : U ≤ S := fun x hx => hUS x hx
  refine ⟨W, π' ≫ π1, inferInstance, ?_, hdense', ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hcov,
    fun i => ?_⟩
  · rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hiso' (isIso_restrict_of_le π1 hUle hiso)
  · obtain ⟨hsm, hft, hφ, ιK, r, x, hgerm, hbd, hsnc, ha17, hT3, hT5, hFa, hbasis, hsg⟩ := hch i
    refine ⟨hsm, hft, ?_⟩
    intro φ
    have hφeq : φ = (Spec.map (CommRingCat.ofHom (FixedPoints.subring (B i) (G i)).subtype) ≫ ee i ≫ π') ≫ π1 := by
      simp [φ, Category.assoc]
    refine ⟨?_, ιK.comp e.toRingHom, r, x, ?_, ?_, hsnc, ha17, hT3, hT5, hFa, ?_, ?_⟩
    · rw [hφeq, Category.assoc]
      exact hφ
    · exact functionField_germ_compat_comp π1 _ φ hφeq e he ιK hgerm
    · intro q
      rw [hφeq]
      exact hbd q
    · letI := specFunctionFieldAlgebra (B i)
      letI := specFunctionFieldKAlgebra k (B i)
      rw [logFoliationOnChart_comp_ringEquiv e hek ιK F x, ← finrank_foliationTransportRingEquiv e hek F]
      exact hbasis
    · letI := specFunctionFieldAlgebra (B i)
      letI := specFunctionFieldKAlgebra k (B i)
      intro p _
      rw [logFoliationOnChart_comp_ringEquiv e hek ιK F x]
      exact hsg p

theorem foliationReductionAnyRankSingularLocusWithFreeAction_of_leaves (hA : FoliationReductionAnyRankWithFreeAction.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : SingularLocusIsClosed.{u})
    (hGG : RegularPointIsFreeStronglyGood.{u}) : FoliationReductionAnyRankSingularLocusWithFreeAction.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hS : IsClosed (singularLocus f F) := hCl k X f F
  have hne : singularLocus f F ≠ Set.univ := fun h =>
    genericPoint_notMem_singularLocus f F (h ▸ Set.mem_univ _)
  refine ⟨hS, hne, hasReductionOverWithFreeAction_of_resolution hA hRS k X f F hF _ hS hne ?_ ?_⟩
  · intro x hx
    exact (not_not.1 hx).1
  · intro Y _ π1 hsm S hiso e he y hy hyS
    haveI := hsm
    exact hGG k Y (π1 ≫ f) _ y (isRegularPointOfFoliation_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F hsm S hiso e he y hyS (not_not.1 hy))

theorem foliationReductionAnyRankBadLocusWithFreeAction_of_leaves (hA : FoliationReductionAnyRankWithFreeAction.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : BadLocusIsClosed.{u})
    (hFD : FunctionFieldDerivationsFinite.{u}) : FoliationReductionAnyRankBadLocusWithFreeAction.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hB : IsClosed (badLocus f F) := hCl k X f F hF
  have hgen : genericPoint X ∉ badLocus f F := by
    refine not_not.2 ⟨(inferInstance : IsRegularLocalRing X.functionField), ?_⟩
    letI := stalkAlgebra f (genericPoint X)
    haveI : Module.Finite X.functionField (Derivation k X.functionField X.functionField) := hFD k X f
    refine ⟨Module.Free.of_divisionRing _ _, inferInstance, ?_⟩
    exact isStronglyGood_of_maximalIdeal_eq_bot IsLocalRing.maximalIdeal_eq_bot _
  have hne : badLocus f F ≠ Set.univ := fun h => hgen (h ▸ Set.mem_univ _)
  refine ⟨hB, hne, hasReductionOverWithFreeAction_of_resolution hA hRS k X f F hF _ hB hne ?_ ?_⟩
  · intro x hx
    exact (not_not.1 hx).1
  · intro Y _ π1 hsm S hiso e he y hy hyS
    exact ggStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F S hiso e he y hyS (not_not.1 hy).2

end Foliation.AllRanks.Global.Assembly
