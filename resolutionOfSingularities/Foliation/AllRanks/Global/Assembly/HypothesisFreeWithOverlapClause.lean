import Foliation.Statement.AnyRankReductionOverlaps
import Foliation.AllRanks.Global.Assembly.ZariskiChartsHypothesisFree

open AlgebraicGeometry CategoryTheory Topology Foliation.Statement RationalCharts Foliation.Curves.GaloisCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem hasReductionOverWithEtaleOverlaps_of_resolution (hA : FoliationReductionAnyRankEtaleOverlaps.{u}) (hRS : RegularPointIsSmooth.{u})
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
    HasReductionOverWithEtaleOverlaps f F Z hZ := by
  letI := functionFieldAlgebra f

  let S := f.smoothLocus
  have hUS : ∀ x : X, x ∉ Z → x ∈ S := fun x hx => hRS k X f x (hreg x hx)
  obtain ⟨x0, hx0⟩ : ∃ x, x ∉ Z := by
    by_contra h
    exact hne (Set.eq_univ_of_forall fun x => not_not.mp fun hx => h ⟨x, hx⟩)
  have hSne : (S : Set X).Nonempty := ⟨x0, hUS x0 hx0⟩

  obtain ⟨Y, π1, hsmY, hprop, hiso, hdense⟩ := Hironaka.weakResolutionOfSingularitiesCharZero_holds k X f
  haveI := hprop
  haveI : AlgebraicGeometry.IsReduced Y := Hironaka.isReduced_of_smooth' (π1 ≫ f) hsmY
  haveI : AlgebraicGeometry.IsIntegral Y := isIntegral_of_isIso_restrict_of_dense π1 S hiso hSne hdense
  obtain ⟨e, he⟩ := exists_functionFieldEquiv_germ_of_isIso_restrict π1 S hSne hiso
  letI := functionFieldAlgebra (π1 ≫ f)
  have hek := functionFieldEquiv_algebraMap_of_germ_compat f π1 e he
  have hF' := foliationTransportRingEquiv_lie_mem e hek F hF

  have hZ' : IsClosed ((⇑π1) ⁻¹' Z) := hZ.preimage π1.continuous
  have hne' : (⇑π1) ⁻¹' Z ≠ Set.univ := by
    obtain ⟨y0, hy0⟩ := exists_preimage_of_mem_of_isIso_restrict π1 S hiso (hUS x0 hx0)
    intro h
    have hy : y0 ∈ (⇑π1) ⁻¹' Z := h ▸ Set.mem_univ y0
    exact hx0 (hy0 ▸ hy)
  have hGG : ∀ y : Y, y ∉ (⇑π1) ⁻¹' Z → IsFreeStronglyGoodStalk (π1 ≫ f) (foliationTransportRingEquiv e hek F) y :=
    fun y hy => hgood Y π1 hsmY S hiso e he y hy (hUS _ hy)
  haveI : Smooth (π1 ≫ f) := hsmY
  obtain ⟨W, π, hπp, hπiso, hπd, ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hoi, hcov, hov, hch⟩ :=
    hA k Y (π1 ≫ f) (foliationTransportRingEquiv e hek F) hF' _ hZ' hne' hGG
  haveI := hπp
  have hUS' : (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens) ≤ S := fun x hx => hUS x hx
  refine ⟨W, π ≫ π1, inferInstance, ?_, hπd, ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hoi, hcov, hov,
    fun i => ?_⟩
  ·
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hπiso (isIso_restrict_of_le π1 hUS' hiso)
  ·
    obtain ⟨hsm, hft, hφ, ιK, r, x, hgerm, hbd, hsnc, ha17, hT3, hT5, hfa, hbasis, hsg⟩ := hch i
    refine ⟨hsm, hft, ?_⟩
    intro φ
    letI := specFunctionFieldAlgebra (B i)
    letI := specFunctionFieldKAlgebra k (B i)
    refine ⟨?_, ιK.comp e.toRingHom, r, x, ?_, fun q => hbd q, hsnc, ha17, hT3, hT5, hfa, ?_, ?_⟩
    · simpa [φ, Category.assoc] using hφ
    · exact functionField_germ_compat_comp π1 _ φ (by simp [φ, Category.assoc]) e he ιK hgerm
    · rw [logFoliationOnChart_comp_ringEquiv e hek ιK F x, ← finrank_foliationTransportRingEquiv e hek F]
      exact hbasis
    · intro p hp
      rw [logFoliationOnChart_comp_ringEquiv e hek ιK F x]
      exact hsg p

theorem foliationReductionAnyRankSingularLocusEtaleOverlaps_of_leaves (hA : FoliationReductionAnyRankEtaleOverlaps.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : SingularLocusIsClosed.{u})
    (hGG : RegularPointIsFreeStronglyGood.{u}) : FoliationReductionAnyRankSingularLocusEtaleOverlaps.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hS : IsClosed (singularLocus f F) := hCl k X f F
  have hne : singularLocus f F ≠ Set.univ := fun h =>
    genericPoint_notMem_singularLocus f F (h ▸ Set.mem_univ _)
  refine ⟨hS, hne, hasReductionOverWithEtaleOverlaps_of_resolution hA hRS k X f F hF _ hS hne ?_ ?_⟩
  · intro x hx
    exact (not_not.mp hx : IsRegularPointOfFoliation f F x).1
  · intro Y _ π1 hsm S hSiso e he y hy hyS
    exact hGG k Y (π1 ≫ f) _ y (isRegularPointOfFoliation_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F hsm S hSiso e he y hyS (not_not.mp hy))

theorem foliationReductionAnyRankBadLocusEtaleOverlaps_of_leaves (hA : FoliationReductionAnyRankEtaleOverlaps.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : BadLocusIsClosed.{u})
    (hFD : FunctionFieldDerivationsFinite.{u}) : FoliationReductionAnyRankBadLocusEtaleOverlaps.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hB : IsClosed (badLocus f F) := hCl k X f F hF
  have hgen : genericPoint X ∈ (badLocus f F)ᶜ := by
    show ¬ ¬ IsGoodPoint f F (genericPoint X)
    rw [not_not]
    refine ⟨(inferInstance : IsRegularLocalRing X.functionField), ?_⟩
    letI := stalkAlgebra f (genericPoint X)
    haveI hfin : Module.Finite X.functionField (Derivation k X.functionField X.functionField) := hFD k X f
    refine ⟨Module.Free.of_divisionRing _ _, ?_,
      isStronglyGood_of_maximalIdeal_eq_bot IsLocalRing.maximalIdeal_eq_bot _⟩
    exact (inferInstance : Module.Finite X.functionField (foliationStalk f F (genericPoint X)))
  have hne : badLocus f F ≠ Set.univ := fun h => hgen (h ▸ Set.mem_univ _)
  refine ⟨hB, hne, hasReductionOverWithEtaleOverlaps_of_resolution hA hRS k X f F hF _ hB hne ?_ ?_⟩
  · intro x hx
    exact (not_not.mp hx : IsGoodPoint f F x).1
  · intro Y _ π1 hsm S hSiso e he y hy hyS
    exact ggStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F S hSiso e he y hyS (not_not.mp hy).2

end Foliation.AllRanks.Global.Assembly
