import Foliation.Statement.AnyRankReductionOpenCharts
import Foliation.AllRanks.Global.Assembly.StrengthenedHypothesisFree

open AlgebraicGeometry CategoryTheory Topology Foliation.Statement RationalCharts Foliation.Curves.GaloisCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem hasReductionOverWithOpenCharts_of_resolution (hA : FoliationReductionAnyRankOpenCharts.{u}) (hRS : RegularPointIsSmooth.{u})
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
    HasReductionOverWithOpenCharts f F Z hZ := by
  letI := functionFieldAlgebra f
  have hsm : ∀ x : X, x ∉ Z → x ∈ f.smoothLocus := fun x hx => hRS k X f x (hreg x hx)
  obtain ⟨Y, π1, hsmY, hprop, hiso, hdense⟩ := Hironaka.weakResolutionOfSingularitiesCharZero_holds k X f
  haveI := hprop
  haveI := hsmY
  let S := f.smoothLocus
  have hSne : (S : Set X).Nonempty := ⟨genericPoint X, f.genericPoint_mem_smoothLocus_of_perfectField⟩
  haveI : AlgebraicGeometry.IsReduced Y := Hironaka.isReduced_of_smooth' (π1 ≫ f) hsmY
  haveI : AlgebraicGeometry.IsIntegral Y := isIntegral_of_isIso_restrict_of_dense π1 S hiso hSne hdense
  obtain ⟨e, he⟩ := exists_functionFieldEquiv_germ_of_isIso_restrict π1 S hSne hiso
  letI iY := functionFieldAlgebra (π1 ≫ f)
  have hek := functionFieldEquiv_algebraMap_of_germ_compat f π1 e he
  let F' := foliationTransportRingEquiv e hek F
  have hF' : ∀ D ∈ F', ∀ E ∈ F', ⁅D, E⁆ ∈ F' := foliationTransportRingEquiv_lie_mem e hek F hF
  let Z' : Set Y := (⇑π1) ⁻¹' Z
  have hZ' : IsClosed Z' := hZ.preimage π1.continuous
  have hZ'ne : Z' ≠ Set.univ := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Z := by
      by_contra h
      push Not at h
      exact hne (Set.eq_univ_of_forall h)
    obtain ⟨y, hy⟩ := exists_preimage_of_mem_of_isIso_restrict π1 S hiso (hsm x hx)
    intro h
    have hyZ : y ∈ Z' := h ▸ Set.mem_univ y
    exact hx (hy ▸ hyZ)
  have hGG : ∀ y : Y, y ∉ Z' → IsFreeStronglyGoodStalk (π1 ≫ f) F' y := fun y hy =>
    hgood Y π1 hsmY S hiso e he y hy (hsm _ hy)
  obtain ⟨W, π', hprop', hiso', hdense', hch⟩ := hA k Y (π1 ≫ f) F' hF' Z' hZ' hZ'ne hGG
  haveI := hprop'
  let U : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hUS : U ≤ S := fun x hx => hsm x hx
  have hle : π1 ⁻¹ᵁ U ≤ (⟨Z'ᶜ, hZ'.isOpen_compl⟩ : Y.Opens) := fun y hy => hy
  refine ⟨W, π' ≫ π1, inferInstance, ?_, ?_, ?_⟩
  · show IsIso ((π' ≫ π1) ∣_ U)
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' (isIso_restrict_of_le π' hle hiso') (isIso_restrict_of_le π1 hUS hiso)
  · refine hdense'.mono ?_
    intro w hw
    exact hw
  · obtain ⟨ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hoi, hcov, hBc⟩ := hch
    refine ⟨ι, hι, B, i1, i2, i3, G, i4, i5, i6, i7, ee, hee, hoi, hcov, fun i => ?_⟩
    obtain ⟨hsm', hft, hφ, ιK, r, x, hgerm, hbd, hsnc, ha17, hT3, hT5, hFa, hbasis, hsg⟩ := hBc i
    refine ⟨hsm', hft, ?_⟩
    intro φ
    refine ⟨?_, ιK.comp e.toRingHom, r, x, ?_, ?_, hsnc, ha17, hT3, hT5, hFa, ?_, ?_⟩
    · simpa [φ, Category.assoc] using hφ
    · exact functionField_germ_compat_comp π1 _ φ (by simp [φ, Category.assoc]) e he ιK hgerm
    · intro q
      have h1 := hbd q
      simpa [φ, Z', Category.assoc] using h1
    · letI := specFunctionFieldAlgebra (B i)
      letI := specFunctionFieldKAlgebra k (B i)
      rw [logFoliationOnChart_comp_ringEquiv e hek, ← finrank_foliationTransportRingEquiv e hek F]
      exact hbasis
    · letI := specFunctionFieldAlgebra (B i)
      letI := specFunctionFieldKAlgebra k (B i)
      intro p _
      rw [logFoliationOnChart_comp_ringEquiv e hek]
      exact hsg p

theorem foliationReductionAnyRankSingularLocusOpenCharts_of_leaves (hA : FoliationReductionAnyRankOpenCharts.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : SingularLocusIsClosed.{u})
    (hGG : RegularPointIsFreeStronglyGood.{u}) : FoliationReductionAnyRankSingularLocusOpenCharts.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hcl := hCl k X f F
  have hne : Foliation.Statement.singularLocus f F ≠ Set.univ := fun h =>
    Foliation.Statement.genericPoint_notMem_singularLocus f F (h ▸ Set.mem_univ _)
  refine ⟨hcl, hne, ?_⟩
  refine hasReductionOverWithOpenCharts_of_resolution hA hRS k X f F hF _ hcl hne (fun x hx => (not_not.mp hx).1) ?_
  intro Y _ π1 hsm S hS e he y hy hyS
  letI := functionFieldAlgebra (π1 ≫ f)
  haveI := hsm
  exact hGG k Y (π1 ≫ f) _ y (isRegularPointOfFoliation_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F hsm S hS e he y hyS (not_not.mp hy))

theorem foliationReductionAnyRankBadLocusOpenCharts_of_leaves (hA : FoliationReductionAnyRankOpenCharts.{u}) (hRS : RegularPointIsSmooth.{u}) (hCl : BadLocusIsClosed.{u})
    (hFD : FunctionFieldDerivationsFinite.{u}) : FoliationReductionAnyRankBadLocusOpenCharts.{u} := by
  intro k _ _ _ X f _ _ F hF
  letI := functionFieldAlgebra f
  have hcl := hCl k X f F hF
  have hne : Foliation.Statement.badLocus f F ≠ Set.univ := by
    intro h
    have hg : genericPoint X ∈ Foliation.Statement.badLocus f F := h ▸ Set.mem_univ _
    apply hg
    letI := Foliation.Statement.stalkAlgebra f (genericPoint X)
    haveI : Module.Finite X.functionField (Derivation k X.functionField X.functionField) := hFD k X f
    refine ⟨(inferInstance : IsRegularLocalRing X.functionField), ?_, ?_, ?_⟩
    · exact (inferInstance : Module.Free X.functionField (Foliation.Statement.foliationStalk f F (genericPoint X)))
    · exact (inferInstance : Module.Finite X.functionField (Foliation.Statement.foliationStalk f F (genericPoint X)))
    · exact Foliation.Statement.isStronglyGood_of_maximalIdeal_eq_bot (IsLocalRing.maximalIdeal_eq_bot (R := X.functionField)) _
  refine ⟨hcl, hne, ?_⟩
  refine hasReductionOverWithOpenCharts_of_resolution hA hRS k X f F hF _ hcl hne (fun x hx => (not_not.mp hx).1) ?_
  intro Y _ π1 hsm S hS e he y hy hyS
  exact ggStalk_foliationTransport_of_isIso_of_isLocallyGeneratedByNonZeroDivisor_restrict f π1 F S hS e he y hyS (not_not.mp hy).2

end Foliation.AllRanks.Global.Assembly
