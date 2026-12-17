import Foliation.Curves.GaloisCharts.ResolutionLocalRingsClauses
import Foliation.Curves.GaloisCharts.FunctionFieldOfBirationalMap
import Foliation.Curves.GaloisCharts.ZariskiModelOfProperSchemeComplete

open AlgebraicGeometry CategoryTheory

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

section
variable (R : Hironaka.ResolutionRule.{u}) (k : Type u) [Field k] [CharZero k] {L : Type u} [Field L] [Algebra k L]
  (Dd : Subalgebra k L) (hD : Dd.FG)

noncomputable def ruleResolutionSeq : Hironaka.BlowupSeq (Spec (.of Dd)) :=
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  R k (Spec (.of Dd)) (specStructureMap k Dd)

theorem ruleResolutionSeq_isResolution (hR : Hironaka.IsResolutionRule R) :
    haveI := locallyOfFiniteType_specStructureMap k Dd hD
    Smooth ((ruleResolutionSeq R k Dd hD).topMap ≫ specStructureMap k Dd) ∧ IsProper (ruleResolutionSeq R k Dd hD).topMap ∧
      IsIso ((ruleResolutionSeq R k Dd hD).topMap ∣_ (specStructureMap k Dd).smoothLocus) ∧
      Dense ((ruleResolutionSeq R k Dd hD).topMap.base ⁻¹' ((specStructureMap k Dd).smoothLocus : Set (Spec (.of Dd)))) := by
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  have h := hR k (Spec (.of Dd)) (specStructureMap k Dd)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem ruleResolutionSeq_smoothLocus_nonempty :
    haveI := locallyOfFiniteType_specStructureMap k Dd hD
    ((specStructureMap k Dd).smoothLocus : Set (Spec (.of Dd))).Nonempty := by
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  exact ⟨_, (specStructureMap k Dd).genericPoint_mem_smoothLocus_of_perfectField⟩

theorem ruleResolutionSeq_isIntegral_top (hR : Hironaka.IsResolutionRule R) : AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top := by
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  obtain ⟨hsm, hpr, hiso, hd⟩ := ruleResolutionSeq_isResolution R k Dd hD hR
  have : AlgebraicGeometry.IsReduced (ruleResolutionSeq R k Dd hD).top := Hironaka.isReduced_of_smooth' _ hsm
  exact isIntegral_of_isIso_restrict_of_dense _ _ hiso (ruleResolutionSeq_smoothLocus_nonempty k Dd hD) hd

end

section
variable (R : Hironaka.ResolutionRule.{u}) (k : Type u) [Field k] [CharZero k] {L : Type u} [Field L] [Algebra k L]
  (Dd : Subalgebra k L) (hD : Dd.FG)

noncomputable def globalSectionsSpecEquiv' : Γ(Spec (.of Dd), ⊤) ≃+* Dd :=
  (Scheme.ΓSpecIso (.of Dd)).commRingCatIsoToRingEquiv

theorem isFractionRing_of_hasFractionField' (hF : HasFractionField k Dd) : IsFractionRing Dd L := by
  have hinj : Function.Injective (algebraMap Dd L) := Subtype.val_injective
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · intro ⟨d, hd⟩
    refine IsUnit.mk0 _ ?_
    intro h0
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hd) (hinj (by rw [h0, map_zero]))
  · intro z
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF z
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
    · intro h; exact hb0 (congrArg Subtype.val h)
    · show a / b * b = a
      rw [div_mul_cancel₀ _ hb0]
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

noncomputable def functionFieldSpecEquiv' (hF : HasFractionField k Dd) : (Spec (.of Dd)).functionField ≃+* L :=
  haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of Dd)) ⊤ (isAffineOpen_top _)
  haveI := isFractionRing_of_hasFractionField' k Dd hF
  IsFractionRing.ringEquivOfRingEquiv (globalSectionsSpecEquiv' k Dd)

theorem functionFieldSpecEquiv_germ' (hF : HasFractionField k Dd) (d : Dd) :
    haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    functionFieldSpecEquiv' k Dd hF ((Spec (.of Dd)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of Dd)).inv d)) = (d : L) := by
  haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of Dd)) ⊤ (isAffineOpen_top _)
  haveI := isFractionRing_of_hasFractionField' k Dd hF
  have := IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := (Spec (.of Dd)).functionField) (L := L)
    (globalSectionsSpecEquiv' k Dd) ((Scheme.ΓSpecIso (.of Dd)).inv d)
  refine this.trans ?_
  show ((globalSectionsSpecEquiv' k Dd ((Scheme.ΓSpecIso (.of Dd)).inv d) : Dd) : L) = d
  congr 1
  change (Scheme.ΓSpecIso (.of Dd)).hom ((Scheme.ΓSpecIso (.of Dd)).inv d) = d
  simp

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
  [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top]

noncomputable def functionFieldSpecEquivTop : (Spec (.of Dd)).functionField ≃+* (ruleResolutionSeq R k Dd hD).top.functionField :=
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  (exists_functionFieldEquiv_germ_of_isIso_restrict (ruleResolutionSeq R k Dd hD).topMap _ (ruleResolutionSeq_smoothLocus_nonempty k Dd hD) (ruleResolutionSeq_isResolution R k Dd hD hR).2.2.1).choose

theorem functionFieldSpecEquivTop_germ (s : Γ(Spec (.of Dd), ⊤)) :
      haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    functionFieldSpecEquivTop R hR k Dd hD ((Spec (.of Dd)).germToFunctionField ⊤ s) =
      (ruleResolutionSeq R k Dd hD).top.germToFunctionField ⊤ ((ruleResolutionSeq R k Dd hD).topMap.appTop s) := by
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty ((ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (⊤ : (Spec (.of Dd)).Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  exact (exists_functionFieldEquiv_germ_of_isIso_restrict (ruleResolutionSeq R k Dd hD).topMap _ (ruleResolutionSeq_smoothLocus_nonempty k Dd hD)
    (ruleResolutionSeq_isResolution R k Dd hD hR).2.2.1).choose_spec ⊤ s

noncomputable def functionFieldTopToField (hF : HasFractionField k Dd) : (ruleResolutionSeq R k Dd hD).top.functionField →+* L :=
  (functionFieldSpecEquiv' k Dd hF).toRingHom.comp (functionFieldSpecEquivTop R hR k Dd hD).symm.toRingHom

theorem functionFieldTopToField_germ (hF : HasFractionField k Dd) (d : Dd) :
      haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    functionFieldTopToField R hR k Dd hD hF ((ruleResolutionSeq R k Dd hD).top.germToFunctionField ⊤
                           ((ruleResolutionSeq R k Dd hD).topMap.appTop ((Scheme.ΓSpecIso (.of Dd)).inv d))) = (d : L) := by
  haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  rw [← functionFieldSpecEquivTop_germ]
  show functionFieldSpecEquiv' k Dd hF ((functionFieldSpecEquivTop R hR k Dd hD).symm (functionFieldSpecEquivTop R hR k Dd hD _)) = _
  rw [RingEquiv.symm_apply_apply]
  exact functionFieldSpecEquiv_germ' k Dd hF d

theorem functionFieldTopToField_unique (hF : HasFractionField k Dd) (e' : (ruleResolutionSeq R k Dd hD).top.functionField →+* L)
    (he' : haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
      ∀ d : Dd, e' ((ruleResolutionSeq R k Dd hD).top.germToFunctionField ⊤
        ((ruleResolutionSeq R k Dd hD).topMap.appTop ((Scheme.ΓSpecIso (.of Dd)).inv d))) = (d : L)) :
    e' = functionFieldTopToField R hR k Dd hD hF := by
  haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of Dd)) ⊤ (isAffineOpen_top _)
  have h : e'.comp (functionFieldSpecEquivTop R hR k Dd hD).toRingHom = (functionFieldTopToField R hR k Dd hD hF).comp (functionFieldSpecEquivTop R hR k Dd hD).toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(Spec (.of Dd), ⊤))
    ext s
    obtain ⟨d, rfl⟩ : ∃ d, (Scheme.ΓSpecIso (.of Dd)).inv d = s :=
      ⟨(Scheme.ΓSpecIso (.of Dd)).hom s, by simp⟩
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 := functionFieldSpecEquivTop_germ R hR k Dd hD ((Scheme.ΓSpecIso (.of Dd)).inv d)
    change e' (functionFieldSpecEquivTop R hR k Dd hD ((Spec (.of Dd)).germToFunctionField ⊤ _)) =
      functionFieldTopToField R hR k Dd hD hF (functionFieldSpecEquivTop R hR k Dd hD ((Spec (.of Dd)).germToFunctionField ⊤ _))
    rw [h1, he', functionFieldTopToField_germ]
  ext x
  have := congrArg (fun g => g ((functionFieldSpecEquivTop R hR k Dd hD).symm x)) h
  simpa using this

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
  [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top] (hF : HasFractionField k Dd)

theorem specStructureMap_appTop_algebraMap (c : k) :
    (specStructureMap k Dd).appTop ((Scheme.ΓSpecIso (.of k)).inv c) =
      (Scheme.ΓSpecIso (.of Dd)).inv (algebraMap k Dd c) := by
  have := congrArg (fun g => g.hom c) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k Dd)))
  exact this.symm

noncomputable def resolutionTopModel : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel (ruleResolutionSeq R k Dd hD).top k L where
  s := (ruleResolutionSeq R k Dd hD).topMap ≫ specStructureMap k Dd
  ft := by
    haveI := locallyOfFiniteType_specStructureMap k Dd hD
    have := (ruleResolutionSeq_isResolution R k Dd hD hR).2.1
    infer_instance
  qc := by
    haveI := locallyOfFiniteType_specStructureMap k Dd hD
    have := (ruleResolutionSeq_isResolution R k Dd hD hR).2.1
    infer_instance
  sep := by
    haveI := locallyOfFiniteType_specStructureMap k Dd hD
    have := (ruleResolutionSeq_isResolution R k Dd hD hR).2.1
    infer_instance
  φ := functionFieldTopToField R hR k Dd hD hF
  bij := ((functionFieldSpecEquivTop R hR k Dd hD).symm.trans (functionFieldSpecEquiv' k Dd hF)).bijective
  kcomp := by
    intro c
    haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    have h := functionFieldTopToField_germ R hR k Dd hD hF (algebraMap k Dd c)
    rw [← specStructureMap_appTop_algebraMap] at h
    exact h

theorem resolutionTopModel_structMap : (resolutionTopModel R hR k Dd hD hF).s = (ruleResolutionSeq R k Dd hD).topMap ≫ specStructureMap k Dd := rfl

theorem resolutionTopModel_fieldMap : (resolutionTopModel R hR k Dd hD hF).φ = functionFieldTopToField R hR k Dd hD hF := rfl

theorem resolutionTopModel_pt_coe (y : (ruleResolutionSeq R k Dd hD).top) :
    ((resolutionTopModel R hR k Dd hD hF).stalkSubalgebra y : Set L) = functionFieldTopToField R hR k Dd hD hF '' stalkImage y := by
  rw [Desingularization.SemistableReduction.SchemeModels.SeparatedModels.coe_stalkSubalgebra_eq_range, stalkImage, ← Set.range_comp]
  rfl

theorem mem_resolutionLocalRings_iff (O : Subalgebra k L) :
    O ∈ resolutionLocalRings R k Dd hD ↔ ∃ y, O = (resolutionTopModel R hR k Dd hD hF).stalkSubalgebra y := by
  unfold resolutionLocalRings
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, e, he, y, hy⟩
    have := functionFieldTopToField_unique R hR k Dd hD hF e he
    subst this
    exact ⟨y, SetLike.coe_injective (hy.trans (resolutionTopModel_pt_coe R hR k Dd hD hF y).symm)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨‹IsIntegral (ruleResolutionSeq R k Dd hD).top›, functionFieldTopToField R hR k Dd hD hF, functionFieldTopToField_germ R hR k Dd hD hF, y, resolutionTopModel_pt_coe R hR k Dd hD hF y⟩

end

end Foliation.Curves.GaloisCharts
