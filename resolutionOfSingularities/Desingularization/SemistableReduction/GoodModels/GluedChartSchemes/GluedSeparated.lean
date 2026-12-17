import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.GluedFunctionField

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Opposite
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem specMap_appTop_coe {A C : Subalgebra vk.integer Ks} (h : A ≤ C) (x : A) :
    (((Scheme.ΓSpecIso (CommRingCat.of C)).hom ((specMap h).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x)) : C) : Ks)
      = x := by
  have e : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (specMap h).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of C)).hom =
      CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom := by
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have e2 := ConcreteCategory.congr_hom e x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e2
  rw [e2]
  exact coe_ofHom_inclusion _ _

variable {O : Type u} [CommRing O] (θ : O →+* vk.integer)

def gP (T T' : Idx D) :
    Spec (CommRingCat.of (cmp (Idx.union T T').1)) ⟶ Limits.pullback (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ) :=
  pullback.lift (specMap (compositum_mono (Idx.subset_union_left T T'))) (specMap (compositum_mono (Idx.subset_union_right T T'))) (by
    rw [← Category.assoc, ← Category.assoc, specMap_comp_openChart (homOfLE (Idx.subset_union_left T T')), specMap_comp_openChart (homOfLE (Idx.subset_union_right T T'))])

abbrev wP (T T' : Idx D) : Limits.pullback (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ) ⟶ Limits.pullback (GluedSchemeToSpecBase (D := D) θ) (GluedSchemeToSpecBase (D := D) θ) :=
  pullback.map (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ) (GluedSchemeToSpecBase (D := D) θ) (GluedSchemeToSpecBase (D := D) θ) (ιT T) (ιT T') (𝟙 (Spec (CommRingCat.of O)))
    (Category.comp_id _) (Category.comp_id _)

theorem chartDiagonal_comp_chartProductMap (T T' : Idx D) : gP θ T T' ≫ wP θ T T' = ιT (Idx.union T T') ≫ pullback.diagonal (GluedSchemeToSpecBase (D := D) θ) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id, gP, wP]
    rw [pullback.lift_fst_assoc]
    exact specMap_comp_openChart (homOfLE (Idx.subset_union_left T T'))
  · simp only [Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, gP, wP]
    rw [pullback.lift_snd_assoc]
    exact specMap_comp_openChart (homOfLE (Idx.subset_union_right T T'))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {O : Type u} [CommRing O] (θ : O →+* vk.integer)

open Classical in
theorem Idx.union_subset {T T' S : Idx D} (h1 : T.1 ⊆ S.1) (h2 : T'.1 ⊆ S.1) : (Idx.union T T').1 ⊆ S.1 :=
  Finset.union_subset h1 h2

theorem preimage_range_diagonal_eq_range_chartDiagonal (T T' : Idx D) :
    (wP θ T T') ⁻¹' Set.range (pullback.diagonal (GluedSchemeToSpecBase (D := D) θ)) = Set.range (gP θ T T') := by
  ext z
  constructor
  · rintro ⟨x, hx⟩
    have e1 : pullback.fst (GluedSchemeToSpecBase θ) (GluedSchemeToSpecBase θ) (pullback.diagonal (GluedSchemeToSpecBase θ) x) = x := by
      rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl
    have e2 : pullback.snd (GluedSchemeToSpecBase θ) (GluedSchemeToSpecBase θ) (pullback.diagonal (GluedSchemeToSpecBase θ) x) = x := by
      rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; rfl
    have e3 : pullback.fst (GluedSchemeToSpecBase θ) (GluedSchemeToSpecBase θ) (wP θ T T' z) = ιT T (pullback.fst (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ) z) := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst]; rfl
    have e4 : pullback.snd (GluedSchemeToSpecBase θ) (GluedSchemeToSpecBase θ) (wP θ T T' z) = ιT T' (pullback.snd (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ) z) := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd]; rfl
    rw [hx] at e1 e2
    rw [e3] at e1
    rw [e4] at e2
    obtain ⟨S, fS1, fS2, p, hp1, hp2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (dgm D)).1 (e1.trans e2.symm)
    have hS : (Idx.union T T').1 ⊆ S.1 := Idx.union_subset (subset_of_hom fS1) (subset_of_hom fS2)
    refine ⟨specMap (compositum_mono hS) p, (wP θ T T').isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, chartDiagonal_comp_chartProductMap, Scheme.Hom.comp_apply, ← hx]
    congr 1
    rw [← e1, ← hp1]
    change (specMap (compositum_mono hS) ≫ ιT (Idx.union T T')) p = (specMap (compositum_mono (subset_of_hom fS1)) ≫ ιT T) p
    rw [specMap_comp_openChart (homOfLE hS), specMap_comp_openChart fS1]
  · rintro ⟨q, rfl⟩
    exact ⟨ιT _ q, by rw [← Scheme.Hom.comp_apply, ← chartDiagonal_comp_chartProductMap]; rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {O : Type u} [CommRing O] (θ : O →+* vk.integer)

def pullbackSectionsToCompositum (T T' : Idx D) : Γ(Limits.pullback (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ), ⊤) →+* cmp (Idx.union T T').1 :=
  ((gP θ T T').appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (cmp (Idx.union T T').1))).hom).hom

theorem pullbackSectionsToCompositum_fst (T T' : Idx D) (x : cmp T.1) :
    (pullbackSectionsToCompositum θ T T' ((pullback.fst (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (cmp T.1))).inv x)) : Ks) = x := by
  have e : (pullback.fst (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ≫ (gP θ T T').appTop =
      (specMap (compositum_mono (Idx.subset_union_left T T'))).appTop := by
    rw [← Scheme.Hom.comp_appTop]
    congr 1
    exact pullback.lift_fst _ _ _
  have e' : (Scheme.ΓSpecIso (CommRingCat.of (cmp T.1))).inv ≫ (pullback.fst (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ≫
      (gP θ T T').appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (cmp (Idx.union T T').1))).hom =
      CommRingCat.ofHom (Subalgebra.inclusion (compositum_mono (Idx.subset_union_left T T'))).toRingHom := by
    rw [reassoc_of% e, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have h2 := ConcreteCategory.congr_hom e' x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
  change ((Scheme.ΓSpecIso (CommRingCat.of (cmp (Idx.union T T').1))).hom ((gP θ T T').appTop
    ((pullback.fst (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (cmp T.1))).inv x))) : Ks) = x
  rw [h2]
  exact coe_ofHom_inclusion _ _

theorem pullbackSectionsToCompositum_snd (T T' : Idx D) (x : cmp T'.1) :
    (pullbackSectionsToCompositum θ T T' ((pullback.snd (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (cmp T'.1))).inv x)) : Ks) = x := by
  have e : (pullback.snd (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ≫ (gP θ T T').appTop =
      (specMap (compositum_mono (Idx.subset_union_right T T'))).appTop := by
    rw [← Scheme.Hom.comp_appTop]
    congr 1
    exact pullback.lift_snd _ _ _
  have e' : (Scheme.ΓSpecIso (CommRingCat.of (cmp T'.1))).inv ≫ (pullback.snd (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ≫
      (gP θ T T').appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (cmp (Idx.union T T').1))).hom =
      CommRingCat.ofHom (Subalgebra.inclusion (compositum_mono (Idx.subset_union_right T T'))).toRingHom := by
    rw [reassoc_of% e, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have h2 := ConcreteCategory.congr_hom e' x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
  change ((Scheme.ΓSpecIso (CommRingCat.of (cmp (Idx.union T T').1))).hom ((gP θ T T').appTop
    ((pullback.snd (ιT T ≫ GluedSchemeToSpecBase θ) (ιT T' ≫ GluedSchemeToSpecBase θ)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (cmp T'.1))).inv x))) : Ks) = x
  rw [h2]
  exact coe_ofHom_inclusion _ _

theorem pullbackSectionsToCompositum_surjective (T T' : Idx D) : Function.Surjective (pullbackSectionsToCompositum θ T T') := by
  let S : Subalgebra vk.integer Ks :=
    { carrier := {x | ∃ a, (pullbackSectionsToCompositum θ T T' a : Ks) = x}
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by rw [map_mul]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [map_add]; rfl⟩
      algebraMap_mem' := fun c => by
        obtain ⟨y, hy⟩ := (⟨algebraMap vk.integer (cmp T.1) c, rfl⟩ : ∃ y : cmp T.1, y = algebraMap vk.integer (cmp T.1) c)
        exact ⟨_, (pullbackSectionsToCompositum_fst θ T T' y).trans (by rw [hy]; rfl)⟩ }
  have hle : cmp (Idx.union T T').1 ≤ S := compositum_le fun A hA => by
    rcases Idx.mem_or_mem_of_mem_union hA with hA | hA
    · intro x hx; exact ⟨_, pullbackSectionsToCompositum_fst θ T T' ⟨x, le_compositum hA hx⟩⟩
    · intro x hx; exact ⟨_, pullbackSectionsToCompositum_snd θ T T' ⟨x, le_compositum hA hx⟩⟩
  intro z
  obtain ⟨a, ha⟩ := hle z.2
  exact ⟨a, Subtype.ext ha⟩

theorem isClosedImmersion_chartDiagonal (T T' : Idx D) : IsClosedImmersion (gP θ T T') := by
  apply IsClosedImmersion.of_surjective_of_isAffine
  intro y
  obtain ⟨a, ha⟩ := pullbackSectionsToCompositum_surjective θ T T' ((Scheme.ΓSpecIso _).hom y)
  refine ⟨a, ?_⟩
  have : (Scheme.ΓSpecIso _).hom ((gP θ T T').appTop a) = (Scheme.ΓSpecIso _).hom y := ha
  exact ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (cmp (Idx.union T T').1))).hom).1 this)

theorem isClosed_preimage_range_diagonal (T T' : Idx D) :
    IsClosed ((wP θ T T') ⁻¹' Set.range (pullback.diagonal (GluedSchemeToSpecBase (D := D) θ))) := by
  rw [preimage_range_diagonal_eq_range_chartDiagonal]
  exact (isClosedImmersion_chartDiagonal θ T T').isClosedEmbedding.isClosed_range

theorem isSeparated_toSpecBase : IsSeparated (GluedSchemeToSpecBase (D := D) θ) := by
  constructor
  let 𝒰 := Scheme.IsLocallyDirected.openCover (dgm D)
  apply IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 (GluedSchemeToSpecBase θ) (GluedSchemeToSpecBase θ))
  intro ij
  show IsClosedImmersion (pullback.snd (pullback.diagonal (GluedSchemeToSpecBase θ)) _)
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Pullback.range_snd]
  obtain ⟨T, T'⟩ := ij
  exact isClosed_preimage_range_diagonal θ T T'

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end
