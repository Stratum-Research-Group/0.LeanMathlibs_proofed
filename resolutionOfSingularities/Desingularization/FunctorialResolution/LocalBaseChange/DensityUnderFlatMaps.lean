import Desingularization.FunctorialResolution.NormalizedBlowupsUnderSmoothBaseChange
import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Desingularization.FunctorialResolution.NormalizationExistence.SectionsOfNormalization
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.LocalBaseChange

theorem mem_of_dense_open_of_generic {T : Scheme.{u}} [IsLocallyNoetherian T] {η : T} (hη : ∀ h : T, h ⤳ η → h = η)
    {D : Set T} (hD : IsOpen D) (hd : Dense D) : η ∈ D := by
  obtain ⟨U, hU, hηU, -⟩ := exists_isAffineOpen_mem_and_subset (x := η) (U := ⊤) trivial
  have : IsNoetherianRing Γ(T, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  let η₀ : U := ⟨η, hηU⟩
  have hcomp : closure {η₀} ∈ irreducibleComponents U := by
    refine ⟨isIrreducible_singleton.closure, fun t ht hsub => ?_⟩
    obtain ⟨ξ, hξ⟩ := (quasiSober_iff U).mp inferInstance ht.closure isClosed_closure
    have h₁ : ξ ⤳ η₀ := hξ.specializes (subset_closure (hsub (subset_closure rfl)))
    have h₂ : ξ = η₀ := Subtype.ext (hη _ (h₁.map continuous_subtype_val))
    have h₃ : t ⊆ closure t := subset_closure
    rw [← isGenericPoint_def.mp hξ, h₂] at h₃
    exact h₃
  obtain ⟨o, ho, hne, hsub⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hcomp
  have ho' : IsOpen (Subtype.val '' o : Set T) := U.isOpen.isOpenMap_subtype_val o ho
  obtain ⟨_, ⟨y, hyo, rfl⟩, hyD⟩ := hd.inter_open_nonempty _ ho' (hne.image _)
  have hy : η₀ ⤳ y := specializes_iff_mem_closure.mpr (hsub hyo)
  exact (hy.map continuous_subtype_val).mem_open hD hyD

theorem dense_preimage_of_flat {T T' : Scheme.{u}} [IsLocallyNoetherian T] (g : T' ⟶ T) [Flat g] {D : Set T}
    (hD : IsOpen D) (hd : Dense D) : Dense (g ⁻¹' D) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x', hx'⟩
  obtain ⟨t, ht, hsub, hmax⟩ :=
    exists_preirreducible _ (isIrreducible_singleton (x := g x')).closure.isPreirreducible
  have htirr : IsIrreducible t := ⟨⟨g x', hsub (subset_closure rfl)⟩, ht⟩
  have htcl : IsClosed t := by
    rw [← hmax (closure t) ht.closure subset_closure]
    exact isClosed_closure
  obtain ⟨η, hη⟩ := (quasiSober_iff T).mp inferInstance htirr htcl
  have hηt := isGenericPoint_def.mp hη
  have hgen : ∀ h : T, h ⤳ η → h = η := by
    intro h hh
    have h₁ : t ⊆ closure {h} := hηt ▸ specializes_iff_closure_subset.mp hh
    have h₂ := hmax _ isIrreducible_singleton.closure.isPreirreducible h₁
    have h₃ : η ⤳ h := by
      rw [specializes_iff_mem_closure, hηt, ← h₂]
      exact subset_closure rfl
    exact (hh.antisymm h₃).eq
  have hηD := mem_of_dense_open_of_generic hgen hD hd
  have hηx : η ⤳ g x' := hη.specializes (hsub (subset_closure rfl))
  obtain ⟨η', hη'x, hgη'⟩ := Flat.generalizingMap g hηx
  refine ⟨η', hη'x.mem_open hV hx', ?_⟩
  show g η' ∈ D
  rw [hgη']
  exact hηD

theorem isNowhereDense_preimage_of_flat {T T' : Scheme.{u}} [IsLocallyNoetherian T] (g : T' ⟶ T) [Flat g]
    {Z : Set T} (hZ : IsClosed Z) (hn : IsNowhereDense Z) : IsNowhereDense (g ⁻¹' Z) := by
  rw [IsClosed.isNowhereDense_iff (hZ.preimage g.continuous), interior_eq_empty_iff_dense_compl]
  rw [hZ.isNowhereDense_iff, interior_eq_empty_iff_dense_compl] at hn
  exact dense_preimage_of_flat g hZ.isOpen_compl hn

theorem flat_isPreimmersion_of_isPullback_stalk {X T T' : Scheme.{u}} {x : X} {q : T ⟶ X} {g : T' ⟶ T}
    {h : T' ⟶ Spec (X.presheaf.stalk x)} (hp : IsPullback g h q (X.fromSpecStalk x)) :
    Flat g ∧ IsPreimmersion g := by
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) hp.flip inferInstance,
    MorphismProperty.of_isPullback (P := @IsPreimmersion) hp.flip inferInstance⟩

theorem isIso_restrict_of_isPullback {P W B' B : Scheme.{u}} {ν' : P ⟶ B'} {A : P ⟶ W} {C : B' ⟶ B} {ν : W ⟶ B}
    (hsq : IsPullback ν' A C ν) (U : B.Opens) [IsIso (ν ∣_ U)] : IsIso (ν' ∣_ (C ⁻¹ᵁ U)) := by
  have big := (isPullback_morphismRestrict ν' (C ⁻¹ᵁ U)).paste_vert hsq
  have r := isPullback_morphismRestrict ν U
  have w : ((ν' ∣_ (C ⁻¹ᵁ U)) ≫ (C ∣_ U)) ≫ U.ι = ((ν' ⁻¹ᵁ (C ⁻¹ᵁ U)).ι ≫ A) ≫ ν := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, hsq.w, Category.assoc]
  have sq : IsPullback (ν' ∣_ (C ⁻¹ᵁ U)) (r.lift _ _ w) (C ∣_ U) (ν ∣_ U) := by
    refine IsPullback.of_bot ?_ (r.lift_fst _ _ w).symm r
    rw [r.lift_snd, morphismRestrict_ι]
    exact big
  exact sq.isIso_fst_of_isIso

theorem dense_preimage_of_isPullback {P W B' B : Scheme.{u}} {ν' : P ⟶ B'} {A : P ⟶ W} {C : B' ⟶ B} {ν : W ⟶ B}
    [IsLocallyNoetherian W] [Flat A] (hsq : IsPullback ν' A C ν) (U : B.Opens)
    (hUW : Dense ((ν ⁻¹ᵁ U : W.Opens) : Set W)) :
    Dense ((ν' ⁻¹ᵁ (C ⁻¹ᵁ U) : P.Opens) : Set P) := by
  have h : ν' ⁻¹ᵁ (C ⁻¹ᵁ U) = A ⁻¹ᵁ (ν ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hsq.w, Scheme.Hom.comp_preimage]
  rw [h]
  exact dense_preimage_of_flat A (ν ⁻¹ᵁ U).isOpen hUW

end Desingularization.FunctorialResolution.LocalBaseChange
