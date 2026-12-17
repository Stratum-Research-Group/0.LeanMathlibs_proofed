import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.TowerProperties
import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.LocalKernelBound
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial Topology

universe u

namespace Desingularization.FunctorialResolution.LocalizedKernels

lemma flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  have hU' : IsAffineOpen U := hU
  rw [← hU'.fromSpecStalk_eq_fromSpecStalk hxU]
  show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU'.fromSpec)
  have h₁ : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    let := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU'.isLocalization_stalk ⟨x, hxU⟩
    exact Flat.SpecMap_iff.mpr (IsLocalization.flat _ (hU'.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  infer_instance

lemma ker_pullbackSnd_comp_mono {W L Y : Scheme.{u}} (g : W ⟶ L) (ι : L ⟶ Y) [Mono ι] :
    Scheme.Hom.ker (pullback.snd (g ≫ ι) ι) = Scheme.Hom.ker g := by
  have h : pullback.snd (g ≫ ι) ι = pullback.fst (g ≫ ι) ι ≫ g := by
    rw [← cancel_mono ι, Category.assoc, ← pullback.condition]
  rw [h, Scheme.Hom.ker_comp_of_isIso]

lemma isEmpty_pullback_of_closed_support {X Y : Scheme.{u}} (p : Y ⟶ X) (ξ ξ' : X)
    (I : (pullback p (X.fromSpecStalk ξ')).IdealSheafData)
    (hI : (I.support : Set ((pullback p (X.fromSpecStalk ξ') : Scheme.{u}) : Type u)) ⊆
      pullback.snd p (X.fromSpecStalk ξ') ⁻¹' {IsLocalRing.closedPoint (X.presheaf.stalk ξ')})
    (hne : ¬ ξ' ⤳ ξ) :
    IsEmpty ((pullback (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))
      (pullback.fst p (X.fromSpecStalk ξ)) : Scheme.{u}) : Type u) := by
  refine ⟨fun z => hne ?_⟩
  set a := pullback.fst (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))
    (pullback.fst p (X.fromSpecStalk ξ)) z
  set b := pullback.snd (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))
    (pullback.fst p (X.fromSpecStalk ξ)) z
  have hab : pullback.fst p (X.fromSpecStalk ξ') (I.subschemeι a) =
      pullback.fst p (X.fromSpecStalk ξ) b := by
    simp only [a, b, ← Scheme.Hom.comp_apply, Category.assoc, pullback.condition]
  have hy : pullback.snd p (X.fromSpecStalk ξ') (I.subschemeι a) =
      IsLocalRing.closedPoint (X.presheaf.stalk ξ') :=
    hI (by rw [← I.range_subschemeι]; exact ⟨a, rfl⟩)
  have h₁ : p (pullback.fst p (X.fromSpecStalk ξ') (I.subschemeι a)) = ξ' := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hy,
      Scheme.fromSpecStalk_closedPoint]
  have h₂ : p (pullback.fst p (X.fromSpecStalk ξ) b) ⤳ ξ := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    have : X.fromSpecStalk ξ (pullback.snd p (X.fromSpecStalk ξ) b) ∈
        Set.range (X.fromSpecStalk ξ) := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  rwa [← hab, h₁] at h₂

lemma comap_ker_localized_same_point {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ : X)
    (I : (pullback p (X.fromSpecStalk ξ)).IdealSheafData) :
    (Scheme.Hom.ker (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ))).comap
      (pullback.fst p (X.fromSpecStalk ξ)) = I := by
  have := SmoothBaseChangeOfTower.quasiCompact_localized_closedImmersion p ξ I
  have := flat_fromSpecStalk X ξ
  rw [ker_comap_of_flat, ker_pullbackSnd_comp_mono, I.ker_subschemeι]

lemma comap_ker_localized_other_point {X Y : Scheme.{u}} (p : Y ⟶ X) [IsLocallyNoetherian X] (ξ ξ' : X)
    (I : (pullback p (X.fromSpecStalk ξ')).IdealSheafData)
    (hI : (I.support : Set ((pullback p (X.fromSpecStalk ξ') : Scheme.{u}) : Type u)) ⊆
      pullback.snd p (X.fromSpecStalk ξ') ⁻¹' {IsLocalRing.closedPoint (X.presheaf.stalk ξ')})
    (hne : ¬ ξ' ⤳ ξ) :
    (Scheme.Hom.ker (I.subschemeι ≫ pullback.fst p (X.fromSpecStalk ξ'))).comap
      (pullback.fst p (X.fromSpecStalk ξ)) = ⊤ := by
  have := SmoothBaseChangeOfTower.quasiCompact_localized_closedImmersion p ξ' I
  have := flat_fromSpecStalk X ξ
  have := isEmpty_pullback_of_closed_support p ξ ξ' I hI hne
  rw [ker_comap_of_flat, Scheme.Hom.ker_eq_top_iff_isEmpty]
  infer_instance

end Desingularization.FunctorialResolution.LocalizedKernels

namespace Desingularization.FunctorialResolution

open LocalizedKernels

theorem localized_kernels : Desingularization.FunctorialResolution.Ingredients.GlobalCenterRestrictsToLocal.{u} := by
  intro k _ _ p _ _ j R J _ hadm V ξ h
  have := SmoothBaseChangeOfTower.variety_noetherian V
  have := flat_fromSpecStalk V.scheme ξ
  have : Finite {ξ // R.IsGenericSingularPoint V ξ} :=
    (SmoothBaseChangeOfTower.finite_genericSingular R V).to_subtype
  rw [globalCenter, SmoothBaseChangeOfTower.comap_iInf_of_finite]
  apply le_antisymm
  · exact iInf_le_of_le ⟨ξ, h⟩ (comap_ker_localized_same_point _ ξ _).le
  · refine le_iInf fun ξ' => ?_
    by_cases hξ : (ξ' : V.scheme) = ξ
    · obtain ⟨ξ', h'⟩ := ξ'
      subst hξ
      exact (comap_ker_localized_same_point _ ξ' _).ge
    · exact le_top.trans (comap_ker_localized_other_point _ ξ ξ' _ (hadm V ξ' ξ'.2).1
        (fun hs => hξ (h.2 ξ' ξ'.2.1 hs))).ge

end Desingularization.FunctorialResolution
