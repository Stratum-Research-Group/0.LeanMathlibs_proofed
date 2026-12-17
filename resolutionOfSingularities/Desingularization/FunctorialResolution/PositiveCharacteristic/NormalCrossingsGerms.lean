import Desingularization.FunctorialResolution.BlowupsAwayFromSupport
import Desingularization.LogResolution.LocallyPrincipalBlowup.RegularSncBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.SimpleNormalCrossings.BlowupRestrictionIsoSupplement
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsGerms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isNormalCrossingsAt_congr_generizations {X : Scheme.{u}} {ι : Type} (B B' : ι → Set X) (I : X.IdealSheafData) (x : X)
    (h : ∀ x' : X, x' ⤳ x → ∀ n, x' ∈ B n ↔ x' ∈ B' n) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B' I x := by
  obtain ⟨hr, m, z, hspan, hdim, ⟨σ, hinj, hσ⟩, hI, hsupp⟩ := hg
  have hx := h x (specializes_refl x)
  refine ⟨hr, m, z, hspan, hdim, ⟨fun n => σ ⟨n.1, (hx n.1).mpr n.2⟩, ?_, ?_⟩, hI, ?_⟩
  · intro a b hab
    have h1 := hinj hab
    have h2 : a.1 = b.1 := congrArg (fun t : {n : ι // x ∈ B n} => t.1) h1
    exact Subtype.ext h2
  · intro n x' hx'
    rw [← h x' hx' n.1]
    exact hσ ⟨n.1, (hx n.1).mpr n.2⟩ x' hx'
  · intro x' hx' hs
    obtain ⟨n, hn⟩ := hsupp x' hx' hs
    exact ⟨n, (h x' hx' n).mp hn⟩

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isNormalCrossingsAt_of_sumElim_empty {X : Scheme.{u}} {ι κ : Type} (B : ι → Set X) (I : X.IdealSheafData) (x : X)
    (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X (Sum.elim B (fun _ : κ => (∅ : Set X))) I x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x := by
  obtain ⟨hr, m, z, hspan, hdim, ⟨σ, hinj, hσ⟩, hI, hsupp⟩ := hg
  refine ⟨hr, m, z, hspan, hdim, ⟨fun n => σ ⟨Sum.inl n.1, n.2⟩, ?_, ?_⟩, hI, ?_⟩
  · intro a b hab
    have := congrArg Subtype.val (hinj hab)
    exact Subtype.ext (Sum.inl_injective this)
  · intro n x' hx'
    exact hσ ⟨Sum.inl n.1, n.2⟩ x' hx'
  · intro x' hx' hs
    obtain ⟨n, hn⟩ := hsupp x' hx' hs
    cases n with
    | inl n => exact ⟨n, hn⟩
    | inr n => exact absurd hn (Set.notMem_empty _)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exists_isIso_stalkMap_of_isBlowup {X B : Scheme.{u}} (π : B ⟶ X) (J : X.IdealSheafData)
    (hbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J) (x : X) (hx : x ∉ J.support) : ∃ b : B, π b = x ∧ IsIso (π.stalkMap b) := by
  let U := _root_.Desingularization.LogResolution.LocallyPrincipalBlowup.effectiveCartierLocus J
  have hxU : x ∈ U := _root_.Desingularization.FunctorialResolution.mem_effectiveCartierLocus_of_not_mem_support J x hx
  have hiso : IsIso (π ∣_ U) := _root_.Desingularization.LogResolution.LocallyPrincipalBlowup.isIso_restrict_locus_of_isBlowupAlongIdealSheaf π J hbl
  obtain ⟨b', hb'⟩ : ∃ b' : (π ⁻¹ᵁ U).toScheme, (π ∣_ U) b' = ⟨x, hxU⟩ := by
    refine ⟨(inv (π ∣_ U)) ⟨x, hxU⟩, ?_⟩
    show ((inv (π ∣_ U)) ≫ (π ∣_ U)) ⟨x, hxU⟩ = ⟨x, hxU⟩
    rw [IsIso.inv_hom_id]
    rfl
  have hπb : π ((π ⁻¹ᵁ U).ι b') = x := by
    rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hb']
    rfl
  have i1 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 ((π ∣_ U) b')
  have i2 := ((isIso_iff_isIso_stalkMap (π ∣_ U)).mp hiso).2 b'
  have i3 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (π ⁻¹ᵁ U).ι)).2 b'
  have h1 : IsIso ((π ∣_ U ≫ U.ι).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' i1 i2
  have h2 : IsIso (((π ⁻¹ᵁ U).ι ≫ π).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ (morphismRestrict_ι π U).symm b']; infer_instance
  rw [Scheme.Hom.stalkMap_comp] at h2
  exact ⟨_, hπb, @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i3 h2⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsGerms
