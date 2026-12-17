import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StrictTransformsAndReindexing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNormalCrossingsAt_iso_iff (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {A A' : Scheme.{u}} (e : A' ≅ A) (C : ℕ → Set A)
    (I : A.IdealSheafData) (x : A') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt A' (fun n => e.hom ⁻¹' C n) (I.comap e.hom) x ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt A C I (e.hom x) :=
  hGS _ _ e.hom inferInstance C I x

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNormalCrossingsAt_transfer (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {A Y : Scheme.{u}} (π : A ⟶ Y) (U : Y.Opens)
    [IsIso (π ∣_ U)] (C : ℕ → Set A) (D : ℕ → Set Y)
    (hC : ∀ n, C n ∩ π ⁻¹' (U : Set Y) = π ⁻¹' D n ∩ π ⁻¹' (U : Set Y)) (I : Y.IdealSheafData) (b : A)
    (hb : π b ∈ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt A C (I.comap π) b ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt Y D I (π b) := by
  let b' : (π ⁻¹ᵁ U).toScheme := ⟨b, hb⟩
  have e1 := hGS _ _ (π ⁻¹ᵁ U).ι inferInstance C (I.comap π) b'
  have e2 := hGS _ _ (π ∣_ U) inferInstance (fun n => U.ι ⁻¹' D n) (I.comap U.ι) b'
  have e3 := hGS _ _ U.ι inferInstance D I ((π ∣_ U) b')
  have hw : ∀ x, U.ι ((π ∣_ U) x) = π ((π ⁻¹ᵁ U).ι x) := fun x => by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
  have hcol : (fun n => (π ⁻¹ᵁ U).ι ⁻¹' C n) = (fun n => (π ∣_ U) ⁻¹' (U.ι ⁻¹' D n)) := by
    funext n
    ext x
    simp only [Set.mem_preimage, hw]
    have hx : π ((π ⁻¹ᵁ U).ι x) ∈ (U : Set Y) := x.2
    constructor
    · intro h
      exact ((Set.ext_iff.mp (hC n) ((π ⁻¹ᵁ U).ι x)).1 ⟨h, hx⟩).1
    · intro h
      exact ((Set.ext_iff.mp (hC n) ((π ⁻¹ᵁ U).ι x)).2 ⟨h, hx⟩).1
  have hid : (I.comap π).comap (π ⁻¹ᵁ U).ι = (I.comap U.ι).comap (π ∣_ U) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have hb' : U.ι ((π ∣_ U) b') = π b := hw b'
  rw [hcol, hid] at e1
  rw [hb'] at e3
  exact (e1.symm.trans (e2.trans e3))

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNormalCrossingsAt_reindex {X : Scheme.{u}} {ι ι' : Type} (B : ι → Set X) (B' : ι' → Set X) (I : X.IdealSheafData) (x : X)
    (e : {n : ι // x ∈ B n} ≃ {n : ι' // x ∈ B' n}) (hB : ∀ n, B' (e n).1 = B n.1)
    (hU : ∀ y, (∃ n, y ∈ B n) ↔ ∃ n, y ∈ B' n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B' I x := by
  constructor
  · rintro ⟨hreg, m, z, hspan, hdim, ⟨σ, hinj, hσ⟩, hI, hsupp⟩
    refine ⟨hreg, m, z, hspan, hdim, ⟨σ ∘ e.symm, hinj.comp e.symm.injective, fun n x' h => ?_⟩, hI,
      fun x' h hx => (hU x').1 (hsupp x' h hx)⟩
    have := hσ (e.symm n) x' h
    rw [← hB (e.symm n), Equiv.apply_symm_apply] at this
    exact this
  · rintro ⟨hreg, m, z, hspan, hdim, ⟨σ, hinj, hσ⟩, hI, hsupp⟩
    refine ⟨hreg, m, z, hspan, hdim, ⟨σ ∘ e, hinj.comp e.injective, fun n x' h => ?_⟩, hI,
      fun x' h hx => (hU x').2 (hsupp x' h hx)⟩
    have := hσ (e n) x' h
    rw [hB n] at this
    exact this

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.strictTransformSet_inter_compl {A Y : Scheme.{u}} (π : A ⟶ Y) (C Z : Set Y) (hZ : IsClosed Z) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet π C Z ∩ (π ⁻¹' C)ᶜ = π ⁻¹' Z ∩ (π ⁻¹' C)ᶜ := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨closure_minimal Set.sdiff_subset (hZ.preimage π.continuous) h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨subset_closure ⟨h1, h2⟩, h2⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StrictTransformsAndReindexing
