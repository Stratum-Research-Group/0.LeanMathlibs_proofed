import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapExistence
import Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.ChartMapUniqueness
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ColorIdealMonotone
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.vanishingIdeal_le_iff_mem {R : Type u} [CommRing R] {Z : Set (PrimeSpectrum R)} (hZ : IsClosed Z)
    (P : PrimeSpectrum R) : PrimeSpectrum.vanishingIdeal Z ≤ P.asIdeal ↔ P ∈ Z := by
  have h := PrimeSpectrum.mem_zeroLocus P (PrimeSpectrum.vanishingIdeal Z : Set R)
  rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq] at h
  exact h.symm

end

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.color_ideal_monotone : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ColorIdealMonotone.{u} := by
  intro k _ _ s j R W hX _ 𝔞 hN C C' hC hC' hle m Q hQ
  obtain ⟨φ, hφ⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.exists_chartMap R W hX 𝔞 hN C hC
  let incl : CommRingCat.of C ⟶ CommRingCat.of C' := CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom
  have hinclφ : (Spec.map incl ≫ φ) ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C')) := by
    rw [Category.assoc, hφ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have hex : ∃ φ : Spec (CommRingCat.of C) ⟶ (R.tower W).Y j,
      φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C)) := ⟨φ, hφ⟩
  have hex' : ∃ φ : Spec (CommRingCat.of C') ⟶ (R.tower W).Y j,
      φ ≫ (R.tower W).p j ≫ W.variety.X.toSpecΓ = Spec.map (CommRingCat.ofHom (algebraMap Γ(W.variety.X, ⊤) C')) :=
    ⟨_, hinclφ⟩
  have hψ' : Classical.choose hex' = Spec.map incl ≫ Classical.choose hex := by
    apply _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.chartMap_unique R W hX C' _ _ (Classical.choose_spec hex')
    rw [Category.assoc, Classical.choose_spec hex, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have hB : IsClosed ((R.tower W).B j m) := by
    obtain ⟨_G, _hG, _h0, hall⟩ := R.tower_admissible W
    exact (hall j).2.2.2.2.2.2.2.1 m
  have hZ : IsClosed (⇑(Classical.choose hex) ⁻¹' (R.tower W).B j m) :=
    hB.preimage (Classical.choose hex).continuous
  have hZ' : IsClosed (⇑(Classical.choose hex') ⁻¹' (R.tower W).B j m) :=
    hB.preimage (Classical.choose hex').continuous
  show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C' m ≤ Q ↔ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal k s j R W C m).map (Subalgebra.inclusion hle) ≤ Q
  simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal, dif_pos hex, dif_pos hex']
  rw [Ideal.map_le_iff_le_comap]
  have e1 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.vanishingIdeal_le_iff_mem hZ' ⟨Q, hQ⟩
  have e2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity.vanishingIdeal_le_iff_mem hZ ⟨Q.comap (Subalgebra.inclusion hle), Ideal.comap_isPrime _ _⟩
  refine e1.trans (Iff.trans ?_ e2.symm)
  rw [hψ']
  exact Iff.rfl

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ColorIdealMonotonicity
