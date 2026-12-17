import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

variable {W : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_nonZeroDivisors_basicOpen {U : W.Opens} (hU : IsAffineOpen U) (r : Γ(W, U)) {s : Γ(W, U)}
    (hs : s ∈ nonZeroDivisors Γ(W, U)) (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(W, W.basicOpen r) hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE {U V V' : W.Opens} (h1 : U ≤ V) (h2 : V ≤ V') (f : Γ(W, V')) :
    W.presheaf.map (homOfLE h1).op (W.presheaf.map (homOfLE h2).op f) =
      W.presheaf.map (homOfLE (h1.trans h2)).op f := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE {U V : W.Opens} (h : U ≤ V) (z : W) (hz : z ∈ U) (f : Γ(W, V)) :
    W.presheaf.germ U z hz (W.presheaf.map (homOfLE h).op f) = W.presheaf.germ V z (h hz) f :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_germ_ideal_eq_of_le (I : W.IdealSheafData) {U V : W.affineOpens} (h : U ≤ V) (z : W) (hz : z ∈ U.1) :
    (I.ideal U).map (W.presheaf.germ U.1 z hz).hom = (I.ideal V).map (W.presheaf.germ V.1 z (h hz)).hom := by
  rw [← I.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  congr 2
  exact W.presheaf.germ_res (homOfLE h) z hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf {U V : W.Opens} (z : W) (hU : z ∈ U) (hV : z ∈ V) :
    ∃ D : W.affineOpens, z ∈ D.1 ∧ D.1 ≤ U ∧ D.1 ≤ V := by
  obtain ⟨_, ⟨D, hD, rfl⟩, hzD, hle⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show z ∈ ((U ⊓ V : W.Opens) : Set W) from ⟨hU, hV⟩) (U ⊓ V).2
  exact ⟨⟨D, hD⟩, hzD, fun x hx => (hle hx).1, fun x hx => (hle hx).2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_idealSections_of_local (I : W.IdealSheafData) {V : W.Opens} (t : Γ(W, V))
    (H : ∀ z ∈ V, ∃ U : W.affineOpens, z ∈ U.1 ∧ ∃ h : U.1 ≤ V, W.presheaf.map (homOfLE h).op t ∈ I.ideal U) :
    t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V := by
  intro O hO
  refine O.2.mem_ideal_iff.mpr fun z hz => ?_
  obtain ⟨U, hzU, hUV, htU⟩ := H z (hO hz)
  obtain ⟨D, hzD, hDO, hDU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf z hz hzU
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_germ_ideal_eq_of_le I (U := D) (V := O) hDO z hzD
  rw [← e1]
  have hmem : W.presheaf.map (homOfLE hDU).op (W.presheaf.map (homOfLE hUV).op t) ∈ I.ideal D := by
    rw [← I.map_ideal (U := D) (V := U) hDU]
    exact Ideal.mem_map_of_mem _ htU
  have := Ideal.mem_map_of_mem (W.presheaf.germ D.1 z hzD).hom hmem
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE] at this
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.germ_map_homOfLE]
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_idealSections (I : W.IdealSheafData) {V V' : W.Opens} (h : V' ≤ V) {s : Γ(W, V)} (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V) :
    W.presheaf.map (homOfLE h).op s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V' := by
  intro O hO
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE]
  exact hs O (hO.trans h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff (I : W.IdealSheafData) (V : W.Opens) (s : Γ(W, V)) (z : W) :
    z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s ↔ ∃ (O : W.affineOpens) (hV : O.1 ≤ V),
      I.ideal O = Ideal.span {W.presheaf.map (homOfLE hV).op s} ∧ z ∈ O.1 := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus, Opens.mem_iSup]
  constructor
  · rintro ⟨O, hV, he, hz⟩; exact ⟨O, hV, he, hz⟩
  · rintro ⟨O, hV, he, hz⟩; exact ⟨O, hV, he, hz⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.le_nonvanishingLocus_of_ideal_eq_span (I : W.IdealSheafData) (V : W.Opens) (s : Γ(W, V)) (O : W.affineOpens) (hV : O.1 ≤ V)
    (h : I.ideal O = Ideal.span {W.presheaf.map (homOfLE hV).op s}) : O.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s :=
  fun z hz => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff I V s z).mpr ⟨O, hV, h, hz⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.nonvanishingLocus_le_open (I : W.IdealSheafData) (V : W.Opens) (s : Γ(W, V)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s ≤ V := by
  intro z hz
  obtain ⟨O, hV, -, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff I V s z).mp hz
  exact hV hzO

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.nonvanishingLocus_map_le (I : W.IdealSheafData) {V V' : W.Opens} (h : V' ≤ V) (s : Γ(W, V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V' (W.presheaf.map (homOfLE h).op s) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s := by
  intro z hz
  obtain ⟨O, hV, he, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff I _ _ z).mp hz
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_homOfLE_map_homOfLE] at he
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff I V s z).mpr ⟨O, hV.trans h, he, hzO⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
