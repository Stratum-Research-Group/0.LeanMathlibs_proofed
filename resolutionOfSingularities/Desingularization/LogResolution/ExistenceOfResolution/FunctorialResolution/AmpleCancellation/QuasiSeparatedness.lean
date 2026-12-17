import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.QuasiSeparatedness
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.isUnit_of_span_mul_eq {R : Type*} [CommRing R] {a u : R} (ha : a ∈ nonZeroDivisors R)
    (h : Ideal.span {u * a} = Ideal.span {a}) : IsUnit u := by
  have hm : a ∈ Ideal.span {u * a} := h ▸ Ideal.mem_span_singleton_self a
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hm
  have h0 : (r * u - 1) * a = 0 := by rw [sub_mul, one_mul, mul_assoc, hr, sub_self]
  have h1 : r * u - 1 = 0 := (mem_nonZeroDivisors_iff.mp ha).1 _ (by rw [mul_comm]; exact h0)
  exact isUnit_iff_exists_inv.mpr ⟨r, by rw [mul_comm]; exact sub_eq_zero.mp h1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.isCompact_inter_nonvanishing {Y : Scheme.{u}} (L : Y.IdealSheafData) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (Z : Y.Opens)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {t t' : Γ(Y, Z)} (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) Z)
    (ht' : t' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ m) Z) (hP : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) Z t)) :
    IsCompact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) Z t : Set Y) ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m) Z t') := by
  set P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) Z t with hPdef
  have hPZ : P ≤ Z := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.nonvanishingLocus_le_open _ _ _
  let Pa : Y.affineOpens := ⟨P, hP⟩
  obtain ⟨ht'n, hnv'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mem_idealSections_pow_and_nonvanishingLocus_eq Y L hL Z m n t' hm hn ht'
  obtain ⟨htm, hnv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mem_idealSections_pow_and_nonvanishingLocus_eq Y L hL Z n m t hn hm ht
  rw [mul_comm m n] at ht'n hnv'
  have hI : (L ^ (n * m)).ideal Pa = Ideal.span {Y.presheaf.map (homOfLE hPZ).op (t ^ m)} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ideal_eq_span_on_nonvanishingLocus Y (L ^ (n * m)) Z (t ^ m) htm Pa hPZ (by rw [hnv])
  have hmem := ht'n Pa hPZ
  rw [hI] at hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  have hEC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isEffectiveCartier_pow Y L hL (n * m)
  suffices hEq : (P : Set Y) ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m) Z t' = Y.basicOpen u by
    rw [hEq]; exact (hP.basicOpen u).isCompact
  ext z
  constructor
  · rintro ⟨hzP, hz'⟩
    rw [← hnv'] at hz'
    obtain ⟨O, hOZ, hO, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ _ _ z).mp hz'
    obtain ⟨D, hzD, hDP, hDO⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.exists_affineOpen_le_inf (U := P) (V := O.1) z hzP hzO
    have hDZ : D.1 ≤ Z := hDP.trans hPZ
    have e1 : (L ^ (n * m)).ideal D = Ideal.span {Y.presheaf.map (homOfLE hDZ).op (t' ^ n)} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le _ hDO hO, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
    have e2 : (L ^ (n * m)).ideal D = Ideal.span {Y.presheaf.map (homOfLE hDZ).op (t ^ m)} := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le (U := D) (V := Pa) _ hDP hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
    have e3 : Y.presheaf.map (homOfLE hDZ).op (t' ^ n) =
        Y.presheaf.map (homOfLE hDP).op u * Y.presheaf.map (homOfLE hDZ).op (t ^ m) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hDP hPZ, ← hu, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
    have hnzd : Y.presheaf.map (homOfLE hDZ).op (t ^ m) ∈ nonZeroDivisors Γ(Y, D.1) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.map_mem_nonZeroDivisors_on_nonvanishingLocus Y _ hEC Z (t ^ m) htm D hDZ (by rw [hnv]; exact hDP)
    have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.isUnit_of_span_mul_eq hnzd (by rw [← e3, ← e1, e2])
    have hb := Y.basicOpen_of_isUnit hU
    rw [Scheme.basicOpen_res] at hb
    have : z ∈ (D.1 ⊓ Y.basicOpen u : Y.Opens) := by rw [hb]; exact hzD
    exact this.2
  · intro hz
    let D : Y.affineOpens := Y.affineBasicOpen (U := Pa) u
    have hDP : D.1 ≤ P := Y.basicOpen_le u
    have hDZ : D.1 ≤ Z := hDP.trans hPZ
    refine ⟨hDP hz, ?_⟩
    rw [← hnv']
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.le_nonvanishingLocus_of_ideal_eq_span _ _ _ D hDZ ?_ hz
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.ideal_eq_span_map_of_le (U := D) (V := Pa) _ hDP hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hDP hPZ (t' ^ n), ← hu,
      map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
    exact (Ideal.span_singleton_mul_left_unit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.isUnit_map_basicOpen u hDP) _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.exists_section_cover {X Y : Scheme.{u}} (φ : Y ⟶ X) (L : Y.IdealSheafData) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple φ L) (V : X.affineOpens)
    (A : Set Y) (hAs : A ⊆ (φ ⁻¹ᵁ V.1 : Set Y)) (hAo : IsOpen A) (hAc : IsCompact A) :
    ∃ (F : Finset A) (n : A → ℕ) (t : A → Γ(Y, φ ⁻¹ᵁ V.1)), (∀ i, 1 ≤ n i) ∧
      (∀ i, t i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n i) (φ ⁻¹ᵁ V.1)) ∧
      (∀ i, IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n i) (φ ⁻¹ᵁ V.1) (t i))) ∧
      A = ⋃ i ∈ F, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n i) (φ ⁻¹ᵁ V.1) (t i) : Set Y) := by
  obtain ⟨_, _, hB⟩ := hA
  have key : ∀ a : A, ∃ n : ℕ, 1 ≤ n ∧ ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) (φ ⁻¹ᵁ V.1),
      (a : Y) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (φ ⁻¹ᵁ V.1) s ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (φ ⁻¹ᵁ V.1) s ≤ ⟨A, hAo⟩ ∧
        IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (φ ⁻¹ᵁ V.1) s) :=
    fun a => hB V ⟨A, hAo⟩ a a.2 hAs
  choose n hn t ht hmem hle haff using key
  obtain ⟨F, hF⟩ := hAc.elim_finite_subcover (fun a : A => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n a) (φ ⁻¹ᵁ V.1) (t a) : Set Y))
    (fun a => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus _ _ _).isOpen) (fun a ha => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hmem ⟨a, ha⟩⟩)
  refine ⟨F, n, t, hn, ht, haff, subset_antisymm hF ?_⟩
  exact Set.iUnion₂_subset fun i _ x hx => hle i hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.isQuasiSeparated_preimage_affine {X Y : Scheme.{u}} (φ : Y ⟶ X) (L : Y.IdealSheafData) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple φ L) (V : X.affineOpens) :
    IsQuasiSeparated ((φ ⁻¹ᵁ V.1 : Y.Opens) : Set Y) := by
  intro A B hAs hAo hAc hBs hBo hBc
  obtain ⟨F, n, t, hn, ht, haff, hAe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.exists_section_cover φ L hA V A hAs hAo hAc
  obtain ⟨G, m, t', hm, ht', -, hBe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.exists_section_cover φ L hA V B hBs hBo hBc
  rw [hAe, hBe, Set.iUnion₂_inter]
  refine F.isCompact_biUnion fun i _ => ?_
  rw [Set.inter_iUnion₂]
  exact G.isCompact_biUnion fun j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.isCompact_inter_nonvanishing L hA.1 _ (hn i) (hm j) (ht i) (ht' j) (haff i)

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.quasiSeparated_of_ampleOver {X Y : Scheme.{u}} (φ : Y ⟶ X) (L : Y.IdealSheafData) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple φ L) :
    QuasiSeparated φ := by
  have e := HasAffineProperty.eq_targetAffineLocally (@QuasiSeparated : MorphismProperty Scheme.{u})
  have h : targetAffineLocally (fun X _ _ _ ↦ QuasiSeparatedSpace X) φ := fun V =>
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (φ ⁻¹ᵁ V.1).2).mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.isQuasiSeparated_preimage_affine φ L hA V)
  rw [← e] at h
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.QuasiSeparatedness
