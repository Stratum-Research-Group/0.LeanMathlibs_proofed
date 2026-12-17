import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.QuasiSeparatedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.UniformPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.LocalGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.CancellationOfAmpleness
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.extend_from_nonvanishing_locus {Y : Scheme.{u}} (L : Y.IdealSheafData) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (n : ℕ)
    (Y' Z : Y.Opens) (h' : Γ(Y, Y')) (hBZ : Y.basicOpen h' ≤ Z) (t : Γ(Y, Z))
    (hnvB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) Z t ≤ Y.basicOpen h') (s0 : Γ(Y, Y')) (N M : ℕ)
    (hs0 : Y.presheaf.map (homOfLE (Y.basicOpen_le h')).op s0 =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le h')).op h') ^ N * Y.presheaf.map (homOfLE hBZ).op t)
    (hM : h' ^ M * s0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) Y') :
    h' ^ (M + 1) * s0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) Y' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) Y' (h' ^ (M + 1) * s0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) Z t := by
  have hs' : h' ^ (M + 1) * s0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) Y' := by
    intro O hO
    rw [pow_succ', mul_assoc, map_mul]
    exact Ideal.mul_mem_left _ _ (hM O hO)
  have eqn : ∀ (O : Y.Opens) (hOB : O ≤ Y.basicOpen h') (h1 : O ≤ Y') (h2 : O ≤ Z),
      Y.presheaf.map (homOfLE h1).op (h' ^ (M + 1) * s0) =
        (Y.presheaf.map (homOfLE h1).op h') ^ (M + 1 + N) * Y.presheaf.map (homOfLE h2).op t := by
    intro O hOB h1 h2
    rw [map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hOB (Y.basicOpen_le h') s0, hs0, map_mul, map_pow, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE, pow_add _ (M + 1) N, mul_assoc]
  refine ⟨hs', le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨O, hOY', hO, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ _ _ z).mp hz
    have hnz := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.map_mem_nonZeroDivisors_on_nonvanishingLocus Y (L ^ n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isEffectiveCartier_pow Y L hL n) Y' _ hs' O hOY' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.le_nonvanishingLocus_of_ideal_eq_span _ _ _ O hOY' hO)
    have hmem := hM O hOY'
    rw [hO] at hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    have e : Y.presheaf.map (homOfLE hOY').op (h' ^ (M + 1) * s0) =
        Y.presheaf.map (homOfLE hOY').op h' * Y.presheaf.map (homOfLE hOY').op (h' ^ M * s0) := by
      rw [← map_mul, ← mul_assoc, ← pow_succ']
    have hu : IsUnit (Y.presheaf.map (homOfLE hOY').op h' * r) := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.isUnit_of_span_mul_eq hnz ?_
      rw [mul_assoc, hr, ← e]
    have hunit := isUnit_of_mul_isUnit_left hu
    have hb := Y.basicOpen_of_isUnit hunit
    rw [Scheme.basicOpen_res] at hb
    have hOB : O.1 ≤ Y.basicOpen h' := hb.symm.le.trans inf_le_right
    rw [eqn O.1 hOB hOY' (hOB.trans hBZ), Ideal.span_singleton_mul_left_unit (hunit.pow _)] at hO
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ _ _ z).mpr ⟨O, hOB.trans hBZ, hO, hzO⟩
  · intro z hz
    obtain ⟨O, hOZ, hO, hzO⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.mem_nonvanishingLocus_iff _ _ _ z).mp hz
    have hOB : O.1 ≤ Y.basicOpen h' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.le_nonvanishingLocus_of_ideal_eq_span _ _ _ O hOZ hO).trans hnvB
    have hOY' : O.1 ≤ Y' := hOB.trans (Y.basicOpen_le h')
    have hu : IsUnit (Y.presheaf.map (homOfLE hOY').op h') := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hOB (Y.basicOpen_le h')]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.isUnit_map_basicOpen h' _).map _
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.le_nonvanishingLocus_of_ideal_eq_span _ _ _ O hOY' ?_ hzO
    rw [eqn O.1 hOB hOY' hOZ, Ideal.span_singleton_mul_left_unit (hu.pow _)]
    exact hO

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.ample_cancellation : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleCancelsSeparated.{u} := by
  intro Y X S f g L _ hqc hA
  have hqsfg : QuasiSeparated (f ≫ g) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.quasiSeparated_of_ampleOver _ L hA
  have hqsf : QuasiSeparated f := QuasiSeparated.of_comp f g
  obtain ⟨hEC, -, hB⟩ := hA
  refine ⟨hEC, hqc, ?_⟩
  intro U O y hyO hOU
  have hY'c : IsCompact ((f ⁻¹ᵁ U.1 : Y.Opens) : Set Y) :=
    hqc.isCompact_preimage _ U.1.isOpen U.2.isCompact
  have hY'q : IsQuasiSeparated ((f ⁻¹ᵁ U.1 : Y.Opens) : Set Y) :=
    f.isQuasiSeparated_preimage U.2.isQuasiSeparated
  have hxU : f.base y ∈ U.1 := hOU hyO
  obtain ⟨_, ⟨V, hV, rfl⟩, hgV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (g.base (f.base y))) isOpen_univ
  let Va : S.affineOpens := ⟨V, hV⟩
  obtain ⟨h, hhle, hxh⟩ := U.2.exists_basicOpen_le (V := g ⁻¹ᵁ V) ⟨f.base y, hgV⟩ hxU
  have hpre : f ⁻¹ᵁ X.basicOpen h = Y.basicOpen (f.app U.1 h) := Scheme.preimage_basicOpen f h
  have hBZ : Y.basicOpen (f.app U.1 h) ≤ (f ≫ g) ⁻¹ᵁ V := by
    rw [← hpre]; exact f.preimage_mono hhle
  have hyB : y ∈ Y.basicOpen (f.app U.1 h) := by rw [← hpre]; exact hxh
  obtain ⟨n, hn, t, ht, hyt, hle, haff⟩ :=
    hB Va (O ⊓ Y.basicOpen (f.app U.1 h)) y ⟨hyO, hyB⟩ (inf_le_right.trans hBZ)
  obtain ⟨N, s0, hs0⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Y _ hY'c hY'q (f.app U.1 h)
    (Y.presheaf.map (homOfLE hBZ).op t)
  dsimp only [TopCat.Presheaf.restrictOpenCommRingCat_apply] at hs0
  obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.exists_uniform_power (L ^ n) _ hY'c (f.app U.1 h) s0 (fun D hD => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE hD (Y.basicOpen_le _), hs0, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.map_map_homOfLE]
    exact Ideal.mul_mem_left _ _ (ht D (hD.trans hBZ)))
  obtain ⟨hs', hnv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.extend_from_nonvanishing_locus L hEC n _ _ (f.app U.1 h) hBZ t (hle.trans inf_le_right) s0 N M hs0 hM
  refine ⟨n, hn, f.app U.1 h ^ (M + 1) * s0, hs', ?_, ?_, ?_⟩ <;> rw [hnv]
  · exact hyt
  · exact hle.trans inf_le_left
  · exact haff

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleCancellation.CancellationOfAmpleness
