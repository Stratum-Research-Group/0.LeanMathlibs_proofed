import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.NonvanishingLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IdealSheafPullbackPowers
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.PullbackOfAmpleness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.nonvanishingLocus_comap_eq {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) (I : Y.IdealSheafData) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I)
    (hI' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap j)) (F : Y.Opens) (s : Γ(Y, F)) (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I F) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I.comap j) (j ⁻¹ᵁ F) (j.appLE F (j ⁻¹ᵁ F) le_rfl s) = j ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I F s := by
  apply le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.nonvanishingLocus_le_preimage j I hI hI' F _ le_rfl s hs)
  apply le_trans _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.preimage_nonvanishingLocus_le j I F _ le_rfl s)
  exact le_inf (j.preimage_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le I F s)) le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.ample_pullback : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmpleRestrictsToClosed.{u} := by
  intro Y' Y X j _ f L hL' hA
  obtain ⟨hLEC, hqc, hbase⟩ := hA
  have := hqc
  refine ⟨hL', inferInstance, ?_⟩
  intro U O y hyO hOle
  obtain ⟨t, ht, hpre⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp O.2
  let F : Y.Opens := f ⁻¹ᵁ U.1
  let O1 : Y.Opens := ⟨t, ht⟩ ⊓ F
  have hyt : j.base y ∈ t := by
    have hmem : y ∈ j.base ⁻¹' t := by rw [hpre]; exact hyO
    exact hmem
  have hyO1 : j.base y ∈ O1 := ⟨hyt, hOle hyO⟩
  obtain ⟨n, hn, s, hs, hyN, hNO, hNaff⟩ := hbase U O1 (j.base y) hyO1 inf_le_right
  have hpow : L.comap j ^ n = (L ^ n).comap j := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.idealSheaf_comap_pow j L n).symm
  have hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((L ^ n).comap j) := hpow ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isEffectiveCartier_pow Y' _ hL' n
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.nonvanishingLocus_comap_eq j (L ^ n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isEffectiveCartier_pow Y L hLEC n) hEC F s hs
  refine ⟨n, hn, j.appLE F (j ⁻¹ᵁ F) le_rfl s, ?_, ?_⟩
  · rw [hpow]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.mem_idealSections_comap j (L ^ n) F _ le_rfl s hs
  · rw [hpow]
    change y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L ^ n).comap j) (j ⁻¹ᵁ F) (j.appLE F (j ⁻¹ᵁ F) le_rfl s) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L ^ n).comap j) (j ⁻¹ᵁ F) (j.appLE F (j ⁻¹ᵁ F) le_rfl s) ≤ O ∧
        IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L ^ n).comap j) (j ⁻¹ᵁ F) (j.appLE F (j ⁻¹ᵁ F) le_rfl s))
    rw [key]
    refine ⟨hyN, ?_, hNaff.preimage j⟩
    intro z hz
    have hz1 : j.base z ∈ O1 := hNO hz
    have hzt : z ∈ j.base ⁻¹' t := hz1.1
    rw [hpre] at hzt
    exact hzt

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmplePullback.PullbackOfAmpleness
