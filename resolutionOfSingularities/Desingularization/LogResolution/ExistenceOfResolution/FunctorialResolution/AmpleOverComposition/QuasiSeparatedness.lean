import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.CompositionOfAmpleMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.IdealSectionsAndGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowersAndNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.QuasiSeparatedness
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.isCompact_inter_generator_locus {Y : Scheme.{u}} {L : Y.IdealSheafData} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (W : Y.Opens)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (s t : Γ(Y, W)) (hs : s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) W) (ht : t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ m) W)
    (haff : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) W s)) :
    IsCompact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) W s : Set Y) ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m) W t) := by
  have hAW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) W s ≤ W := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le _ _ _
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ideal_eq_span_on_nonvanishingLocus Y (L ^ n) W s hs ⟨_, haff⟩ hAW le_rfl
  have htA := ht ⟨_, haff⟩ hAW
  have htn : (Y.presheaf.map (homOfLE hAW).op t) ^ n ∈ ((L ^ n) ^ m).ideal ⟨_, haff⟩ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.pow_pow_eq_pow_mul, mul_comm n m, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.pow_pow_eq_pow_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply]
    exact Ideal.pow_mem_pow htA n
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocus.ideal_pow_apply, hP, Ideal.span_singleton_pow] at htn
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp htn
  have hsA : Y.presheaf.map (homOfLE hAW).op s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) W s) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalSections.map_mem_idealSections _ hAW hs
  obtain ⟨hsm, hsmnv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mem_idealSections_pow_and_nonvanishingLocus_eq Y L hL _ n m _ hn hm hsA
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) W s ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m) W t = Y.basicOpen c := by
    rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.pow_mem_idealSections_pow_and_nonvanishingLocus_eq Y L hL W m n t hm hn ht).2, inf_comm, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict Y _ W _ hAW (t ^ n), map_pow, ← hc,
      show L ^ (m * n) = 1 * L ^ (n * m) by rw [one_mul, mul_comm m n],
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_mul Y 1 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_one Y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.effective_cartier_pow hL _) _ c _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.mem_idealSections_one _ c) hsm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_one, hsmnv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.generator_locus_restrict, inf_idem]
    exact inf_eq_left.mpr (Y.basicOpen_le c)
  have := congrArg (fun O : Y.Opens => (O : Set Y)) key
  simp only [TopologicalSpace.Opens.coe_inf] at this
  rw [this]
  exact (haff.basicOpen c).isCompact

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.quasiSeparated_of_ampleOver : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.QuasiSeparatedOfAmpleOver.{u} := by
  intro X Y φ L hA
  refine (HasAffineProperty.iff_of_iSup_eq_top (P := @QuasiSeparated) (fun U : X.affineOpens => U)
    (iSup_affineOpens_eq_top X)).mpr (fun U => ?_)
  show QuasiSeparatedSpace (φ ⁻¹ᵁ U.1)
  let ι := {p : Σ n : ℕ, Γ(Y, φ ⁻¹ᵁ U.1) // 1 ≤ p.1 ∧ p.2 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ p.1) (φ ⁻¹ᵁ U.1) ∧
    IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ p.1) (φ ⁻¹ᵁ U.1) p.2)}
  let b : ι → Set (φ ⁻¹ᵁ U.1) := fun i =>
    Subtype.val ⁻¹' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ i.1.1) (φ ⁻¹ᵁ U.1) i.1.2 : Set Y)
  have hbasis : TopologicalSpace.IsTopologicalBasis (Set.range b) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus _ _ _).isOpen.preimage continuous_subtype_val
    · intro a u hau hu
      obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
      obtain ⟨n, hn, s, hs, has, hsO, haff⟩ :=
        hA.2.2 U (⟨u', hu'⟩ ⊓ φ ⁻¹ᵁ U.1) a.1 ⟨hau, a.2⟩ inf_le_right
      exact ⟨_, ⟨⟨⟨n, s⟩, hn, hs, haff⟩, rfl⟩, has, fun x hx => (hsO hx).1⟩
  refine QuasiSeparatedSpace.of_isTopologicalBasis hbasis (fun i j => ?_)
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.isCompact_inter_generator_locus hA.1 _ _ _ i.2.1 j.2.1 _ _ i.2.2.1 j.2.2.1 i.2.2.2
  have hK : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ i.1.1) (φ ⁻¹ᵁ U.1) i.1.2 : Set Y) ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ j.1.1) (φ ⁻¹ᵁ U.1) j.1.2) ⊆
      Set.range (Subtype.val : (φ ⁻¹ᵁ U.1) → Y) := fun x hx => ⟨⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.nonvanishingLocus_le _ _ _ hx.1⟩, rfl⟩
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hK).mpr key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.QuasiSeparatedness
