import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.LocalGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.Multiplicativity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GenerationExponent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.exists_generation_exponent (hL2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionsOnNonvanishingLocusExtend.{u}) {W : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W] {R : Type u}
    [CommRing R] (ρ : W ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType ρ] (L : W.IdealSheafData)
    (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) (M : ℕ) (hM : 1 ≤ M) (σ : Γ(W, ⊤)) (hσ : σ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ M) ⊤)
    (haff : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ σ)) :
    ∃ K0 : ℕ, ∀ K ≥ K0, ∀ c : Γ(W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ σ), c ∈ Subring.closure
      (Set.range (_root_.Desingularization.Blowup.sectionsRingHom ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ σ)) ∪
        {c' | ∃ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ (M * K)) ⊤, (W.presheaf.map (homOfLE le_top).op).hom t =
          (W.presheaf.map (homOfLE le_top).op).hom (σ ^ K) * c'}) := by
  classical
  set O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ σ with hOdef
  have hft : (_root_.Desingularization.Blowup.sectionsRingHom ρ O).FiniteType := by
    unfold _root_.Desingularization.Blowup.sectionsRingHom
    rw [CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp (ρ.finiteType_appLE (isAffineOpen_top _) haff _)
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)
  letI := (_root_.Desingularization.Blowup.sectionsRingHom ρ O).toAlgebra
  obtain ⟨G, hG⟩ := hft.out
  have hk : ∀ c ∈ G, ∃ k : ℕ, ∃ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ (M * k)) ⊤,
      (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom t =
        (W.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op).hom (σ ^ k) * c :=
    fun c _ => hL2 W L hEC M hM σ hσ c
  choose! kf tf htf hres using hk
  refine ⟨∑ c ∈ G, kf c, fun K hK c => ?_⟩
  have hc : c ∈ Algebra.adjoin R (G : Set Γ(W, O)) := by rw [hG]; exact Algebra.mem_top
  rw [Algebra.mem_adjoin_iff] at hc
  refine Subring.closure_mono ?_ hc
  rintro y (⟨r, rfl⟩ | hy)
  · exact Or.inl ⟨r, rfl⟩
  · right
    have hle : kf y ≤ K := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy) hK
    refine ⟨tf y * σ ^ (K - kf y), ?_, ?_⟩
    · have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mul_mem_idealSections (htf y hy) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pow_mem_idealSections hσ (K - kf y))
      rwa [← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_cancel' hle] at h2
    · rw [map_mul, hres y hy, map_pow, map_pow, map_pow, ← Nat.add_sub_cancel' hle, pow_add,
        Nat.add_sub_cancel_left]
      ring

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.idealSectionsCriterion_of_components (hPrin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealIsPrincipalOnNonvanishingLocus.{u}) (hPow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocusOfPow.{u}) (hNzd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionIsNonZeroDivisorOnNonvanishingLocus.{u}) (hEc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowIsEffectiveCartier.{u})
    (hL1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowerKillsSectionZeroOnNonvanishingLocus.{u}) (hL2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionsOnNonvanishingLocusExtend.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeRestrictionKernelEqIdealSections.{u}) (hCrit : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalChartCriterionForBlowup.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperAmpleWithBijectiveSectionsIsBlowup.{u} := by
  intro W A _ ρ _ L hsurj hbij hEC hamp
  classical
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  haveI : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated ρ
  have hbij' : Function.Bijective (_root_.Desingularization.Blowup.sectionsRingHom (A := (A : Type u)) ρ ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.specSectionHom_top_bijective ρ hbij
  choose m hm1 s hs hws haffs using hamp
  obtain ⟨F, hF⟩ : ∃ F : Finset W, ∀ x : W, ∃ w ∈ F, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m w) ⊤ (s w) := by
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun w => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m w) ⊤ (s w) : Set W))
      (fun w => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m w) ⊤ (s w)).2) (fun x _ => Set.mem_iUnion.2 ⟨x, hws x⟩)
    exact ⟨F, fun x => by simpa using hF (Set.mem_univ x)⟩
  set M := ∏ w ∈ F, m w with hMdef
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2
    (Finset.prod_ne_zero_iff.2 fun z _ => by have := hm1 z; omega)
  let σ : W → Γ(W, ⊤) := fun w => s w ^ (∏ z ∈ F.erase w, m z)
  have hσ : ∀ w ∈ F, σ w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ M) ⊤ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m w) ⊤ (s w) := by
    intro w hw
    have hk : 1 ≤ ∏ z ∈ F.erase w, m z := Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun z _ => by have := hm1 z; omega)
    have h := hPow W L hEC ⊤ (m w) _ (s w) (hm1 w) hk (hs w)
    rwa [Finset.mul_prod_erase F m hw] at h
  have hKu : ∀ w ∈ F, ∃ K0 : ℕ, ∀ K ≥ K0, ∀ c : Γ(W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w)), c ∈ Subring.closure
      (Set.range (_root_.Desingularization.Blowup.sectionsRingHom (A := (A : Type u)) ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w))) ∪
        {c' | ∃ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ (M * K)) ⊤, (W.presheaf.map (homOfLE le_top).op).hom t =
          (W.presheaf.map (homOfLE le_top).op).hom (σ w ^ K) * c'}) :=
    fun w hw => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.exists_generation_exponent hL2 (R := A) ρ L hEC M hM (σ w) (hσ w hw).1
      (by rw [(hσ w hw).2]; exact haffs w)
  choose! K0 hK0 using hKu
  refine ⟨M * (1 + ∑ w ∈ F, K0 w), Nat.one_le_iff_ne_zero.2 (by positivity), fun k hk => ?_⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.isBlowup_of_local_generation hPrin hPow hNzd hEc hL1 hK hCrit (R := A) ρ L hsurj hbij' hEC F M _ hM (by omega) σ
    (fun w hw => (hσ w hw).1) (fun w hw => by rw [(hσ w hw).2]; exact haffs w)
    (fun x => by obtain ⟨w, hw, hx⟩ := hF x; exact ⟨w, hw, by rw [(hσ w hw).2]; exact hx⟩)
    (fun w hw => hK0 w hw _ (by
      have := Finset.single_le_sum (f := K0) (fun _ _ => Nat.zero_le _) hw; omega)) k hk

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.GenerationExponent
