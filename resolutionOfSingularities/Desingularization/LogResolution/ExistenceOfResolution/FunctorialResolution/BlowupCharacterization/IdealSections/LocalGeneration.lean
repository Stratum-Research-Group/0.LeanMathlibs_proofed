import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.Multiplicativity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.PushforwardIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.LocalGeneration
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.presheaf_map_map {W : Scheme.{u}} {U V V' : W.Opens} (h1 : U ≤ V) (h2 : V ≤ V') (s : Γ(W, V')) :
    (W.presheaf.map (homOfLE h1).op).hom ((W.presheaf.map (homOfLE h2).op).hom s) =
      (W.presheaf.map (homOfLE (h1.trans h2)).op).hom s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.isBlowup_of_local_generation (hPrin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealIsPrincipalOnNonvanishingLocus.{u}) (hPow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocusOfPow.{u}) (hNzd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionIsNonZeroDivisorOnNonvanishingLocus.{u}) (hEc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowIsEffectiveCartier.{u})
    (hL1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowerKillsSectionZeroOnNonvanishingLocus.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeRestrictionKernelEqIdealSections.{u}) (hCrit : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalChartCriterionForBlowup.{u})
    {W : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R] (ρ : W ⟶ Spec (CommRingCat.of R))
    [IsProper ρ] (L : W.IdealSheafData) (hsurj : Function.Surjective ρ.base)
    (hbij : Function.Bijective (_root_.Desingularization.Blowup.sectionsRingHom ρ ⊤)) (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L) [CompactSpace W]
    (F : Finset W) (M K : ℕ) (hM : 1 ≤ M) (hK1 : 1 ≤ K) (σ : W → Γ(W, ⊤))
    (hσ : ∀ w ∈ F, σ w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ M) ⊤) (haff : ∀ w ∈ F, IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w)))
    (hcov : ∀ x : W, ∃ w ∈ F, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w))
    (hgen : ∀ w ∈ F, ∀ c : Γ(W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w)), c ∈ Subring.closure
      (Set.range (_root_.Desingularization.Blowup.sectionsRingHom ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w))) ∪
        {c' | ∃ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ (M * K)) ⊤, (W.presheaf.map (homOfLE le_top).op).hom t =
          (W.presheaf.map (homOfLE le_top).op).hom (σ w ^ K) * c'}))
    (k : ℕ) (hk : 1 ≤ k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong ρ ((L ^ (M * K * k)).map ρ) := by
  classical
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  set k := k0 + 1 with hkdef
  set N := M * K * k with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  set O : W → W.Opens := fun w => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ M) ⊤ (σ w) with hOdef
  let e := RingEquiv.ofBijective (_root_.Desingularization.Blowup.sectionsRingHom ρ ⊤) hbij
  let g : W → R := fun w => e.symm (σ w ^ (K * k))
  have hge : ∀ w, _root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ (g w) = σ w ^ (K * k) := fun w => e.apply_symm_apply _
  have hpowN : ∀ w ∈ F, σ w ^ (K * k) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ N) ⊤ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ N) ⊤ (σ w ^ (K * k)) = O w := by
    intro w hw
    have := hPow W L hEC ⊤ M (K * k) (σ w) hM (Nat.one_le_iff_ne_zero.2 (by positivity)) (hσ w hw)
    rwa [← mul_assoc] at this
  have hLN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (L ^ N) := hEc W L hEC N
  have hssh : ∀ (V : W.Opens) (r : R), _root_.Desingularization.Blowup.sectionsRingHom ρ V r =
      (W.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom (_root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ r) :=
    fun V r => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.specSectionHom_restrict ρ V r
  have hprin : ∀ w (hw : w ∈ F), (L ^ N).ideal ⟨O w, haff w hw⟩ =
      Ideal.span {(W.presheaf.map (homOfLE (le_top : O w ≤ ⊤)).op).hom (σ w ^ (K * k))} := by
    intro w hw
    exact hPrin W (L ^ N) ⊤ _ (hpowN w hw).1 ⟨O w, haff w hw⟩ le_top (by rw [(hpowN w hw).2])
  have hg_res : ∀ (a : W) (V : W.Opens), _root_.Desingularization.Blowup.sectionsRingHom ρ V (g a) =
      (W.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom (σ a ^ (K * k)) := by
    intro a V
    rw [hssh, hge]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.map_eq_specIdealSheaf_pushforwardIdeal ρ]
  refine hCrit W R ρ W F g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pushforwardIdeal ρ (L ^ N)) O hsurj ?_ haff hcov ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mem_pushforwardIdeal_iff hK ρ _ _).2 (by rw [hge]; exact (hpowN a ha).1)
  · intro a ha
    rw [hg_res]
    exact hNzd W (L ^ N) hLN ⊤ _ (hpowN a ha).1 ⟨O a, haff a ha⟩ le_top (by rw [(hpowN a ha).2])
  · intro a ha b hb
    have hmem : (W.presheaf.map (homOfLE (le_top : O a ≤ ⊤)).op).hom (σ b ^ (K * k)) ∈
        (L ^ N).ideal ⟨O a, haff a ha⟩ := (hpowN b hb).1 ⟨O a, haff a ha⟩ le_top
    rw [hprin a ha] at hmem
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨t, by rw [hg_res, hg_res, ← ht, mul_comm]⟩
  · intro a ha j hj
    have hmem : (W.presheaf.map (homOfLE (le_top : O a ≤ ⊤)).op).hom (_root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ j) ∈
        (L ^ N).ideal ⟨O a, haff a ha⟩ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mem_pushforwardIdeal_iff hK ρ _ _).1 hj) ⟨O a, haff a ha⟩ le_top
    rw [hprin a ha] at hmem
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨t, by rw [hg_res, hssh, ← ht, mul_comm]⟩
  · intro a ha c
    refine Subring.closure_mono ?_ (hgen a ha c)
    rintro y (hy | ⟨t, ht, hty⟩)
    · exact Or.inl hy
    · right
      have h1 : _root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ (e.symm (σ a ^ (K * k0) * t)) = σ a ^ (K * k0) * t :=
        e.apply_symm_apply _
      refine ⟨e.symm (σ a ^ (K * k0) * t), ?_, ?_⟩
      · refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mem_pushforwardIdeal_iff hK ρ _ _).2 ?_
        rw [h1]
        have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.mul_mem_idealSections (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.pow_mem_idealSections (hσ a ha) (K * k0)) ht
        have h3 : (L ^ M) ^ (K * k0) * L ^ (M * K) = L ^ N := by
          rw [← pow_mul, ← pow_add]
          congr 1
          simp only [hNdef, hkdef]
          ring
        rwa [h3] at h2
      · show _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) * y = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (e.symm _)
        rw [hg_res, hssh, h1, map_mul, hty, show K * k = K * k0 + K by simp only [hkdef]; ring,
          pow_add, map_mul]
        ring
  · intro a ha r hr
    rw [hssh] at hr
    have key := hL1 W L hEC N ⊤ hN1 (by simpa using isCompact_univ) (σ a ^ (K * k))
      (_root_.Desingularization.Blowup.sectionsRingHom ρ ⊤ r) (hpowN a ha).1
    rw [(hpowN a ha).2] at key
    obtain ⟨m, hm⟩ := key le_top hr
    refine ⟨m, hbij.1 ?_⟩
    rw [map_mul, map_pow, hge, map_zero]
    exact hm
  · intro a ha b hb t ht x hx
    have hDb : W.basicOpen t ≤ O b := W.basicOpen_le t
    have hDaff : IsAffineOpen (W.basicOpen t) := (haff b hb).basicOpen t
    have hD := hPrin W (L ^ N) ⊤ _ (hpowN b hb).1 ⟨W.basicOpen t, hDaff⟩ le_top
      (by rw [(hpowN b hb).2]; exact hDb)
    rw [hg_res, hg_res] at ht
    have ht' := congrArg (W.presheaf.map (homOfLE hDb).op).hom ht
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.presheaf_map_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.presheaf_map_map] at ht'
    have hu : IsUnit ((W.presheaf.map (homOfLE hDb).op).hom t) := W.toRingedSpace.isUnit_res_basicOpen t
    have hD' : (L ^ N).ideal ⟨W.basicOpen t, hDaff⟩ = Ideal.span
        {(W.presheaf.map (homOfLE (le_top : W.basicOpen t ≤ ⊤)).op).hom (σ a ^ (K * k))} := by
      rw [hD, ← ht', Ideal.span_singleton_mul_right_unit hu]
    have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.le_nonvanishingLocus (L ^ N) ⊤ _ ⟨W.basicOpen t, hDaff⟩ le_top hD'
    rw [(hpowN a ha).2] at hle
    exact hle hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSections.LocalGeneration
