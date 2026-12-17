import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.QuotientPowResidueSection
import Mathlib.RingTheory.RegularLocalRing.Defs

open IsLocalRing

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity

theorem spanFinrank_le_height_maximalIdeal_of_formallySmooth (F : Type*) [Field F] (C : Type v) [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [Algebra F C] [Algebra.FormallySmooth F C] [Algebra.FormallySmooth F (ResidueField C)]
    {n : ℕ} (hn : (maximalIdeal C).spanFinrank = n) (x : Fin n → C) (hxs : Ideal.span (Set.range x) = maximalIdeal C) :
    (n : ℕ∞) ≤ (maximalIdeal C).height := by
  classical
  have hx : ∀ i, x i ∈ maximalIdeal C := fun i => hxs.le (Ideal.subset_span ⟨i, rfl⟩)
  by_contra hlt
  push_neg at hlt
  obtain ⟨s, hsmin, hscard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal C)
  have hrad : maximalIdeal C ≤ (Ideal.span (s : Set C)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro q ⟨hle, hq⟩
    exact hsmin.2 ⟨hq, hle⟩ (IsLocalRing.le_maximalIdeal hq.ne_top)
  obtain ⟨M0, hM0⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have hM : maximalIdeal C ^ (M0 + 1) ≤ Ideal.span (s : Set C) :=
    le_trans (Ideal.pow_le_pow_right (Nat.le_succ M0)) hM0
  obtain ⟨M, hMdef⟩ : ∃ M, M = M0 + 1 := ⟨_, rfl⟩
  rw [← hMdef] at hM
  obtain ⟨N, hNdef⟩ : ∃ N, N = M + 1 := ⟨_, rfl⟩
  have hN : N ≠ 0 := by omega
  obtain ⟨σ, hσ⟩ := exists_section_quotientPowToResidueField F (C := C) N hN
  let σr : ResidueField C →+* C ⧸ maximalIdeal C ^ N := σ.toRingHom
  have hσr : ∀ c, quotientPowToResidueField N hN (σr c) = c := fun c => hσ c
  have hsurj : Function.Surjective (localizationToQuotientPow hN σr hσr x hx) := localizationToQuotientPow_surjective hN σr hσr x hx hxs
  have hker : RingHom.ker (localizationToQuotientPow hN σr hσr x hx) ≤ maximalIdeal (LocalizationAtVariables (ResidueField C) n) ^ 2 :=
    ker_localizationToQuotientPow_le_sq hN σr hσr x hx (by omega) hn hxs
  set mR := maximalIdeal (LocalizationAtVariables (ResidueField C) n) with hmR
  have hmRN : mR ^ N ≤ RingHom.ker (localizationToQuotientPow hN σr hσr x hx) := by
    have h1 : mR.map (localizationToQuotientPow hN σr hσr x hx) ≤ (maximalIdeal C).map (Ideal.Quotient.mk (maximalIdeal C ^ N)) := by
      rw [hmR, maximalIdeal_localizationAtVariables_eq_span, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, localizationToQuotientPow_X]
      exact Ideal.mem_map_of_mem _ (hx i)
    intro a ha
    rw [RingHom.mem_ker]
    have h2 : localizationToQuotientPow hN σr hσr x hx a ∈ (mR.map (localizationToQuotientPow hN σr hσr x hx)) ^ N := by
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
    have h3 := Ideal.pow_right_mono h1 N h2
    rwa [map_maximalIdeal_pow_eq_bot, Ideal.mem_bot] at h3
  letI algT : Algebra F (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) :=
    ((Ideal.Quotient.mk (mR ^ N)).comp ((algebraMap (MvPolynomial (Fin n) (ResidueField C)) (LocalizationAtVariables (ResidueField C) n)).comp
      ((MvPolynomial.C).comp (algebraMap F (ResidueField C))))).toAlgebra
  let φA : (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) →ₐ[F] C ⧸ maximalIdeal C ^ N :=
    { Ideal.Quotient.lift (mR ^ N) (localizationToQuotientPow hN σr hσr x hx) (fun a ha => RingHom.mem_ker.mp (hmRN ha)) with
      commutes' := fun r => by
        show localizationToQuotientPow hN σr hσr x hx (algebraMap _ (LocalizationAtVariables (ResidueField C) n)
          (MvPolynomial.C (algebraMap F (ResidueField C) r) : MvPolynomial (Fin n) (ResidueField C))) = _
        rw [localizationToQuotientPow_C]
        exact σ.commutes r }
  have hφA : ∀ a, φA (Ideal.Quotient.mk (mR ^ N) a) = localizationToQuotientPow hN σr hσr x hx a := fun a => rfl
  have hφA_surj : Function.Surjective φA := fun b => by
    obtain ⟨a, ha⟩ := hsurj b
    exact ⟨Ideal.Quotient.mk _ a, by rw [hφA, ha]⟩
  have hkerA : RingHom.ker (φA : (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) →+* C ⧸ maximalIdeal C ^ N) =
      (RingHom.ker (localizationToQuotientPow hN σr hσr x hx)).map (Ideal.Quotient.mk (mR ^ N)) :=
    Ideal.ker_quotient_lift (localizationToQuotientPow hN σr hσr x hx) hmRN
  set mT := mR.map (Ideal.Quotient.mk (mR ^ N)) with hmT
  have hmTN : mT ^ N = ⊥ := by rw [hmT, ← Ideal.map_pow, Ideal.map_quotient_self]
  have hkerA2 : RingHom.ker (φA : (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) →+* C ⧸ maximalIdeal C ^ N) ≤ mT ^ 2 := by
    rw [hkerA, hmT, ← Ideal.map_pow]; exact Ideal.map_mono hker
  have hnil : IsNilpotent (RingHom.ker (φA : (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) →+* C ⧸ maximalIdeal C ^ N)) := by
    refine ⟨N, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    calc _ ≤ (mT ^ 2) ^ N := Ideal.pow_right_mono hkerA2 N
      _ ≤ mT ^ N := by rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega)
      _ = ⊥ := hmTN
  let ψ : C →ₐ[F] (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) :=
    Algebra.FormallySmooth.liftOfSurjective (Ideal.Quotient.mkₐ F (maximalIdeal C ^ N)) φA hφA_surj hnil
  have hψ : ∀ c, φA (ψ c) = Ideal.Quotient.mk _ c := fun c =>
    Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ c
  set J : Ideal (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) := Ideal.span (Set.range fun i => ψ (x i)) with hJ
  have hmT_gen : mT = Ideal.span (Set.range fun i => Ideal.Quotient.mk (mR ^ N)
      (algebraMap _ (LocalizationAtVariables (ResidueField C) n) (MvPolynomial.X i : MvPolynomial (Fin n) (ResidueField C)))) := by
    rw [hmT, hmR, maximalIdeal_localizationAtVariables_eq_span, Ideal.map_span, ← Set.range_comp]; rfl
  have hmTJ : mT ≤ J := by
    apply le_of_le_sup_sq mT J N hmTN
    refine le_trans hmT_gen.le ?_
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hd : Ideal.Quotient.mk (mR ^ N) (algebraMap _ (LocalizationAtVariables (ResidueField C) n)
        (MvPolynomial.X i : MvPolynomial (Fin n) (ResidueField C))) - ψ (x i) ∈
        RingHom.ker (φA : (LocalizationAtVariables (ResidueField C) n ⧸ mR ^ N) →+* C ⧸ maximalIdeal C ^ N) := by
      rw [RingHom.mem_ker, map_sub]
      change φA _ - φA (ψ (x i)) = 0
      rw [hψ, hφA, localizationToQuotientPow_X, sub_self]
    have e : Ideal.Quotient.mk (mR ^ N) (algebraMap _ (LocalizationAtVariables (ResidueField C) n)
        (MvPolynomial.X i : MvPolynomial (Fin n) (ResidueField C))) = ψ (x i) + (Ideal.Quotient.mk (mR ^ N)
        (algebraMap _ (LocalizationAtVariables (ResidueField C) n) (MvPolynomial.X i : MvPolynomial (Fin n) (ResidueField C))) - ψ (x i)) := by
      ring
    beta_reduce
    rw [SetLike.mem_coe, e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)) (Ideal.mem_sup_right (hkerA2 hd))
  have hJm : J = (maximalIdeal C).map ψ := by
    have h := congrArg (Ideal.map ψ) hxs
    rw [Ideal.map_span, ← Set.range_comp] at h
    rw [hJ, ← h]; rfl
  choose g hg using fun c : C => Ideal.Quotient.mk_surjective (I := mR ^ N) (ψ c)
  set Jg : Ideal (LocalizationAtVariables (ResidueField C) n) := Ideal.span ((s.image g : Finset _) : Set (LocalizationAtVariables (ResidueField C) n)) with hJg
  have hmapJg : Jg.map (Ideal.Quotient.mk (mR ^ N)) = (Ideal.span (s : Set C)).map ψ := by
    rw [hJg, Ideal.map_span, Ideal.map_span, Finset.coe_image, ← Set.image_comp]
    congr 1
    exact Set.image_congr fun c _ => hg c
  have hmRM : mR ^ M ≤ Jg ⊔ mR • mR ^ M := by
    intro a ha
    have h1 : Ideal.Quotient.mk (mR ^ N) a ∈ mT ^ M := by
      rw [hmT, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
    have h2 : mT ^ M ≤ Jg.map (Ideal.Quotient.mk (mR ^ N)) := by
      calc mT ^ M ≤ J ^ M := Ideal.pow_right_mono hmTJ M
        _ = ((maximalIdeal C) ^ M).map ψ := by rw [hJm, Ideal.map_pow]
        _ ≤ (Ideal.span (s : Set C)).map ψ := Ideal.map_mono hM
        _ = _ := hmapJg.symm
    have h3 : a ∈ (Jg.map (Ideal.Quotient.mk (mR ^ N))).comap (Ideal.Quotient.mk (mR ^ N)) := h2 h1
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at h3
    rw [Ideal.smul_eq_mul, ← pow_succ', ← hNdef]
    exact h3
  have hmRJg : mR ^ M ≤ Jg := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.maximalIdeal_le_jacobson _) hmRM
  have hmin : mR ∈ Jg.minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun q hq _ => ?_⟩
    · rw [hJg, Ideal.span_le]
      intro y hy
      rw [Finset.coe_image] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      have hcm : c ∈ maximalIdeal C := hsmin.1.2 (Ideal.subset_span hc)
      rw [SetLike.mem_coe, hmR, ← ker_evalZeroLocalization, RingHom.mem_ker, ← quotientPowToResidueField_localizationToQuotientPow hN σr hσr x hx, ← hφA, hg c, hψ, quotientPowToResidueField_mk,
        (residue_eq_zero_iff _).mpr hcm]
    · have := hq.1
      exact Ideal.IsPrime.le_of_pow_le (le_trans hmRJg hq.2)
  have hht : mR.height ≤ (s.image g).card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hTR := le_height_maximalIdeal_localizationAtVariables (ResidueField C) n
  have hc1 : (s.image g).card ≤ s.card := Finset.card_image_le
  have hc2 : (n : ℕ∞) ≤ s.card := le_trans hTR (le_trans hht (by exact_mod_cast hc1))
  have hc3 : ((s.card : ℕ) : ℕ∞) < n := by rw [hscard]; exact hlt
  exact absurd hc2 (not_le.mpr hc3)

theorem isRegularLocalRing_of_residueField_formallySmooth (F : Type*) [Field F] (C : Type v) [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [Algebra F C] [Algebra.FormallySmooth F C] [Algebra.FormallySmooth F (ResidueField C)] :
    IsRegularLocalRing C := by
  obtain ⟨x, hxs⟩ := exists_span_eq_maximalIdeal_of_spanFinrank C
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast spanFinrank_le_height_maximalIdeal_of_formallySmooth F C rfl x hxs

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity
