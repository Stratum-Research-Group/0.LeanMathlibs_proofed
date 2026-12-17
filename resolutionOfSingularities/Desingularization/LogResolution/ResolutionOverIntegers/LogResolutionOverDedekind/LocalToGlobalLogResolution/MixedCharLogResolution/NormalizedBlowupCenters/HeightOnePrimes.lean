import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.HeightOneIntersection
universe u

namespace HeightOne

open IsLocalRing

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

theorem height_eq_one_of_mul_eq_mul (P : Ideal R) [hP : P.IsPrime] (g u : R) (hg : g ∈ P)
    (hg0 : g ≠ 0) (hu : u ∉ P) (t : R → R) (ht : ∀ h ∈ P, u * h = t h * g) : P.height = 1 := by
  let Rp := Localization.AtPrime P
  have hmax : maximalIdeal Rp = Ideal.span {algebraMap R Rp g} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro h hh
      have hunit : IsUnit (algebraMap R Rp u) :=
        IsLocalization.map_units Rp (⟨u, hu⟩ : P.primeCompl)
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨hunit.unit⁻¹ * algebraMap R Rp (t h), ?_⟩
      rw [mul_assoc, ← map_mul, ← ht h hh, map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hg
  have hnf : ¬ IsField Rp := by
    rw [isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (IsLocalization.injective Rp P.primeCompl_le_nonZeroDivisors)).mpr hg0
  have hdvr : IsDiscreteValuationRing Rp :=
    ((IsDiscreteValuationRing.TFAE Rp hnf).out 1 5).mpr (⟨⟨_, hmax⟩⟩ : (maximalIdeal Rp).IsPrincipal)
  have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height P Rp
  rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at h1
  exact_mod_cast h1.symm

theorem height_eq_one_of_eq_colon_span [IsIntegrallyClosed R] (F : Type u) [Field F] [Algebra R F]
    [IsFractionRing R F] (b c : R) (hb : b ≠ 0) (hc : c ∉ Ideal.span {b}) (P : Ideal R)
    [P.IsPrime] (hPc : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {b}) : P.height = 1 := by
  have hex : ∀ h ∈ P, ∃ t, h * c = b * t := fun h hh => by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp ((hPc h).mp hh)
    exact ⟨t, by rw [← ht, mul_comm]⟩
  choose! t ht using hex
  have hbP : b ∈ P := (hPc b).mpr (Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩)
  by_cases hA : ∀ h ∈ P, t h ∈ P
  · exfalso
    have hb' : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
    set y := algebraMap R F c / algebraMap R F b with hydef
    have hy : ∀ h ∈ P, y * algebraMap R F h = algebraMap R F (t h) := by
      intro h hh
      rw [div_mul_eq_mul_div, div_eq_iff hb', ← map_mul, ← map_mul, mul_comm c, ht h hh, mul_comm]
    let N : Submodule R F := Submodule.map (Algebra.linearMap R F) P
    have hN : N ≠ ⊥ := fun h0 => hb' (by
      have hmem : algebraMap R F b ∈ N := ⟨b, hbP, rfl⟩
      rw [h0] at hmem
      exact (Submodule.mem_bot R).mp hmem)
    have hNfg : N.FG := (IsNoetherian.noetherian P).map _
    have hint : IsIntegral R y := isIntegral_of_smul_mem_submodule N hN hNfg y (by
      rintro n ⟨h, hh, rfl⟩
      refine ⟨t h, hA h hh, ?_⟩
      show algebraMap R F (t h) = y * algebraMap R F h
      rw [hy h hh])
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    apply hc
    rw [Ideal.mem_span_singleton']
    refine ⟨r, IsFractionRing.injective R F ?_⟩
    rw [map_mul, hr, hydef, div_mul_cancel₀ _ hb']
  · push Not at hA
    obtain ⟨g, hg, hu⟩ := hA
    have hg0 : g ≠ 0 := by
      rintro rfl
      have h0 := ht 0 hg
      rw [zero_mul, eq_comm, mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hb h0
      · exact hu (by rw [h0]; exact P.zero_mem)
    refine height_eq_one_of_mul_eq_mul P g (t g) hg hg0 hu t ?_
    intro h hh
    apply mul_left_cancel₀ hb
    linear_combination (-h) * ht g hg + g * ht h hh

end HeightOne

theorem mem_range_algebraMap_of_forall_height_eq_one (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F] (x : F)
    (hx : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ a b : R, b ∉ p ∧ x * algebraMap R F b = algebraMap R F a) :
    ∃ a : R, x = algebraMap R F a := by
  by_contra hxR
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb0
  have ha : a ∉ Ideal.span {b} := by
    intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    exact hxR ⟨r, by rw [← hr, map_mul, mul_div_cancel_right₀ _ hb']⟩
  have hm : (Ideal.Quotient.mk (Ideal.span {b}) a : R ⧸ Ideal.span {b}) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hm
  obtain ⟨hPp, z, hz⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hPc : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {b} := by
    intro r
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  have hc : c ∉ Ideal.span {b} := fun h =>
    hPp.ne_top ((Ideal.eq_top_iff_one P).mpr ((hPc 1).mpr (by rwa [one_mul])))
  have h1 := HeightOne.height_eq_one_of_eq_colon_span F b c hb0 hc P hPc
  obtain ⟨a', b', hb'P, hab⟩ := hx P hPp h1
  apply hb'P
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton']
  refine ⟨a', IsFractionRing.injective R F ?_⟩
  rw [map_mul, map_mul, ← hab, div_mul_eq_mul_div, div_mul_cancel₀ _ hb', mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.HeightOneIntersection
