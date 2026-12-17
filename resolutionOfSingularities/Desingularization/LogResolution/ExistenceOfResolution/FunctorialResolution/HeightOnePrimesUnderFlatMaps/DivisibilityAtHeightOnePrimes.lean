import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.KrullAndNormalityConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DivisibilityAtHeightOnePrimes
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.dvd_of_dvd_at_height_one_primes : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DvdOfDvdAtHeightOnePrimes.{u} := by
  intro B _ _ _ _ b x hb h
  by_contra hbx
  let M := B ⧸ Ideal.span {b}
  have key : ∀ y : B, (Submodule.Quotient.mk y : M) = 0 ↔ b ∣ y := by
    intro y
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  have hx0 : (Submodule.Quotient.mk x : M) ≠ 0 := fun h0 => hbx ((key x).mp h0)
  obtain ⟨P, hPa, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ hx0
  obtain ⟨hPp, ybar, hPy⟩ := (isAssociatedPrime_iff).mp hPa
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
  have hmemP : ∀ r, r ∈ P ↔ b ∣ r * y := by
    intro r
    rw [hPy, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      key, smul_eq_mul]
  have hmemI : ∀ r, b ∣ r * x → r ∈ P := fun r hr => hle (by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul, key,
      smul_eq_mul]
    exact hr)
  have hy : ¬ b ∣ y := fun hd =>
    hPp.ne_top ((Ideal.eq_top_iff_one _).mpr ((hmemP 1).mpr (by simpa using hd)))
  have hbP : b ∈ P := (hmemP b).mpr (dvd_mul_right b y)
  have hP1 : P.height = 1 := by
    by_cases hcase : ∀ r ∈ P, ∀ e, r * y = b * e → e ∈ P
    · exfalso
      let K := FractionRing B
      let u : K := algebraMap B K y / algebraMap B K b
      have hbK : algebraMap B K b ≠ 0 :=
        fun h0 => hb (IsFractionRing.injective B K (by rw [h0, map_zero]))
      let N : Submodule B K := Submodule.map (Algebra.linearMap B K) P
      have hN : N ≠ ⊥ := by
        intro h0
        have : algebraMap B K b ∈ N := Submodule.mem_map.mpr ⟨b, hbP, rfl⟩
        rw [h0, Submodule.mem_bot] at this
        exact hbK this
      have hN' : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian P)
      have hu : ∀ n ∈ N, u • n ∈ N := by
        intro n hn
        obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hn
        obtain ⟨e, he⟩ := (hmemP r).mp hr
        refine Submodule.mem_map.mpr ⟨e, hcase r hr e he, ?_⟩
        simp only [Algebra.linearMap_apply, smul_eq_mul, u]
        rw [div_mul_eq_mul_div, eq_div_iff hbK, ← map_mul, ← map_mul, mul_comm y r, he]
        congr 1
        ring
      have hint : IsIntegral B u := isIntegral_of_smul_mem_submodule N hN hN' u hu
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      apply hy
      refine ⟨z, IsFractionRing.injective B K ?_⟩
      rw [map_mul, ← (eq_div_iff hbK).mp hz, mul_comm]
    · push Not at hcase
      obtain ⟨r, hrP, e, hre, heP⟩ := hcase
      have hmin : P ∈ (Ideal.span {r}).minimalPrimes := by
        refine ⟨⟨hPp, (Ideal.span_singleton_le_iff_mem P).mpr hrP⟩, fun Q hQ hQP => ?_⟩
        obtain ⟨hQp, hrQ⟩ := hQ
        intro r' hr'P
        obtain ⟨e', he'⟩ := (hmemP r').mp hr'P
        have hee : e * r' = r * e' := by
          apply mul_left_cancel₀ hb
          linear_combination (-r') * hre + r * he'
        have hmem : e * r' ∈ Q := by
          rw [hee]
          exact Ideal.mul_mem_right _ _ ((Ideal.span_singleton_le_iff_mem Q).mp hrQ)
        exact (hQp.mem_or_mem hmem).resolve_left fun heQ => heP (hQP heQ)
      refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hmin) ?_
      rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro h0
      rw [h0, Ideal.mem_bot] at hbP
      exact hb hbP
  obtain ⟨t, htP, htx⟩ := h P hPp hP1
  exact htP (hmemI t htx)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DivisibilityAtHeightOnePrimes
