import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousNonUnitsSpan
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem algebraMap_maximalIdeal_mem_nonUnitsIn (hb : ChartAxioms Λ) {p : ℕ} {m : ℕ} {t : Fin m → Λ}
    (hmax : maximalIdeal Λ = Ideal.span (insert (p : Λ) (Set.range t))) {R : Subalgebra Λ K} (hRl : IsLocalSubalgebra R)
    {J : Set K} (hJ : ∃ S : Set K, J = spanIn R S) (h1 : (1 : K) ∉ J) (hp : (p : K) ∈ J)
    (ht : ∀ i, algebraMap Λ K (t i) ∈ J) : ∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn R := by
  obtain ⟨S, rfl⟩ := hJ
  let Jπ : Ideal R := (Submodule.span R S).comap (Algebra.linearMap R K)
  have hle : Ideal.span (insert (p : Λ) (Set.range t)) ≤ Jπ.comap (algebraMap Λ R) := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · show ((algebraMap Λ R (p : Λ) : R) : K) ∈ Submodule.span R S
      rw [map_natCast]; push_cast; exact hp
    · exact ht i
  intro c hc
  rw [hmax] at hc
  have hcJ : algebraMap Λ K c ∈ spanIn R S := hle hc
  refine ⟨R.algebraMap_mem c, fun hu => h1 ?_⟩
  have := Submodule.smul_mem (Submodule.span R S) (⟨(algebraMap Λ K c)⁻¹, hu.2.2⟩ : R) hcJ
  have e : (⟨(algebraMap Λ K c)⁻¹, hu.2.2⟩ : R) • algebraMap Λ K c = 1 := by
    show (algebraMap Λ K c)⁻¹ * algebraMap Λ K c = 1
    exact inv_mul_cancel₀ hu.2.1
  rw [e] at this
  exact this

theorem exists_chart_localization_at_isMaximal_le (hb : ChartAxioms Λ) (hg : GradingProperties Λ) (hid : IdealSheafProperties Λ) {p : ℕ} {mt : ℕ} {t : Fin mt → Λ}
    (hO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ t) (hmax : maximalIdeal Λ = Ideal.span (insert (p : Λ) (Set.range t)))
    {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hsc1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (hFp : F.p = p) {W U : PointSpace Λ K} (hW : F.IsBlowupModel W)
    (hU : IsOpenSubspace U W) (hInv : F.G.IsCoveredByHomogeneousCharts U) {R : Subalgebra Λ K} (hRU : R ∈ U)
    (hs : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) (h1 : (1 : K) ∉ pullback F.X F.π R) (T : Set K) (hTf : T.Finite) (hTR : T ⊆ R) :
    ∃ (A1 : Subalgebra Λ K) (S0 : Set K) (m : Ideal A1), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A1 ∧ F.G.IsHomogeneous A1 ∧ R ∈ spec A1 ∧
      spec A1 ⊆ U ∧ S0 ⊆ A1 ∧ (∀ f ∈ S0, f ∈ F.G.pc 0) ∧ (∀ R' ∈ spec A1, pullback F.X F.π R' = spanIn R' S0) ∧
      m.IsMaximal ∧ localizationAt A1 m ≤ R ∧ R ∈ spec (localizationAt A1 m) ∧
      (∀ z ∈ spec (localizationAt A1 m), IsStrictNormalCrossingsPrincipal (pullback F.X F.π) z) ∧ T ⊆ localizationAt A1 m ∧ IsIntegralResidueField (localizationAt A1 m) ∧
      (∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn (localizationAt A1 m)) ∧ (1 : K) ∉ pullback F.X F.π (localizationAt A1 m) ∧
      ∀ P ∈ (Ideal.span {a : A1 | (a : K) ∈ S0}).minimalPrimes, P ≤ m → ∀ a ∈ P, (a : K) ∈ nonUnitsIn R := by
  classical
  obtain ⟨A1, hA1c, hA1i, hRA1, hA1U, S0, hS0A1, hS0deg, hS0gen⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.OpenFrame.exists_chart_pullback_eq_spanIn_piece_zero F hb hg hid (liesOver_space_of_isBlowupModel F hW) hU.1 hInv hRU
  obtain ⟨hA1N, -, -, hA1ft⟩ := hb.chart hA1c
  have hA1R : A1 ≤ R := (hb.spec_iff.1 hRA1).2.1
  obtain ⟨q, hq, hqU, hRq, -⟩ := hb.atPrime hA1R hRA1
  have hRl : IsLocalSubalgebra R := (hb.spec_iff.1 hRA1).1
  have hRW : R ∈ W := hU.1 hRU
  have hmR := algebraMap_maximalIdeal_mem_nonUnitsIn hb hmax hRl ⟨_, rfl⟩ h1 (by have := residueChar_mem_pullback_of_isBlowupModel F hW hRW; rwa [hFp] at this)
    (fun i => by
      obtain ⟨J, -, hWe⟩ := hW
      have h' := hRW
      rw [hWe] at h'
      obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h'
      exact Submodule.subset_span ⟨R0, hR0, hdom, hsc1 R0 hR0 i⟩)
  have hmq : ∀ c ∈ maximalIdeal Λ, algebraMap Λ A1 c ∈ q := fun c hc => (hqU _).2 (hmR c hc).2
  obtain ⟨A', hA'c, hRA', hA'sub⟩ := (hO K j F hsc1 W hW).2.2 R ⟨hRW, hs⟩
  obtain ⟨fs, hfsA, gs, hgsA, hfsR, hgsR, hfg⟩ := hb.refine hA1c hA'c hRA1 hRA'
  obtain ⟨fT, hfTA, hfTR, hTa⟩ := hb.spread hRA1 hTf hTR
  set I0 : Ideal A1 := Ideal.span {a : A1 | (a : K) ∈ S0} with hI0
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (R := A1) I0
  have hbad : ∀ P ∈ I0.minimalPrimes, ¬ P ≤ q → ∃ f ∈ P, f ∉ q := fun P _ hP => by
    by_contra h; push_neg at h; exact hP h
  choose! fP hfPP hfPq using hbad
  set Bad := hfin.toFinset.filter (fun P => ¬ P ≤ q) with hBad
  set F0 : A1 := ⟨fs, hfsA⟩ * ⟨fT, hfTA⟩ * ∏ P ∈ Bad, fP P with hF0
  have hfsq : (⟨fs, hfsA⟩ : A1) ∉ q := fun h => ((hqU _).1 h) hfsR
  have hfTq : (⟨fT, hfTA⟩ : A1) ∉ q := fun h => ((hqU _).1 h) hfTR
  have hprodq : (∏ P ∈ Bad, fP P) ∉ q := by
    intro h
    obtain ⟨P, hP, hPq'⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    have hP' := Finset.mem_filter.1 hP
    exact hfPq P (hfin.mem_toFinset.1 hP'.1) hP'.2 hPq'
  have hF0q : F0 ∉ q := by
    rw [hF0]
    intro h
    rcases hq.mem_or_mem h with h | h
    · rcases hq.mem_or_mem h with h | h
      · exact hfsq h
      · exact hfTq h
    · exact hprodq h
  haveI : Algebra.FiniteType Λ A1 := hA1ft
  obtain ⟨m, hm, hqm, hF0m⟩ := exists_isMaximal_le_not_mem q hmq F0 hF0q
  haveI := hm
  set x := localizationAt A1 m with hxdef
  have hxA1 : x ∈ spec A1 := ⟨m, hm.isPrime, rfl⟩
  have hA1x : A1 ≤ x := (hb.spec_iff.1 hxA1).2.1
  have hxR : x ≤ R := by rw [hRq]; exact localizationAt_le_of_le hqm
  have hunit : ∀ a : A1, a ∉ m → IsUnitIn x (a : K) := fun a ha => (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hm.isPrime a).2 ha
  have hnon : ∀ a : A1, a ∈ m → (a : K) ∈ nonUnitsIn x := fun a ha =>
    ⟨hA1x a.2, fun hu => ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hm.isPrime a).1 hu) ha⟩
  have hF0parts : (⟨fs, hfsA⟩ : A1) ∉ m ∧ (⟨fT, hfTA⟩ : A1) ∉ m ∧ (∏ P ∈ Bad, fP P) ∉ m := by
    refine ⟨fun h => hF0m ?_, fun h => hF0m ?_, fun h => hF0m ?_⟩
    · rw [hF0]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)
    · rw [hF0]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)
    · rw [hF0]; exact Ideal.mul_mem_left _ _ h
  refine ⟨A1, S0, m, hA1c, hA1i, hRA1, hA1U, hS0A1, hS0deg, hS0gen, hm, hxR,
    hb.mid hRA1 hA1x hxR, ?_, ?_, isIntegralResidueField_localizationAt hb hA1c m (fun c hc => hqm (hmq c hc)),
    fun c hc => hnon _ (hqm (hmq c hc)), ?_, ?_⟩
  · intro z hz
    have hfs0 : fs ≠ 0 := hfsR.2.1
    have hxfs : x ∈ spec (away A1 fs) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hfsA hfs0 hxA1 (hunit _ hF0parts.1)
    rw [hfg] at hxfs
    have hgs0 : gs ≠ 0 := hgsR.2.1
    have hxA' : x ∈ spec A' := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hgsA hgs0 hxfs).1
    exact (hA'sub (hb.trans hxA' hz)).2
  · have hfT0 : fT ≠ 0 := hfTR.2.1
    have hxfT : x ∈ spec (away A1 fT) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn hfTA hfT0 hxA1 (hunit _ hF0parts.2.1)
    exact fun f hf => (hb.spec_iff.1 hxfT).2.1 (hTa hf)
  · intro h1x
    rw [hS0gen x hxA1] at h1x
    have hsub : S0 ⊆ nonUnitsIn x := by
      intro s hsS
      have hsA : s ∈ A1 := hS0A1 hsS
      have hsR : s ∈ nonUnitsIn R := by
        refine ⟨hA1R hsA, fun hu => h1 ?_⟩
        rw [hS0gen R hRA1]
        have := Submodule.smul_mem (Submodule.span R S0) (⟨s⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hsS)
        have e : (⟨s⁻¹, hu.2.2⟩ : R) • s = 1 := by show s⁻¹ * s = 1; exact inv_mul_cancel₀ hu.2.1
        rw [e] at this; exact this
      exact hnon ⟨s, hsA⟩ (hqm ((hqU _).2 hsR.2))
    have hxl : IsLocalSubalgebra x := (hb.spec_iff.1 hxA1).1
    have h2 : spanIn x S0 ⊆ nonUnitsIn x := by
      rw [← hb.nonU_add hxl]
      exact Submodule.span_mono hsub
    exact (h2 h1x).2 ⟨x.one_mem, one_ne_zero, by rw [inv_one]; exact x.one_mem⟩
  · intro P hP hPm a haP
    by_cases hPq : P ≤ q
    · exact (hqU a).1 (hPq haP) |> fun h => ⟨hA1R a.2, h⟩
    · exfalso
      apply hF0parts.2.2
      have hPB : P ∈ Bad := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hP, hPq⟩
      rw [← Finset.mul_prod_erase Bad fP hPB]
      exact Ideal.mul_mem_right _ _ (hPm (hfPP P hP hPq))
end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
