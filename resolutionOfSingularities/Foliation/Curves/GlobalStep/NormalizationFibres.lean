import Foliation.Curves.GlobalStep.NormalizationChart

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [Desingularization.PerfectBaseField k]

theorem localizationAt_maximal_mem_spec_normalizationIn {A y : Subalgebra k K} (hy : y ∈ spec A) (Ot : Subalgebra k L) (hOt : ∀ x, x ∈ Ot ↔ IsIntegral y x)
    (M : Ideal Ot) (hM : M.IsMaximal) : localizationAt Ot M ∈ spec (normalizationIn L A) ∧ SubringLiesOver (localizationAt Ot M) y := by
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hAy : A ≤ y := Localizations.le_of_mem_spec hy
  have hyl : IsLocalSubalgebra y := (hB.spec_iff.1 hy).1
  have hAO : normalizationIn L A ≤ Ot := fun x hx => (hOt x).2 (isIntegral_of_le_subalgebra' hAy (mem_normalizationIn.1 hx))
  have hOR : Ot ≤ localizationAt Ot M := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt Ot M
  have hyO : ∀ x ∈ y, algebraMap K L x ∈ Ot := fun x hx => (hOt _).2 (isIntegral_algebraMap_of_mem' hx)
  have hyU : ∀ x, IsUnitIn y x → IsUnitIn (localizationAt Ot M) (algebraMap K L x) := fun x hx =>
    Localizations.IsUnitIn.mono hOR (isUnitIn_algebraMap_of_subset hyO hx)
  refine ⟨hB.spec_iff.2 ⟨Localizations.isLocalSubalgebra_localizationAt hM.isPrime, hAO.trans hOR, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hM.isPrime).1 hx
    obtain ⟨s, hsA, hsU, hsa⟩ := exists_isUnitIn_mul_isIntegral hy ((hOt a).1 a.2)
    obtain ⟨t, htA, htU, htb⟩ := exists_isUnitIn_mul_isIntegral hy ((hOt b).1 b.2)
    have hs0 : algebraMap K L s ≠ 0 := (map_ne_zero _).2 hsU.2.1
    have ht0 : algebraMap K L t ≠ 0 := (map_ne_zero _).2 htU.2.1
    have hb0 : (b : L) ≠ 0 := coe_ne_zero_of_not_mem hb
    refine ⟨algebraMap K L t * (algebraMap K L s * a),
      (normalizationIn L A).mul_mem (mem_normalizationIn.2 (isIntegral_algebraMap_of_mem' htA)) (mem_normalizationIn.2 hsa),
      algebraMap K L s * (algebraMap K L t * b),
      (normalizationIn L A).mul_mem (mem_normalizationIn.2 (isIntegral_algebraMap_of_mem' hsA)) (mem_normalizationIn.2 htb),
      Localizations.IsUnitIn.mul (hyU s hsU) (Localizations.IsUnitIn.mul (hyU t htU) (isUnitIn_localizationAt hb)), ?_⟩
    field_simp
  · refine ⟨fun x hx => hOR (hyO x hx), fun x hx hxU hU => ?_⟩
    have hxO : algebraMap K L x ∈ Ot := hyO x hx
    have hxM : (⟨_, hxO⟩ : Ot) ∉ M := fun h => (Localizations.mem_iff_not_isUnitIn_localizationAt hM.isPrime _).1 h hU
    have hint : (subalgebraRingHom y Ot hyO).IsIntegral := subalgebraRingHom_isIntegral hyO (fun z hz => (hOt z).1 hz)
    have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' (subalgebraRingHom y Ot hyO) hint M
    haveI := Localizations.isLocalSubalgebra_iff_isLocalRing.1 hyl
    have heq := IsLocalRing.eq_maximalIdeal hmax
    have hxm : (⟨x, hx⟩ : y) ∈ IsLocalRing.maximalIdeal y := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Localizations.isUnitIn_coe_iff]; exact hxU
    rw [← heq, Ideal.mem_comap] at hxm
    exact hxM hxm

theorem exists_maximal_eq_localizationAt_of_subringLiesOver {A y : Subalgebra k K} (hy : y ∈ spec A) (Ot : Subalgebra k L)
    (hOt : ∀ x, x ∈ Ot ↔ IsIntegral y x) {R : Subalgebra k L} (hR : R ∈ spec (normalizationIn L A)) (hov : SubringLiesOver R y) :
    ∃ M : Ideal Ot, M.IsMaximal ∧ R = localizationAt Ot M := by
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hAy : A ≤ y := Localizations.le_of_mem_spec hy
  have hyl : IsLocalSubalgebra y := (hB.spec_iff.1 hy).1
  have hAO : normalizationIn L A ≤ Ot := fun x hx => (hOt x).2 (isIntegral_of_le_subalgebra' hAy (mem_normalizationIn.1 hx))
  obtain ⟨hRl, hRo⟩ := hB.spec_iff.1 hR
  have hOR : Ot ≤ R := by
    intro x hx
    obtain ⟨s, -, hsU, hs⟩ := exists_isUnitIn_mul_isIntegral hy ((hOt x).1 hx)
    have hsR := hov.isUnitIn_algebraMap hsU
    have e : x = (algebraMap K L s * x) * (algebraMap K L s)⁻¹ := by
      rw [mul_comm (algebraMap K L s) x, mul_assoc, mul_inv_cancel₀ hsR.2.1, mul_one]
    rw [e]; exact R.mul_mem (hRo.1 (mem_normalizationIn.2 hs)) hsR.2.2
  have hROt : IsLocalizationOf Ot R := ⟨hOR, fun x hx => by
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hRo.2 x hx
    exact ⟨a, hAO ha, b, hAO hb, hu, rfl⟩⟩
  refine ⟨Localizations.comapMaximalIdeal hOR hRl, ?_, Localizations.eq_localizationAt_comapMaximalIdeal hRl hROt⟩
  haveI := Localizations.isPrime_comapMaximalIdeal hOR hRl
  have hyO : ∀ x ∈ y, algebraMap K L x ∈ Ot := fun x hx => (hOt _).2 (isIntegral_algebraMap_of_mem' hx)
  have hint : (subalgebraRingHom y Ot hyO).IsIntegral := subalgebraRingHom_isIntegral hyO (fun z hz => (hOt z).1 hz)
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' (subalgebraRingHom y Ot hyO) hint _ ?_
  haveI := Localizations.isLocalSubalgebra_iff_isLocalRing.1 hyl
  have : (Localizations.comapMaximalIdeal hOR hRl).comap (subalgebraRingHom y Ot hyO) = IsLocalRing.maximalIdeal y := by
    ext x
    rw [Ideal.mem_comap, Localizations.mem_comapMaximalIdeal_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Localizations.isUnitIn_coe_iff]
    exact ⟨fun h h' => h (hov.isUnitIn_algebraMap h'), fun h => hov.2 x x.2 h⟩
  rw [this]; exact IsLocalRing.maximalIdeal.isMaximal y

theorem subringLiesOver_localizationAt_of_comap {A : Subalgebra k K} {B : Subalgebra k L} (h : ∀ x ∈ A, algebraMap K L x ∈ B)
    {p : Ideal A} (hp : p.IsPrime) {Q : Ideal B} (hQ : Q.IsPrime) (hQp : Q.comap (subalgebraRingHom A B h) = p) :
    SubringLiesOver (localizationAt B Q) (localizationAt A p) := by
  have hφ : ∀ a : A, a ∉ p → subalgebraRingHom A B h a ∉ Q := fun a ha hq => ha (hQp ▸ Ideal.mem_comap.2 hq)
  refine ⟨fun x hx => ?_, fun x hx hxU hU => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    rw [map_div₀]
    exact (mem_localizationAt_iff hQ).2 ⟨subalgebraRingHom A B h a, subalgebraRingHom A B h b, hφ b hb, rfl⟩
  · obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    have ha : a ∈ p := by by_contra ha; exact hxU (Localizations.isUnitIn_div_localizationAt hp ha hb)
    have haQ : subalgebraRingHom A B h a ∈ Q := by rw [← hQp] at ha; exact ha
    apply (Localizations.mem_iff_not_isUnitIn_localizationAt hQ _).1 haQ
    have hbU : IsUnitIn (localizationAt B Q) ((subalgebraRingHom A B h b : B) : L) := isUnitIn_localizationAt (hφ b hb)
    have hb0 : algebraMap K L (b : K) ≠ 0 := (map_ne_zero _).2 (coe_ne_zero_of_not_mem hb)
    have e : ((subalgebraRingHom A B h a : B) : L) = algebraMap K L ((a : K) / b) * (subalgebraRingHom A B h b : L) := by
      rw [subalgebraRingHom_coe, subalgebraRingHom_coe, map_div₀, div_mul_cancel₀ _ hb0]
    rw [e]; exact Localizations.IsUnitIn.mul hU hbU

theorem exists_away_neighbourhood_of_open_fibre [CharZero k] [FiniteDimensional K L] {A : Subalgebra k K} (hA : IsAffineChart A) {y : Subalgebra k K}
    (hy : y ∈ spec A) (Good : Subalgebra k L → Prop)
    (hopen : ∀ R ∈ spec (normalizationIn L A), Good R →
      ∃ f ∈ normalizationIn L A, IsUnitIn R f ∧ ∀ R' ∈ spec (away (normalizationIn L A) f), Good R')
    (hgood : ∀ R ∈ spec (normalizationIn L A), SubringLiesOver R y → Good R) :
    ∃ s ∈ A, IsUnitIn y s ∧ ∀ y' ∈ spec (away A s), ∀ R ∈ spec (normalizationIn L A), SubringLiesOver R y' → Good R := by
  classical
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hBc : IsAffineChart (normalizationIn L A) := isChart_normalizationIn hA
  obtain ⟨p, hp, rfl⟩ := hy
  have hAB : ∀ x ∈ A, algebraMap K L x ∈ normalizationIn L A := fun x hx => mem_normalizationIn.2 (isIntegral_algebraMap_of_mem' hx)
  letI : Algebra A (normalizationIn L A) := (subalgebraRingHom A (normalizationIn L A) hAB).toAlgebra
  haveI : Algebra.IsIntegral A (normalizationIn L A) := ⟨subalgebraRingHom_isIntegral hAB (fun z hz => mem_normalizationIn.1 hz)⟩
  let F : Set (normalizationIn L A) := {f | ∀ R' ∈ spec (away (normalizationIn L A) (f : L)), Good R'}
  by_cases h : (Ideal.span F).comap (algebraMap A (normalizationIn L A)) ≤ p
  · exfalso
    obtain ⟨Q, hIQ, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (Ideal.span F) h
    have hRs : localizationAt (normalizationIn L A) Q ∈ spec (normalizationIn L A) := ⟨Q, hQ, rfl⟩
    have hov := subringLiesOver_localizationAt_of_comap hAB hp hQ hQp
    obtain ⟨f, hfB, hfU, hf⟩ := hopen _ hRs (hgood _ hRs hov)
    have hfF : (⟨f, hfB⟩ : normalizationIn L A) ∈ F := hf
    exact (Localizations.mem_iff_not_isUnitIn_localizationAt hQ _).1 (hIQ (Ideal.subset_span hfF)) hfU
  · obtain ⟨s, hsI, hsp⟩ := SetLike.not_le_iff_exists.1 h
    refine ⟨s, s.2, isUnitIn_localizationAt hsp, ?_⟩
    intro y' hy' R hR hov
    have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem hsp
    have hy's : IsUnitIn y' s := by
      rw [(hB.away_chart hA s.2 hs0).2] at hy'; exact hy'.2
    have hRs := hov.isUnitIn_algebraMap hy's
    obtain ⟨hRl, hRo⟩ := hB.spec_iff.1 hR
    by_contra hne
    have hsub : F ⊆ Localizations.comapMaximalIdeal hRo.1 hRl := by
      intro f hf
      rw [SetLike.mem_coe, Localizations.mem_comapMaximalIdeal_iff]
      intro hfU
      apply hne
      exact hf R (by rw [(hB.away_chart hBc f.2 hfU.2.1).2]; exact ⟨hR, hfU⟩)
    have h2 := (Ideal.span_le.2 hsub) (Ideal.mem_comap.1 hsI)
    rw [Localizations.mem_comapMaximalIdeal_iff] at h2
    exact h2 hRs

end

end Foliation.Curves.GlobalStep
