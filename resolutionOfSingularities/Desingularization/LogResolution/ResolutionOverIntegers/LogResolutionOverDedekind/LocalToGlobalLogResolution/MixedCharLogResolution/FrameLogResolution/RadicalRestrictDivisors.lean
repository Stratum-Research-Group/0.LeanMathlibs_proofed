import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem memIdealCoe_mul_left {R : Subalgebra k K} {q : Ideal R} {a b : K} (ha : a ∈ R) (hb : MemIdealCoe q b) : MemIdealCoe q (a * b) :=
  ⟨mul_mem ha hb.1, q.mul_mem_left (⟨a, ha⟩ : R) hb.2⟩

theorem memIdealCoe_mul_right {R : Subalgebra k K} {q : Ideal R} {a b : K} (ha : MemIdealCoe q a) (hb : b ∈ R) : MemIdealCoe q (a * b) :=
  ⟨mul_mem ha.1 hb, q.mul_mem_right (⟨b, hb⟩ : R) ha.2⟩

theorem radicalIn_boundaryIdealWithDivisors_restrictDivisors_eq {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {S : Finset (Fin m)}
    {A : Subalgebra k K} [IsNoetherianRing A] {u w ea : K} (hu : u ∈ A) (hw : w ∈ A) (hea : ea ∈ A)
    (hw0 : w ≠ 0) (hea0 : ea ≠ 0) (hdiv : ∃ N : ℕ, u ^ N / ea ∈ A)
    (hB : ∀ R' ∈ spec A, π R' = spanIn R' {ea} ∧ radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R') = radicalIn R' {u * w})
    (hcomp : ∀ i, ∀ O ∈ D i, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ (1 : K) ∈ π O)
    (hspec : ∀ i, ∀ O ∈ D i, (∃ R' ∈ spec A, R' ≤ O) → O ∈ spec A)
    (hdisj : ∀ i ∈ S, ∀ k, k ∉ S → Disjoint (D i) (D k))
    (hrest : ∀ R' ∈ spec A, radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) R') = radicalIn R' {w})
    (hOF : ∀ j, j ∉ S → ∀ O ∈ D j, O ∈ spec A → u ∉ nonUnitsIn O) :
    ∀ R' ∈ spec A, radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) R') = radicalIn R' {u} := by
  intro R' hR'
  have hAR := le_of_mem_spec hR'
  have hu' : u ∈ R' := hAR hu
  have hw' : w ∈ R' := hAR hw
  have hπR : ∀ a ∈ π R', a ∈ R' := fun a ha => by
    rw [(hB R' hR').1] at ha; exact spanIn_subset (Set.singleton_subset_iff.2 (hAR hea)) ha
  ext f
  constructor
  · rintro ⟨hfR, n, hn⟩
    obtain ⟨P, hP, rfl⟩ := id hR'
    have : IsNoetherianRing (localizationAt A P) := isNoetherianRing_localizationAt hP
    refine ⟨hfR, ?_⟩
    have hrad : (⟨f, hfR⟩ : localizationAt A P) ∈ (Ideal.span {(⟨u, hu'⟩ : localizationAt A P)}).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro (q : Ideal (localizationAt A P)) hq
      have hqp : q.IsPrime := hq.1.1
      have huq : MemIdealCoe q u := ⟨hu', hq.1.2 (Ideal.mem_span_singleton_self _)⟩
      have hall : ∀ g ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D (localizationAt A P), MemIdealCoe q g := by
        intro g hg
        have hgR : g ∈ localizationAt A P :=
          spanIn_subset (by rintro x ⟨a, ha, b, hb, rfl⟩; exact mul_mem (hπR a ha) hb.1) hg
        have hg2 : g ∈ radicalIn (localizationAt A P) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D (localizationAt A P)) :=
          ⟨hgR, 1, by rw [pow_one]; exact Submodule.subset_span hg⟩
        rw [(hB _ hR').2] at hg2
        obtain ⟨_, k', hk'⟩ := hg2
        obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton_iff.1 hk'
        refine ⟨hgR, hqp.mem_of_pow_mem k' ?_⟩
        have e : (⟨g, hgR⟩ : localizationAt A P) ^ k' = ⟨c, hc⟩ * (⟨u, hu'⟩ * ⟨w, hw'⟩) :=
          Subtype.ext (by simp [hce, mul_assoc])
        rw [e]; exact q.mul_mem_left _ (q.mul_mem_right _ huq.2)
      have hfin : (∀ a ∈ π (localizationAt A P), ∀ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) (localizationAt A P),
          MemIdealCoe q (a * b)) → (⟨f, hfR⟩ : localizationAt A P) ∈ q := by
        intro hg
        have h1 : ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) (localizationAt A P), MemIdealCoe q y :=
          memIdealCoe_of_mem_spanIn q (by rintro x ⟨a, ha, b, hb, rfl⟩; exact hg a ha b hb)
        obtain ⟨h2, h3⟩ := memIdealCoe_of_mem_spanIn q h1 _ hn
        exact hqp.mem_of_pow_mem n h3
      by_cases hA : ∀ a ∈ π (localizationAt A P), MemIdealCoe q a
      · exact hfin (fun a ha b hb => memIdealCoe_mul_right (hA a ha) hb.1)
      push Not at hA
      obtain ⟨a₀, ha₀, ha₀q⟩ := hA
      by_cases hBq : ∀ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) (localizationAt A P), MemIdealCoe q b
      · exact hfin (fun a ha b hb => memIdealCoe_mul_left (hπR a ha) (hBq b hb))
      push Not at hBq
      obtain ⟨b₀, hb₀, hb₀q⟩ := hBq
      exfalso
      have hc : ∀ c ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) (localizationAt A P),
          MemIdealCoe q c := by
        intro c hc
        have hbc : b₀ * c ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D (localizationAt A P) := by
          refine ⟨mul_mem hb₀.1 hc.1, fun O hO hle => ?_⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hO
          by_cases his : i ∈ S
          · rw [mul_comm]; exact mul_mem_nonUnitsIn (hle hc.1) (hb₀.2 O (mem_iUnion_restrictDivisors_iff.2 ⟨i, his, hi⟩) hle)
          · exact mul_mem_nonUnitsIn (hle hb₀.1) (hc.2 O (mem_biUnion_compl_iff.2 ⟨i, his, hi⟩) hle)
        obtain ⟨h1, h2⟩ := hall (a₀ * (b₀ * c)) (Submodule.subset_span ⟨a₀, ha₀, b₀ * c, hbc, rfl⟩)
        refine ⟨hc.1, ?_⟩
        have e : (⟨a₀ * (b₀ * c), h1⟩ : localizationAt A P) =
            ⟨a₀, hπR a₀ ha₀⟩ * (⟨b₀, hb₀.1⟩ * ⟨c, hc.1⟩) := rfl
        rw [e] at h2
        rcases hqp.mem_or_mem h2 with h | h
        · exact absurd ⟨_, h⟩ ha₀q
        rcases hqp.mem_or_mem h with h | h
        · exact absurd ⟨_, h⟩ hb₀q
        · exact h
      have hwrad : w ∈ radicalIn (localizationAt A P)
          (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) (localizationAt A P)) := by
        rw [hrest _ hR']
        exact ⟨hw', 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
      obtain ⟨_, nw, hnw⟩ := hwrad
      refine false_of_common_nonUnitsIn_subset_minimalPrime hAR hu' hw' hw0 {O | (∃ j, j ∉ S ∧ O ∈ D j) ∧ localizationAt A P ≤ O} ?_ q hq ?_
      · rintro O ⟨⟨j, hj, hOj⟩, hle⟩
        have hdvr := (hcomp j O hOj).1
        have hOs : O ∈ spec A := hspec j O hOj ⟨_, hR', hle⟩
        refine ⟨hdvr, hOs, hle, ?_, hOF j hj O hOj hOs⟩
        have hsp : spanIn (localizationAt A P)
            (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) (localizationAt A P)) ⊆ nonUnitsIn O :=
          spanIn_subset_nonUnitsIn_of_le hle (mem_or_inv_mem_of_isDVRSubalgebra hdvr) (fun x hx => hx.2 O (mem_biUnion_compl_iff.2 ⟨j, hj, hOj⟩) hle)
        exact mem_nonUnitsIn_of_pow_mem (hle hw') (hsp hnw)
      · intro x hx
        exact (hc x ⟨x.2, fun O hO hle => hx O ⟨mem_biUnion_compl_iff.1 hO, hle⟩⟩).2
    obtain ⟨m', hm'⟩ := hrad
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm'
    refine ⟨m', mem_spanIn_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
    have := congrArg Subtype.val ha
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
    rw [← this]
  · rintro ⟨hfR, n, hn⟩
    obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton_iff.1 hn
    obtain ⟨N, hN⟩ := hdiv
    have hg : u ^ N / ea * u ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) R' := by
      refine ⟨mul_mem (hAR hN) hu', fun O hO hle => ?_⟩
      obtain ⟨i, hi, hOi⟩ := mem_iUnion_restrictDivisors_iff.1 hO
      exact mul_mem_nonUnitsIn (hle (hAR hN))
        (mem_nonUnitsIn_and_isUnitIn_of_mem_divisor hu hw hea hB hcomp hdisj hrest hi hOi (hspec i O hOi ⟨R', hR', hle⟩)).1
    have hmem : u ^ (N + 1) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) R' := by
      refine Submodule.subset_span ⟨ea, ?_, _, hg, ?_⟩
      · rw [(hB R' hR').1]; exact Submodule.subset_span (Set.mem_singleton _)
      · field_simp; ring
    refine ⟨hfR, n * (N + 1), ?_⟩
    have := Submodule.smul_mem (Submodule.span R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) R'))
      (⟨c ^ (N + 1), pow_mem hc _⟩ : R') (Submodule.subset_span hmem)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    change f ^ (n * (N + 1)) ∈ Submodule.span R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.restrictDivisors D S) R')
    rw [pow_mul, hce, mul_pow]
    exact this

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
