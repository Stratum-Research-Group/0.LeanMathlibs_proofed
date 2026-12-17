import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.KrullDimQuotientBound
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
open scoped BigOperators
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isLocalRing_localizationAt {B : Subalgebra k K} (q : Ideal B) [q.IsPrime] : IsLocalRing (localizationAt B q) := by
  letI := (toLocalization B q).toAlgebra
  have := isLocalization_localizationAt B q
  exact IsLocalization.AtPrime.isLocalRing (localizationAt B q) q

theorem isNoetherianRing_localizationAt {B : Subalgebra k K} [IsNoetherianRing B] (q : Ideal B) [q.IsPrime] :
    IsNoetherianRing (localizationAt B q) := by
  letI := (toLocalization B q).toAlgebra
  have := isLocalization_localizationAt B q
  exact IsLocalization.isNoetherianRing q.primeCompl (localizationAt B q) inferInstance

theorem isHomogeneous_prod_pow {n : ℕ} (G : TorusGrading k K n) {s : ℕ} (b : Fin s → K) (hb : ∀ i, IsHomogeneous G (b i)) (α : Fin s → ℕ) :
    IsHomogeneous G (∏ i, b i ^ α i) := by
  classical
  have hpow : ∀ (x : K), IsHomogeneous G x → ∀ m : ℕ, IsHomogeneous G (x ^ m) := by
    intro x ⟨l, hl⟩ m
    induction m with
    | zero => exact ⟨0, by simpa using G.one⟩
    | succ m ih =>
      obtain ⟨l', hl'⟩ := ih
      exact ⟨l' + l, by rw [pow_succ]; exact G.mul _ _ _ _ hl' hl⟩
  have key : ∀ t : Finset (Fin s), IsHomogeneous G (∏ i ∈ t, b i ^ α i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simpa using G.one⟩
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      obtain ⟨l1, h1⟩ := hpow _ (hb a) (α a)
      obtain ⟨l2, h2⟩ := ih
      exact ⟨l1 + l2, G.mul _ _ _ _ h1 h2⟩
  exact key Finset.univ

theorem exists_homogeneous_decomposition_mem_of_mem {n : ℕ} (G : TorusGrading k K n) {B : Subalgebra k K} (hB : G.IsHomogeneous B) {q0 : Ideal B}
    (hsum : ∀ (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → B), (∀ l ∈ s, (c l : K) ∈ G.pc l) →
      ∑ l ∈ s, c l ∈ q0 → ∀ l ∈ s, c l ∈ q0) (b : B) (hb : b ∈ q0) :
    ∃ c : (Fin n → ℤ) →₀ K, ∃ hcB : ∀ l, c l ∈ B, (∀ l, c l ∈ G.pc l) ∧ (∀ l, (⟨c l, hcB l⟩ : B) ∈ q0) ∧
      (b : K) = c.sum (fun _ y => y) := by
  classical
  obtain ⟨c, hc, hbc⟩ := exists_homogeneous_decomposition G hB b
  refine ⟨c, fun l => (hc l).2, fun l => (hc l).1, fun l => ?_, hbc⟩
  by_cases hl : l ∈ c.support
  · have e : b = ∑ m ∈ c.support, (⟨c m, (hc m).2⟩ : B) := Subtype.ext (by rw [hbc]; simp [Finsupp.sum])
    let c' : (Fin n → ℤ) → B := fun m => if h : c m ∈ B then ⟨c m, h⟩ else 0
    have hc' : ∀ m, c' m = ⟨c m, (hc m).2⟩ := fun m => by simp [c', (hc m).2]
    have hs : ∑ m ∈ c.support, c' m ∈ q0 := by
      rw [Finset.sum_congr rfl (fun m _ => hc' m), ← e]; exact hb
    have h := hsum c.support c' (fun m _ => by rw [hc' m]; exact (hc m).1) hs l hl
    rwa [hc' l] at h
  · have h0 : c l = 0 := Finsupp.notMem_support_iff.1 hl
    have e : (⟨c l, (hc l).2⟩ : B) = 0 := Subtype.ext (by simpa using h0)
    rw [e]; exact q0.zero_mem

theorem mk_mem_maximalIdeal_quotient_iff {R : Type*} [CommRing R] [IsLocalRing R] (Q : Ideal R) [IsLocalRing (R ⧸ Q)]
    (hQ : Q ≤ maximalIdeal R) (r : R) :
    Ideal.Quotient.mk Q r ∈ maximalIdeal (R ⧸ Q) ↔ r ∈ maximalIdeal R := by
  constructor
  · intro h
    by_contra hr
    have hu : IsUnit r := by simpa [mem_maximalIdeal, mem_nonunits_iff] using hr
    exact (mem_maximalIdeal _).1 h (hu.map _)
  · intro hr h
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 h
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : r * s - 1 ∈ Q := by
      rw [← Ideal.Quotient.eq, map_mul, map_one]; exact hy
    have h2 : (1 : R) ∈ maximalIdeal R := by
      have h3 := (maximalIdeal R).sub_mem (Ideal.mul_mem_right s _ hr) (hQ h1)
      simpa using h3
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h2)

theorem mem_span_range_iff_mem_spanIn {R : Subalgebra k K} {N : ℕ} (F : Fin N → R) (t : R) :
    t ∈ Ideal.span (Set.range F) ↔ (t : K) ∈ spanIn R (Set.range fun i => (F i : K)) := by
  rw [mem_ideal_span_iff_mem_spanIn, ← Set.range_comp]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
