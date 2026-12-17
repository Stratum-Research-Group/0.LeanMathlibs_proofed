import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.SpanIdealLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def spanIdeal (A : Subalgebra k K) (S : Set K) : Ideal A := (Submodule.span A S).comap (Algebra.linearMap A K)

theorem mem_spanIdeal {A : Subalgebra k K} {S : Set K} (x : A) : x ∈ spanIdeal A S ↔ (x : K) ∈ spanIn A S := Iff.rfl

theorem exists_eq_div_of_mem_spanIn_localizationAt {A : Subalgebra k K} {Q : Ideal A} (hQ : Q.IsPrime) {S : Set K} (hS : S ⊆ A)
    (hSQ : ∀ s (hs : s ∈ S), (⟨s, hS hs⟩ : A) ∈ Q) {z : K} (hz : z ∈ spanIn (localizationAt A Q) S) :
    ∃ x ∈ Q, ∃ d : A, d ∉ Q ∧ z = x / d := by
  have h1 : (1 : A) ∉ Q := (Ideal.ne_top_iff_one Q).1 hQ.ne_top
  unfold spanIn at hz
  induction hz using Submodule.span_induction with
  | mem s hs => exact ⟨⟨s, hS hs⟩, hSQ s hs, 1, h1, by simp⟩
  | zero => exact ⟨0, Q.zero_mem, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, s, hs, rfl⟩ := hx
    obtain ⟨b, hb, t, ht, rfl⟩ := hy
    refine ⟨a * t + s * b, Q.add_mem (Q.mul_mem_right _ ha) (Q.mul_mem_left _ hb), s * t,
      fun h => (hQ.mem_or_mem h).elim hs ht, ?_⟩
    push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]
  | smul r x _ hx =>
    obtain ⟨a, ha, s, hs, rfl⟩ := hx
    obtain ⟨c, t, ht, e⟩ := (mem_localizationAt_iff hQ).1 r.2
    refine ⟨c * a, Q.mul_mem_left _ ha, t * s, fun h => (hQ.mem_or_mem h).elim ht hs, ?_⟩
    show (r : K) * ((a : K) / s) = _
    rw [e]; push_cast; rw [div_mul_div_comm]

theorem exists_pow_mem_spanIn_of_forall_mem_nonUnitsIn {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {S : Set K} (hS : S ⊆ A) {f : K}
    (hf : f ∈ localizationAt A P)
    (H : ∀ Q : Ideal A, Q.IsPrime → Q ≤ P → (∀ s (hs : s ∈ S), (⟨s, hS hs⟩ : A) ∈ Q) →
      f ∈ nonUnitsIn (localizationAt A Q)) :
    ∃ n : ℕ, f ^ n ∈ spanIn (localizationAt A P) S := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hP).1 hf
  have key : ∃ c : A, c ∉ P ∧ ∃ n : ℕ, c * a ^ n ∈ spanIdeal A S := by
    by_contra hne
    push Not at hne
    have hdis : Disjoint ((spanIdeal A S : Set A))
        ((P.primeCompl ⊔ Submonoid.powers a : Submonoid A) : Set A) := by
      rw [Set.disjoint_left]
      intro x hxI hxM
      obtain ⟨c, hc, y, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hxM
      exact hne c hc n hxI
    obtain ⟨Q, hQ, hIQ, hQd⟩ := Ideal.exists_le_prime_disjoint (spanIdeal A S) _ hdis
    have hQP : Q ≤ P := fun x hx => by
      by_contra hxP
      exact Set.disjoint_left.1 hQd hx (Submonoid.mem_sup_left (show x ∈ P.primeCompl from hxP))
    have haQ : a ∉ Q := fun h =>
      Set.disjoint_left.1 hQd h (Submonoid.mem_sup_right (Submonoid.mem_powers a))
    have hSQ : ∀ s (hs : s ∈ S), (⟨s, hS hs⟩ : A) ∈ Q := fun s hs =>
      hIQ ((mem_spanIdeal _).2 (Submodule.subset_span hs))
    have hbQ : b ∉ Q := fun h => hb (hQP h)
    obtain ⟨-, hnu⟩ := H Q hQ hQP hSQ
    apply hnu
    refine ⟨(mem_localizationAt_iff hQ).2 ⟨a, b, hbQ, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem haQ) (coe_ne_zero_of_not_mem hbQ), ?_⟩
    rw [inv_div]
    exact (mem_localizationAt_iff hQ).2 ⟨b, a, haQ, rfl⟩
  obtain ⟨c, hc, n, hn⟩ := key
  have hcb : c * b ^ n ∉ P := fun h =>
    (hP.mem_or_mem h).elim hc (fun h' => hb (hP.mem_of_pow_mem n h'))
  refine ⟨n, ?_⟩
  have e : ((a : K) / b) ^ n = ((c * b ^ n : A) : K)⁻¹ * ((c * a ^ n : A) : K) := by
    have h1 := coe_ne_zero_of_not_mem hc
    have h2 := coe_ne_zero_of_not_mem hb
    push_cast
    rw [div_pow]
    field_simp
  rw [e]
  exact mul_mem_submodule_of_mem (isUnitIn_localizationAt_of_not_mem hcb).2.2 (spanIn_mono (le_localizationAt A P) S ((mem_spanIdeal _).1 hn))

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.SpanIdealLocalization
