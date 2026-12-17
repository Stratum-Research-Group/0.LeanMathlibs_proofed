import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImagePointLocalRing
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

lemma eq_maximalIdeal_of_ne_bot {B : Type*} [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] {f : B}
    (hm : maximalIdeal B = Ideal.span {f}) (q : Ideal B) [q.IsPrime] (hq : q ≠ ⊥) : q = maximalIdeal B := by
  by_contra hne
  have hlt : q < maximalIdeal B := lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hne
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hfu : ¬ IsUnit f := by
    intro hu
    have : f ∈ maximalIdeal B := by rw [hm]; exact Ideal.mem_span_singleton_self f
    exact (mem_maximalIdeal f).1 this hu
  have h2 : (maximalIdeal B).height ≤ 1 := by rw [hm]; exact Ideal.height_span_singleton_le_one hfu
  have h3 : q.height ≠ 0 := fun h => hq (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have h4 : q.height + 1 ≤ 0 + 1 := by rw [zero_add]; exact h1.trans h2
  have h5 : q.height ≤ 0 := (ENat.add_le_add_iff_right (by simp)).1 h4
  exact h3 (nonpos_iff_eq_zero.1 h5)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_span_of_not_isUnitIn {x η : Subalgebra k K} (hxη : x ≤ η) (hspec : η ∈ spec x) [IsNoetherianRing η]
    [IsLocalRing η] {f : K} (hf : f ∈ η) (hmax : maximalIdeal η = Ideal.span {(⟨f, hf⟩ : η)})
    (f' : x) (hprime : (Ideal.span {f'}).IsPrime) (hf'0 : f' ≠ 0) (hf'η : ¬ IsUnitIn η (f' : K))
    (z : x) (hz : ¬ IsUnitIn η (z : K)) : z ∈ Ideal.span {f'} := by
  have hdom : IsDomain η := inferInstance
  obtain ⟨p, hp, hpm, -, hloc⟩ := NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hxη hspec
  let _ : Algebra x η := (Subalgebra.inclusion hxη).toRingHom.toAlgebra
  have hle : Ideal.span {f'} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact (hpm f').2 hf'η
  have hdisj : Disjoint (p.primeCompl : Set x) (Ideal.span {f'} : Set x) := by
    rw [Set.disjoint_left]; intro a ha hb; exact ha (hle hb)
  have hqp := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl η _ hprime hdisj
  have hq0 : (Ideal.span {f'}).map (algebraMap x η) ≠ ⊥ := by
    intro h
    have : algebraMap x η f' ∈ (Ideal.span {f'}).map (algebraMap x η) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self f')
    rw [h, Ideal.mem_bot] at this
    apply hf'0; apply Subtype.ext
    exact congrArg (fun w : η => (w : K)) this
  have hq := eq_maximalIdeal_of_ne_bot (B := η) hmax _ hq0
  have hzm : algebraMap x η z ∈ maximalIdeal η := by
    rw [mem_maximalIdeal, mem_nonunits_iff, ← NormalAffineChart.isUnitIn_iff_isUnit]; exact hz
  rw [← hq] at hzm
  have := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl η hprime hdisj
  rw [← this]
  exact hzm

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
