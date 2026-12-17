import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.MonomialQuotientCongrDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions NNReal

universe u w

namespace PrimePowerValues

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem valueEqOneOrPowLe_prod_pow_of_prime {C : Type w} [CommRing C] [IsDomain C] {ι : Type} [Fintype ι] (x : ι → C) (α : ι → ℕ)
    (hx : ∀ i, Prime (x i) ∨ IsUnit (x i)) (i : ι) (hpi : Prime (x i)) [(Ideal.span {x i}).IsPrime]
    (hfq : (∏ j, x j ^ α j) ∈ Ideal.span {x i})
    (V : PerfectCompleteValuation p O) (φ : C →+* O) (hφ0 : φ (∏ j, x j ^ α j) ≠ 0)
    (hiff : ∀ d : C, (algebraMap C (Localization.AtPrime (Ideal.span {x i})) d ∈
        Ideal.span {algebraMap C (Localization.AtPrime (Ideal.span {x i})) (∏ j, x j ^ α j)} ↔
        φ d ∈ Ideal.span {φ (∏ j, x j ^ α j)})) :
    ValueEqOneOrPowLe V φ (∏ j, x j ^ α j) (∑ j, α j) := by
  set q := Ideal.span {x i}
  set L := Localization.AtPrime q
  set f := ∏ j, x j ^ α j
  intro c
  by_cases hc : x i ∣ c
  · right
    have hdiv : ∀ j, algebraMap C L (x j) ∣ algebraMap C L (x i) := by
      intro j
      by_cases hj : x j ∈ q
      · apply map_dvd
        rcases hx j with h | h
        · obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hj
          rcases h.irreducible.isUnit_or_isUnit hu with h1 | h1
          · exact absurd h1 hpi.not_isUnit
          · exact ⟨(h1.unit⁻¹ : Cˣ), by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
        · exact absurd (Ideal.eq_top_of_isUnit_mem _ hj h) (Ideal.IsPrime.ne_top inferInstance)
      · exact ((IsLocalization.AtPrime.isUnit_to_map_iff L q (x j)).mpr hj).dvd
    have hL : algebraMap C L (c ^ (∑ j, α j)) ∈ Ideal.span {algebraMap C L f} := by
      rw [Ideal.mem_span_singleton]
      have h1 : algebraMap C L f ∣ algebraMap C L (x i) ^ (∑ j, α j) := by
        simp only [f, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => pow_dvd_pow_of_dvd (hdiv j) _
      exact h1.trans (by rw [map_pow]; exact pow_dvd_pow_of_dvd (map_dvd _ hc) _)
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ((hiff _).mp hL)
    rw [← map_pow V.v, ← map_pow φ c, ← hz, map_mul]
    exact mul_le_of_le_one_left' (V.le_one z)
  · left
    have hcq : ∀ n : ℕ, c ^ n ∈ q.primeCompl := fun n hn =>
      hc (Ideal.mem_span_singleton.mp ((Ideal.IsPrime.mem_of_pow_mem inferInstance n hn)))
    have hfL : ¬ IsUnit (algebraMap C L f) := by
      rw [IsLocalization.AtPrime.isUnit_to_map_iff L q f]
      exact fun h => h hfq
    have hlt : ∀ n : ℕ, V.v (φ f) < V.v (φ c) ^ n := by
      intro n
      by_contra hle
      have hd := V.dvd_of_le (φ (c ^ n)) (φ f) (by rw [map_pow, map_pow]; exact not_lt.mp hle)
      rw [← Ideal.mem_span_singleton, ← hiff, Ideal.mem_span_singleton] at hd
      exact hfL (isUnit_of_dvd_unit hd ((IsLocalization.AtPrime.isUnit_to_map_iff L q _).mpr (hcq n)))
    have hpos : 0 < V.v (φ f) := by
      exact pos_iff_ne_zero.mpr fun h => hφ0 (V.eq_zero _ h)
    refine le_antisymm (V.le_one _) (not_lt.mp fun h1 => ?_)
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos h1
    exact absurd hn (not_lt.mpr (hlt n).le)

end PrimePowerValues

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
