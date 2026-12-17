import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.UnitWeightDivisibility
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mem_ideal_span_of_mem_span {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ Submodule.span R S) :
    ∃ y ∈ Ideal.span {z : R | (z : K) ∈ S}, (y : K) = x := by
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨⟨x, hS h⟩, Ideal.subset_span h, rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, rfl⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨c * a, Ideal.mul_mem_left _ _ ha, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    rfl
end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem exists_pow_mul_mem_span_of_mem_span_away [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {T : K''} (hT : T ≠ 0) {E : Subalgebra k K''} {s : K''}
    (hsE : s ∈ weightZeroPart (K' := K') E) (hs0 : s ≠ 0) {S : Set K''} {x : K''}
    (hx : x ∈ Submodule.span (weightZeroPart (K' := K') (away E s)) S) :
    ∃ n : ℕ, s ^ n * x ∈ Submodule.span (weightZeroPart (K' := K') E) S := by
  have hsw := ((mem_weightZeroPart_iff (T := T)).1 hsE)
  have hE := weightZeroPart_le (K' := K') E
  have hml : ∀ {a y : K''}, a ∈ weightZeroPart (K' := K') E →
      y ∈ Submodule.span (weightZeroPart (K' := K') E) S → a * y ∈ Submodule.span (weightZeroPart (K' := K') E) S :=
    fun ha hy => Submodule.smul_mem _ (⟨_, ha⟩ : weightZeroPart (K' := K') E) hy
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨0, by simpa using Submodule.subset_span h⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : s ^ (n + m) * (x + y) = s ^ m * (s ^ n * x) + s ^ n * (s ^ m * y) := by ring
    rw [e]
    exact add_mem (hml ((weightZeroPart (K' := K') E).pow_mem hsE m) hn)
      (hml ((weightZeroPart (K' := K') E).pow_mem hsE n) hm)
  | smul c x _ hx =>
    obtain ⟨n, hn⟩ := hx
    have hc := (mem_weightZeroPart_iff (T := T)).1 c.2
    obtain ⟨m, hm⟩ := (hB.mem_away (hE hsE) hs0).1 hc.1
    have hcw : HasWeight (K' := K') T 0 (s ^ m * c) :=
      hasWeight_congr (by ring) (hasWeight_mul hT (hasWeight_pow hsw.2 m) hc.2)
    refine ⟨m + n, ?_⟩
    change s ^ (m + n) * ((c : K'') * x) ∈ _
    have e : s ^ (m + n) * ((c : K'') * x) = (s ^ m * c) * (s ^ n * x) := by ring
    rw [e]
    exact hml ((mem_weightZeroPart_iff (T := T)).2 ⟨hm, hcw⟩) hn

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
