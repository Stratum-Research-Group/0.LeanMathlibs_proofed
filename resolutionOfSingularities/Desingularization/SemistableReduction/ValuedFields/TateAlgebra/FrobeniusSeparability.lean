import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IndependentFamilies
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

open Polynomial

section
variable {E : Type u} [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP E p] {L0 Kc : Subfield E}
  {A : Subring E}

lemma clear_denominators (hint : ∀ a ∈ A, IsIntegral L0 a)
    (hclear : ∀ l ∈ L0, ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * l ∈ A)
    {n : ℕ} (z : Fin n → E) (hz : ∀ i, z i ∈ A) {x : E}
    (hx : x ∈ IntermediateField.adjoin L0 (Set.range z)) :
    ∃ g, g ∈ L0 ∧ g ∈ A ∧ g ≠ 0 ∧ g * x ∈ A := by
  have halg : ∀ y ∈ Set.range z, IsAlgebraic L0 y := by
    rintro _ ⟨i, rfl⟩
    exact (hint _ (hz i)).isAlgebraic
  have hx' : x ∈ Algebra.adjoin L0 (Set.range z) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hx
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨1, L0.one_mem, A.one_mem, one_ne_zero, by rw [one_mul]; exact hz i⟩
  | algebraMap l => exact hclear l l.2
  | add x y _ _ hx hy =>
    obtain ⟨g1, h1L, h1A, h10, h1x⟩ := hx
    obtain ⟨g2, h2L, h2A, h20, h2y⟩ := hy
    refine ⟨g1 * g2, L0.mul_mem h1L h2L, A.mul_mem h1A h2A, mul_ne_zero h10 h20, ?_⟩
    have e : g1 * g2 * (x + y) = g2 * (g1 * x) + g1 * (g2 * y) := by ring
    rw [e]
    exact A.add_mem (A.mul_mem h2A h1x) (A.mul_mem h1A h2y)
  | mul x y _ _ hx hy =>
    obtain ⟨g1, h1L, h1A, h10, h1x⟩ := hx
    obtain ⟨g2, h2L, h2A, h20, h2y⟩ := hy
    refine ⟨g1 * g2, L0.mul_mem h1L h2L, A.mul_mem h1A h2A, mul_ne_zero h10 h20, ?_⟩
    have e : g1 * g2 * (x * y) = (g1 * x) * (g2 * y) := by ring
    rw [e]
    exact A.mul_mem h1x h2y

lemma frobenius_mem {n : ℕ} (z : Fin n → E) (hz : ∀ i, IsIntegral L0 (z i)) {x : E}
    (hx : x ∈ IntermediateField.adjoin L0 (Set.range z)) :
    x ^ p ∈ IntermediateField.adjoin L0 (Set.range fun i => z i ^ p) := by
  have halg : ∀ y ∈ Set.range z, IsAlgebraic L0 y := by
    rintro _ ⟨i, rfl⟩
    exact (hz i).isAlgebraic
  have halg' : ∀ y ∈ Set.range (fun i => z i ^ p), IsAlgebraic L0 y := by
    rintro _ ⟨i, rfl⟩
    exact ((hz i).pow p).isAlgebraic
  have hx' : x ∈ Algebra.adjoin L0 (Set.range z) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hx
  suffices h : x ^ p ∈ Algebra.adjoin L0 (Set.range fun i => z i ^ p) by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg'] at h
    exact h
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | algebraMap l =>
    rw [← map_pow]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    rw [add_pow_char]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [mul_pow]
    exact Subalgebra.mul_mem _ hx hy

lemma isSeparable_pow {a : E} (ha : IsIntegral L0 a) : ∃ N, IsSeparable L0 (a ^ p ^ N) := by
  have : CharP L0 p := Subfield.charP L0 p
  obtain ⟨N, g, hg, hge⟩ := exists_separable_of_irreducible p (minpoly.irreducible ha)
    hp.out.ne_zero
  refine ⟨N, ?_⟩
  have h0 : aeval (a ^ p ^ N) g = 0 := by
    rw [← expand_aeval, hge, minpoly.aeval]
  exact hg.of_dvd (minpoly.dvd L0 _ h0)

lemma isSeparable_pow_mono {a : E} {N N' : ℕ} (h : IsSeparable L0 (a ^ p ^ N)) (hN : N ≤ N') :
    IsSeparable L0 (a ^ p ^ N') := by
  have hm := (mem_separableClosure_iff (F := L0) (E := E)).2 h
  have e : a ^ p ^ N' = (a ^ p ^ N) ^ p ^ (N' - N) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hN]
  rw [e]
  exact (mem_separableClosure_iff (F := L0) (E := E)).1 (pow_mem hm _)

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
