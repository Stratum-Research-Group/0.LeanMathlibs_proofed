import Desingularization.SemistableReduction.LocalDominatingModels.LogChartData
import Desingularization.SemistableReduction.Patching.Dominance
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies.CubeGoodOfGood
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

section
variable {R : Subalgebra k K}

theorem mem_radical_singleton_iff {f x : K} : f ∈ Desingularization.LogRegularModels.radical R {x} ↔ f ∈ R ∧ ∃ n : ℕ, ∃ r ∈ R, f ^ n = r * x := by
  constructor
  · rintro ⟨hf, n, hn⟩
    obtain ⟨r, hr, e⟩ := (mem_spanIn_singleton (R := R)).1 hn
    exact ⟨hf, n, r, hr, e⟩
  · rintro ⟨hf, n, r, hr, e⟩
    exact ⟨hf, n, (mem_spanIn_singleton (R := R)).2 ⟨r, hr, e⟩⟩

theorem mem_radical_singleton_mul {f x x' : K} (h : f ∈ Desingularization.LogRegularModels.radical R {x}) (h' : f ∈ Desingularization.LogRegularModels.radical R {x'}) : f ∈ Desingularization.LogRegularModels.radical R {x * x'} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radical_singleton_iff.1 h
  obtain ⟨-, n', r', hr', e'⟩ := mem_radical_singleton_iff.1 h'
  refine mem_radical_singleton_iff.2 ⟨hf, n + n', r * r', R.mul_mem hr hr', ?_⟩
  rw [pow_add, e, e']
  ring

theorem mem_radical_singleton_of_eq_mul {f x z x' : K} (h : f ∈ Desingularization.LogRegularModels.radical R {x}) (hz : z ∈ R) (hx : x = z * x') :
    f ∈ Desingularization.LogRegularModels.radical R {x'} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radical_singleton_iff.1 h
  refine mem_radical_singleton_iff.2 ⟨hf, n, r * z, R.mul_mem hr hz, ?_⟩
  rw [e, hx]
  ring

theorem mem_radical_singleton_of_mem_radical_pow {f x : K} {n : ℕ} (hn : 0 < n) (h : f ∈ Desingularization.LogRegularModels.radical R {x ^ n}) (hx : x ∈ R) :
    f ∈ Desingularization.LogRegularModels.radical R {x} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact mem_radical_singleton_of_eq_mul h (R.pow_mem hx m) (pow_succ x m)

theorem mem_radical_singleton_of_le {R' : Subalgebra k K} (hRR' : R ≤ R') {f x : K} (h : f ∈ Desingularization.LogRegularModels.radical R {x}) :
    f ∈ Desingularization.LogRegularModels.radical R' {x} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radical_singleton_iff.1 h
  exact mem_radical_singleton_iff.2 ⟨hRR' hf, n, r, hRR' hr, e⟩

theorem mem_radical_singleton_trans {f x z : K} (h : f ∈ Desingularization.LogRegularModels.radical R {x}) (h' : x ∈ Desingularization.LogRegularModels.radical R {z}) : f ∈ Desingularization.LogRegularModels.radical R {z} := by
  obtain ⟨hf, n, r, hr, e⟩ := mem_radical_singleton_iff.1 h
  obtain ⟨-, n', r', hr', e'⟩ := mem_radical_singleton_iff.1 h'
  refine mem_radical_singleton_iff.2 ⟨hf, n * n', r ^ n' * r', R.mul_mem (R.pow_mem hr n') hr', ?_⟩
  rw [pow_mul, e, mul_pow, e']
  ring

theorem mem_radical_singleton_one {f : K} (hf : f ∈ R) : f ∈ Desingularization.LogRegularModels.radical R {1} :=
  mem_radical_singleton_iff.2 ⟨hf, 1, f, hf, by ring⟩
end

theorem isLocalizationOf_of_le {A B R : Subalgebra k K} (h : IsLocalizationOf A R) (h1 : A ≤ B) (h2 : B ≤ R) :
    IsLocalizationOf B R :=
  ⟨h2, fun x hx => by
    obtain ⟨a, ha, b, hb, u, e⟩ := h.2 x hx
    exact ⟨a, h1 ha, b, h1 hb, u, e⟩⟩

theorem mem_of_pow_mem_of_isNormal {R : Subalgebra k K} (hN : IsNormal R) {x : K} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ R) : x ∈ R := by
  apply hN
  refine ⟨Polynomial.X ^ n - Polynomial.C ⟨x ^ n, h⟩, Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

end Desingularization.SemistableReduction.Cubes.TorusWeightIsMonomial
