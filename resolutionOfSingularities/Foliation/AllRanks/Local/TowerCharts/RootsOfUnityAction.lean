import Foliation.AllRanks.Local.TowerCharts.ChartConclusionParts

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_rootOfUnity_mul_of_pow_mem {K : IntermediateField k E} (σ : E →ₐ[K] E) {z : E} {N : ℕ} (h : z ^ N ∈ K) :
    ∃ ζ : E, ζ ^ N = 1 ∧ σ z = ζ * z := by
  by_cases hz : z = 0
  · exact ⟨1, one_pow _, by simp [hz]⟩
  · refine ⟨σ z / z, ?_, by field_simp⟩
    have hfix : σ (z ^ N) = z ^ N := by
      have := σ.commutes (⟨z ^ N, h⟩ : K)
      simpa using this
    rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ hz)]

theorem zpow_pow_eq_one_of_pow_eq_one {ζ : E} {N : ℕ} (h : ζ ^ N = 1) (b : ℤ) : (ζ ^ b) ^ N = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

theorem prod_zpow_pow_eq_one_of_pow_eq_one {ι : Type*} [Fintype ι] {ζ : ι → E} {N : ℕ} (h : ∀ j, ζ j ^ N = 1) (b : ι → ℤ) :
    (∏ j, ζ j ^ b j) ^ N = 1 := by
  rw [← Finset.prod_pow]; exact Finset.prod_eq_one (fun j _ => zpow_pow_eq_one_of_pow_eq_one (h j) (b j))

theorem algHom_prod_zpow_of_eq_mul {K : IntermediateField k E} (σ : E →ₐ[K] E) {ι : Type*} [Fintype ι] (z ζ : ι → E)
    (hz : ∀ j, σ (z j) = ζ j * z j) (b : ι → ℤ) :
    σ (∏ j, z j ^ b j) = (∏ j, ζ j ^ b j) * ∏ j, z j ^ b j := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [map_zpow₀, hz, mul_zpow]

theorem pow_eq_one_of_pow_eq_one_of_dvd {ζ : E} {m N : ℕ} (h : ζ ^ m = 1) (hd : m ∣ N) : ζ ^ N = 1 := by
  obtain ⟨c, rfl⟩ := hd; rw [pow_mul, h, one_pow]

end Gen

section Data

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem mem_K_of_mem_O (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.localRing) : z ∈ D.K := by
  refine Algebra.adjoin_le (S := D.K.toSubalgebra) ?_ hz
  rintro _ ⟨a, b, -, rfl⟩
  exact D.K.div_mem (hV.A_subset_K a.2) (hV.A_subset_K b.2)

theorem mem_K_of_mem_A (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.A) : z ∈ D.K := hV.A_subset_K hz

theorem mem_O_of_mem_A (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ D.A) : z ∈ D.localRing := by
  refine Algebra.subset_adjoin ⟨⟨z, hz⟩, 1, ?_, by simp⟩
  intro h; exact hV.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

end Data

end Foliation.AllRanks.Local.TowerCharts
