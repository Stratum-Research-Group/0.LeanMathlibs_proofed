import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationIntegrality
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem uniformizer_mem (A : Subalgebra g.vE.integer K) : algebraMap g.Eb K g.π ∈ A :=
  A.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)

theorem algebraMap_uniformizer_ne_zero (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] : algebraMap g.Eb K g.π ≠ 0 :=
  fun h => g.π_ne ((map_eq_zero (algebraMap g.Eb K)).1 h)

theorem exists_valuation_uniformizer_pow_mul_carrier_le_one (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (c : g.Eb) : ∃ n : ℕ, g.vE (g.π ^ n * c) ≤ 1 := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  · have hv : g.vE c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
    have hpos : 0 < (g.vE c)⁻¹ := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos g.π_lt
    refine ⟨n, ?_⟩
    rw [map_mul, map_pow]
    have h1 := mul_lt_mul_of_pos_right hn (pos_iff_ne_zero.2 hv)
    rw [inv_mul_cancel₀ hv] at h1
    exact h1.le

theorem exists_uniformizer_pow_mul_mem_of_mem_adjoin (A : Subalgebra g.vE.integer K) (x : K) (hx : x ∈ Algebra.adjoin g.Eb (A : Set K)) :
    ∃ n : ℕ, algebraMap g.Eb K g.π ^ n * x ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact ⟨0, by simpa using hy⟩
  | algebraMap c =>
    obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_uniformizer_pow_mul_carrier_le_one g c
    refine ⟨n, ?_⟩
    rw [← map_pow, ← map_mul]
    exact A.algebraMap_mem (⟨g.π ^ n * c, hn⟩ : g.vE.integer)
  | add y z _ _ hy hz =>
    obtain ⟨n, hn⟩ := hy
    obtain ⟨m, hm⟩ := hz
    refine ⟨n + m, ?_⟩
    have : algebraMap g.Eb K g.π ^ (n + m) * (y + z) =
        algebraMap g.Eb K g.π ^ m * (algebraMap g.Eb K g.π ^ n * y) +
        algebraMap g.Eb K g.π ^ n * (algebraMap g.Eb K g.π ^ m * z) := by ring
    rw [this]
    exact A.add_mem (A.mul_mem (A.pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_mem A) m) hn) (A.mul_mem (A.pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_mem A) n) hm)
  | mul y z _ _ hy hz =>
    obtain ⟨n, hn⟩ := hy
    obtain ⟨m, hm⟩ := hz
    refine ⟨n + m, ?_⟩
    have : algebraMap g.Eb K g.π ^ (n + m) * (y * z) =
        (algebraMap g.Eb K g.π ^ n * y) * (algebraMap g.Eb K g.π ^ m * z) := by ring
    rw [this]
    exact A.mul_mem hn hm

def toAdjoinBaseField (A : Subalgebra g.vE.integer K) : A →+* Algebra.adjoin g.Eb (A : Set K) where
  toFun x := ⟨x, Algebra.subset_adjoin x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_isIntegral_uniformizer_pow_mul (A : Subalgebra g.vE.integer K) (t : K)
    (ht : IsIntegral (Algebra.adjoin g.Eb (A : Set K)) t) :
    ∃ n : ℕ, IsIntegral A (algebraMap g.Eb K g.π ^ n * t) := by
  letI : Algebra A (Algebra.adjoin g.Eb (A : Set K)) := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.toAdjoinBaseField A).toAlgebra
  haveI : IsScalarTower A (Algebra.adjoin g.Eb (A : Set K)) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ϖ : A := ⟨algebraMap g.Eb K g.π, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_mem A⟩
  haveI : IsLocalization (Submonoid.powers ϖ) (Algebra.adjoin g.Eb (A : Set K)) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [map_pow]
      refine IsUnit.pow n (isUnit_iff_exists_inv.2
        ⟨⟨algebraMap g.Eb K g.π⁻¹, Subalgebra.algebraMap_mem _ _⟩, Subtype.ext ?_⟩)
      show algebraMap g.Eb K g.π * algebraMap g.Eb K g.π⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ g.π_ne, map_one]
    · intro z
      obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_uniformizer_pow_mul_mem_of_mem_adjoin A z z.2
      refine ⟨(⟨_, hn⟩, ⟨ϖ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : K) * ((ϖ ^ n : A) : K) = algebraMap g.Eb K g.π ^ n * z
      rw [mul_comm]; rfl
    · intro x y h
      refine ⟨1, ?_⟩
      have : (x : K) = y := congrArg (fun z : Algebra.adjoin g.Eb (A : Set K) => (z : K)) h
      rw [Subtype.ext this]
  obtain ⟨⟨m, n, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers ϖ) t ht
  exact ⟨n, hm⟩
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
