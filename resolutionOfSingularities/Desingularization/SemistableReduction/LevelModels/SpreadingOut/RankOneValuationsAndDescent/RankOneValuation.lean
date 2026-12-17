import Mathlib

open scoped NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.RankOneValuation

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

def away (O : Subalgebra A K) (t : K) (ht : t ∈ O) : Subalgebra A K where
  carrier := {z | ∃ n : ℕ, t ^ n * z ∈ O}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : t ^ (n + m) * (a * b) = (t ^ n * a) * (t ^ m * b) := by rw [pow_add]; ring
    rw [this]; exact O.mul_mem hn hm
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : t ^ (n + m) * (a + b) = t ^ m * (t ^ n * a) + t ^ n * (t ^ m * b) := by rw [pow_add]; ring
    rw [this]; exact O.add_mem (O.mul_mem (O.pow_mem ht m) hn) (O.mul_mem (O.pow_mem ht n) hm)
  algebraMap_mem' := fun r => ⟨0, by rw [pow_zero, one_mul]; exact O.algebraMap_mem r⟩

theorem le_away (O : Subalgebra A K) (t : K) (ht : t ∈ O) : O ≤ away O t ht :=
  fun z hz => ⟨0, by rw [pow_zero, one_mul]; exact hz⟩

theorem exists_pow_mul_mem (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    (hmax : ∀ O' : Subalgebra A K, (∀ x : K, x ∈ O' ∨ x⁻¹ ∈ O') → O ≤ O' → O' = O ∨ O' = ⊤)
    {t : K} (ht : t ∈ O) (ht0 : t ≠ 0) (hti : t⁻¹ ∉ O) (z : K) : ∃ n : ℕ, t ^ n * z ∈ O := by
  have hle := le_away O t ht
  rcases hmax (away O t ht) (fun x => (hV x).imp (fun h => hle h) (fun h => hle h)) hle with h | h
  · exfalso; apply hti; rw [← h]
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ ht0]; exact O.one_mem⟩
  · have : z ∈ away O t ht := by rw [h]; exact Algebra.mem_top
    exact this

def toValuationSubring (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K :=
  ValuationSubring.ofSubring O.toSubring hV

theorem valuation_le_one_iff (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (x : K) :
    (toValuationSubring O hV).valuation x ≤ 1 ↔ x ∈ O := (toValuationSubring O hV).valuation_le_one_iff x

theorem valuation_isNontrivial (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hne : O ≠ ⊤) :
    (toValuationSubring O hV).valuation.IsNontrivial := by
  by_contra hc
  have h := (toValuationSubring O hV).eq_top_iff.mpr hc
  apply hne
  rw [eq_top_iff]
  intro x _
  have : x ∈ toValuationSubring O hV := by rw [h]; exact ValuationSubring.mem_top x
  exact this

theorem mulArchimedean_valueGroup (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    (hmax : ∀ O' : Subalgebra A K, (∀ x : K, x ∈ O' ∨ x⁻¹ ∈ O') → O ≤ O' → O' = O ∨ O' = ⊤) :
    MulArchimedean (MonoidWithZeroHom.ValueGroup₀ (.ofClass (toValuationSubring O hV).valuation)) := by
  set v := (toValuationSubring O hV).valuation with hv
  constructor
  intro x y hy
  obtain ⟨a, rfl⟩ : ∃ a, v.restrict a = x := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ x
  obtain ⟨b, rfl⟩ : ∃ b, v.restrict b = y := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ y
  have hb1 : 1 < v b := by
    rw [← not_le, ← Valuation.restrict_le_one_iff]; exact not_le.mpr hy
  have hbO : b ∉ O := fun h => not_le.mpr hb1 ((valuation_le_one_iff O hV b).mpr h)
  have hb0 : b ≠ 0 := fun h => hbO (h ▸ O.zero_mem)
  have hbi : b⁻¹ ∈ O := (hV b).resolve_left hbO
  obtain ⟨n, hn⟩ := exists_pow_mul_mem O hV hmax hbi (inv_ne_zero hb0) (by rwa [inv_inv]) a
  refine ⟨n, ?_⟩
  calc
    v.restrict a ≤ v.restrict (b ^ n) := (v.restrict_le_iff).2 ?_
    _ = _ := map_pow v.restrict b n
  have h1 : v (b⁻¹ ^ n * a) ≤ 1 := (valuation_le_one_iff O hV _).mpr hn
  have hbn : v (b ^ n) ≠ 0 := (Valuation.ne_zero_iff v).mpr (pow_ne_zero n hb0)
  have : a = b ^ n * (b⁻¹ ^ n * a) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0, one_pow, one_mul]
  calc v a = v (b ^ n) * v (b⁻¹ ^ n * a) := by rw [← map_mul, ← this]
    _ ≤ v (b ^ n) * 1 := mul_le_mul' le_rfl h1
    _ = v (b ^ n) := mul_one _

theorem exists_real_valuation_mem_iff_le_one (O : Subalgebra A K) (hV : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hne : O ≠ ⊤)
    (hmax : ∀ O' : Subalgebra A K, (∀ x : K, x ∈ O' ∨ x⁻¹ ∈ O') → O ≤ O' → O' = O ∨ O' = ⊤) :
    ∃ w : Valuation K ℝ≥0, ∀ x : K, x ∈ O ↔ w x ≤ 1 := by
  have := valuation_isNontrivial O hV hne
  obtain ⟨hr⟩ := Valuation.nonempty_rankOne_iff_mulArchimedean.mpr (mulArchimedean_valueGroup O hV hmax)
  set v := (toValuationSubring O hV).valuation with hv
  have hs : StrictMono (Valuation.RankOne.hom v) := Valuation.RankOne.strictMono v
  refine ⟨v.restrict.map ⟨Valuation.RankOne.hom v, hs.monotone⟩, fun x => ?_⟩
  change x ∈ O ↔ Valuation.RankOne.hom v (v.restrict x) ≤ 1
  rw [← map_one (Valuation.RankOne.hom v), hs.le_iff_le, Valuation.restrict_le_one_iff]
  exact (valuation_le_one_iff O hV x).symm

end Desingularization.SemistableReduction.LevelSubrings.RankOneValuation
