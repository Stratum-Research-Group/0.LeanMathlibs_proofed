import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.PerfectFieldSeparable
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

structure IsTilt (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {Ωb : Type u} [Field Ωb] [CharP Ωb p]
    [PerfectRing Ωb p] (wb : Valuation Ωb ℝ≥0) (sh : Ωb →* Ω) : Prop where
  isom : ∀ z, w (sh z) = wb z
  add_le : ∀ x y, wb x ≤ 1 → wb y ≤ 1 → w (sh (x + y) - (sh x + sh y)) ≤ w (p : Ω)
  lift : ∀ a : ℕ → Ω, (∀ N, a (N + 1) ^ p = a N) →
    ∃ z, ∀ N, sh ((iterateFrobeniusEquiv Ωb p N).symm z) = a N
  complete : PositiveCharacteristic.IsCompleteValuation wb

theorem pow_sub_pow_le (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1)
    (h : w (a - b) ≤ w (p : Ω)) (M : ℕ) : w (a ^ p ^ M - b ^ p ^ M) ≤ w (p : Ω) ^ (M + 1) := by
  have hO := Valuation.integer.integers w
  let A : w.integer := ⟨a, ha⟩
  let B : w.integer := ⟨b, hb⟩
  have eA : algebraMap w.integer Ω A = a := rfl
  have eB : algebraMap w.integer Ω B = b := rfl
  have h1 : (p : w.integer) ∣ A - B := hO.dvd_iff_le.2 (by
    rw [map_sub, map_natCast, eA, eB]; exact h)
  have h2 := hO.dvd_iff_le.1 (dvd_sub_pow_of_dvd_sub h1 M)
  rw [map_sub, map_pow, map_pow, map_pow, map_natCast, eA, eB, map_pow] at h2
  exact h2

section
variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {Ωb : Type u} [Field Ωb] [CharP Ωb p]
  [PerfectRing Ωb p] {wb : Valuation Ωb ℝ≥0} {sh : Ωb →* Ω}

noncomputable abbrev root (N : ℕ) : Ωb ≃+* Ωb := (iterateFrobeniusEquiv Ωb p N).symm

theorem pthRoot_pow (N : ℕ) (z : Ωb) : root p N z ^ p ^ N = z := (iterateFrobeniusEquiv Ωb p N).apply_symm_apply z

theorem pthRoot_pthRoot (N M : ℕ) (z : Ωb) : root p N (root p M z) = root p (N + M) z :=
  (iterateFrobeniusEquiv_symm_add_apply Ωb p N M z).symm

theorem pthRoot_zero (z : Ωb) : root p 0 z = z := by
  have := pthRoot_pow p 0 z
  simpa using this

theorem sharp_pthRoot_pow (sh : Ωb →* Ω) (N : ℕ) (z : Ωb) : sh (root p N z) ^ p ^ N = sh z := by
  rw [← map_pow, pthRoot_pow]

theorem tiltValuation_pthRoot_pow (wb : Valuation Ωb ℝ≥0) (N : ℕ) (z : Ωb) : wb (root p N z) ^ p ^ N = wb z := by
  rw [← map_pow, pthRoot_pow]

theorem pow_prime_ne_zero (N : ℕ) : p ^ N ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem tiltValuation_pthRoot_le_one (wb : Valuation Ωb ℝ≥0) (N : ℕ) {z : Ωb} (h : wb z ≤ 1) : wb (root p N z) ≤ 1 := by
  rw [← tiltValuation_pthRoot_pow p wb N z] at h
  exact (pow_le_one_iff (pow_prime_ne_zero p N)).1 h

variable {p}

theorem IsTilt.sharp_zero (T : IsTilt p w wb sh) : sh 0 = 0 := by
  have := T.isom 0
  rwa [wb.map_zero, map_eq_zero] at this

theorem IsTilt.sharp_le_one (T : IsTilt p w wb sh) {z : Ωb} (h : wb z ≤ 1) : w (sh z) ≤ 1 := by rwa [T.isom]

theorem IsTilt.sharp_add_approx (T : IsTilt p w wb sh) {x y : Ωb} (hx : wb x ≤ 1) (hy : wb y ≤ 1) (M : ℕ) :
    w (sh (x + y) - (sh (root p M x) + sh (root p M y)) ^ p ^ M) ≤ w (p : Ω) ^ (M + 1) := by
  have hx' := tiltValuation_pthRoot_le_one p wb M hx
  have hy' := tiltValuation_pthRoot_le_one p wb M hy
  have h := T.add_le _ _ hx' hy'
  rw [← map_add] at h
  have h1 : w (sh (root p M (x + y))) ≤ 1 :=
    T.sharp_le_one (tiltValuation_pthRoot_le_one p wb M ((wb.map_add _ _).trans (max_le hx hy)))
  have h2 : w (sh (root p M x) + sh (root p M y)) ≤ 1 :=
    (w.map_add _ _).trans (max_le (T.sharp_le_one hx') (T.sharp_le_one hy'))
  have := pow_sub_pow_le p w h1 h2 h M
  rwa [sharp_pthRoot_pow] at this

theorem IsTilt.sub_le (T : IsTilt p w wb sh) (hp : w (p : Ω) ≤ 1) {a b : Ωb} (hb : wb b ≤ 1)
    (h : wb (a - b) ≤ w (p : Ω)) : w (sh a - sh b) ≤ w (p : Ω) := by
  have h1 := T.add_le b (a - b) hb (h.trans hp)
  rw [add_sub_cancel] at h1
  have h2 : w (sh (a - b)) ≤ w (p : Ω) := by rwa [T.isom]
  have : sh a - sh b = (sh a - (sh b + sh (a - b))) + sh (a - b) := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le h1 h2)

theorem IsTilt.continuous (T : IsTilt p w wb sh) (hp : w (p : Ω) ≤ 1) {x y : Ωb} (hx : wb x ≤ 1) (hy : wb y ≤ 1) (M : ℕ)
    (h : wb (x - y) ≤ w (p : Ω) ^ p ^ M) : w (sh x - sh y) ≤ w (p : Ω) ^ (M + 1) := by
  have h1 : wb (root p M x - root p M y) ≤ w (p : Ω) := by
    rw [← map_sub]
    rw [← tiltValuation_pthRoot_pow p wb M (x - y)] at h
    exact (pow_le_pow_iff_left₀ (zero_le) (zero_le) (pow_prime_ne_zero p M)).1 h
  have h2 := T.sub_le hp (tiltValuation_pthRoot_le_one p wb M hy) h1
  have := pow_sub_pow_le p w (T.sharp_le_one (tiltValuation_pthRoot_le_one p wb M hx)) (T.sharp_le_one (tiltValuation_pthRoot_le_one p wb M hy)) h2 M
  rwa [sharp_pthRoot_pow, sharp_pthRoot_pow] at this

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure
