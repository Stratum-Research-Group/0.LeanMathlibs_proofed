import Desingularization.SemistableReduction.LevelSubgroups.GaussNormBounds

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FractionExtension
open Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [Field P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma exists_pow_pow_eq_of_forall_exists_pow_eq {P₀ : Subfield P} (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (n : ℕ) :
    ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ (p ^ n) = x := by
  induction n with
  | zero => exact fun x hx => ⟨x, hx, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := hP₀ y hy
    exact ⟨z, hz, by rw [pow_succ', pow_mul]⟩

lemma apply_eq_C_of_mem_perfectSubfield {P₀ : Subfield P} (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) {A : Subring P}
    (hA : P₀.toSubring ≤ A) (φ : A →+* PowerSeries P)
    (h0 : ∀ y : A, PowerSeries.coeff 0 (φ y) = y) (c : P) (hc : c ∈ P₀) :
    φ ⟨c, hA hc⟩ = PowerSeries.C c := by
  haveI : CharP (PowerSeries P) p :=
    charP_of_injective_algebraMap (R := P) (A := PowerSeries P) PowerSeries.C_injective p
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0, PowerSeries.coeff_zero_C]
  obtain ⟨d, hd, rfl⟩ := exists_pow_pow_eq_of_forall_exists_pow_eq hP₀ n c hc
  have hdA : d ∈ A := hA hd
  have he : (⟨d ^ (p ^ n), hA hc⟩ : A) = (⟨d, hdA⟩ : A) ^ (p ^ n) := by
    apply Subtype.ext; simp
  have hX : (PowerSeries.X : PowerSeries P) ∣ φ ⟨d, hdA⟩ - PowerSeries.C d := by
    rw [PowerSeries.X_dvd_iff, map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    simp
  obtain ⟨g, hg⟩ := hX
  have hφ : φ ⟨d, hdA⟩ = PowerSeries.C d + PowerSeries.X * g := by rw [← hg]; ring
  rw [he, map_pow, hφ, add_pow_char_pow, mul_pow, ← map_pow, map_add, PowerSeries.coeff_C,
    if_neg hn.ne', zero_add, PowerSeries.coeff_X_pow_mul',
    if_neg (not_le.2 (Nat.lt_pow_self (Fact.out : p.Prime).one_lt))]

end Desingularization.SemistableReduction.AnalyticFrames.FractionExtension
