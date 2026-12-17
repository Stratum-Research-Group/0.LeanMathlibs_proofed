import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerApproximation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

variable {p : ℕ} [hp : Fact p.Prime]

theorem seminorm_pow {R : Type*} [CommRing R] {w : R → ℝ≥0} (hw : IsMulUltrametricSeminorm w) (x : R) (k : ℕ) :
    w (x ^ k) = w x ^ k := by
  induction k with
  | zero => simp [hw.2.1]
  | succ k ih => rw [pow_succ, hw.2.2.1, ih, pow_succ]

theorem le_of_forall_le_max_pow {X M s : ℝ≥0} (hs : s < 1) (h : ∀ n : ℕ, X ≤ max M (s ^ (n + 1))) :
    X ≤ M := by
  by_contra hX
  push Not at hX
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (lt_of_le_of_lt (zero_le) hX) hs
  have h1 := h n
  have h2 : s ^ (n + 1) ≤ s ^ n := pow_le_pow_of_le_one (zero_le) hs.le (Nat.le_succ n)
  rcases le_max_iff.mp h1 with h3 | h3
  · exact absurd h3 (not_le.mpr hX)
  · exact absurd (h3.trans h2) (not_le.mpr hn)

theorem max_pow (x y : ℝ≥0) (k : ℕ) : max x y ^ k = max (x ^ k) (y ^ k) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (zero_le) h k)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (zero_le) h k)]

section

variable {Bb Ω : Type*} [CommRing Bb] [CharP Bb p] [PerfectRing Bb p] [CommRing Ω]

theorem p_dvd_teichmuller_add_sub (a b : Bb) :
    (p : WittVector p Bb) ∣ WittVector.teichmuller p (a + b) -
      (WittVector.teichmuller p a + WittVector.teichmuller p b) := by
  set z := WittVector.teichmuller p (a + b) -
      (WittVector.teichmuller p a + WittVector.teichmuller p b)
  obtain ⟨u, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.TeichmullerApproximation.exists_eq_teichmuller_coeff_zero_add_p_mul p z
  have e : ∀ c : Bb, WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
    fun c => WittVector.teichmuller_coeff_zero p c
  have h0' : WittVector.constantCoeff z = 0 := by
    simp only [z, map_sub, map_add, e]; ring
  have h0 : z.coeff 0 = 0 := by rw [← WittVector.constantCoeff_apply]; exact h0'
  rw [h0, WittVector.teichmuller_zero, zero_add] at hu
  exact ⟨u, hu⟩

theorem teichmuller_add_le_max (nΩ : Ω → ℝ≥0) (hn : IsMulUltrametricSeminorm nΩ) (hn1 : ∀ a, nΩ a ≤ 1)
    (θ : WittVector p Bb →+* Ω) (hp1 : nΩ (θ (p : WittVector p Bb)) < 1) (a b : Bb) :
    nΩ (θ (WittVector.teichmuller p (a + b))) ≤
      max (nΩ (θ (WittVector.teichmuller p a))) (nΩ (θ (WittVector.teichmuller p b))) := by
  apply le_of_forall_le_max_pow hp1
  intro n
  obtain ⟨a', ha'⟩ := ((bijective_frobenius Bb p).iterate n).2 a
  obtain ⟨b', hb'⟩ := ((bijective_frobenius Bb p).iterate n).2 b
  rw [iterate_frobenius] at ha' hb'
  set T := WittVector.teichmuller p (R := Bb)
  have hab : a + b = (a' + b') ^ p ^ n := by rw [add_pow_char_pow, ha', hb']
  obtain ⟨e, he⟩ := dvd_sub_pow_of_dvd_sub (p_dvd_teichmuller_add_sub (p := p) a' b') n
  have hsplit : T (a + b) = (T a' + T b') ^ p ^ n + (p : WittVector p Bb) ^ (n + 1) * e := by
    rw [hab, map_pow, ← he]; ring
  have hβ : ∀ c : Bb, nΩ (θ (T (c ^ p ^ n))) = nΩ (θ (T c)) ^ p ^ n := by
    intro c; rw [map_pow, map_pow, seminorm_pow hn]
  rw [hsplit, map_add]
  refine (hn.2.2.2 _ _).trans (max_le_max ?_ ?_)
  · rw [map_pow, seminorm_pow hn, ← ha', ← hb', hβ, hβ, ← max_pow]
    exact pow_le_pow_left₀ (zero_le) (by rw [map_add]; exact hn.2.2.2 _ _) _
  · rw [map_mul, hn.2.2.1, map_pow, seminorm_pow hn]
    calc nΩ (θ (p : WittVector p Bb)) ^ (n + 1) * nΩ (θ e)
        ≤ nΩ (θ (p : WittVector p Bb)) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left (hn1 _) (zero_le)
      _ = _ := mul_one _

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm
