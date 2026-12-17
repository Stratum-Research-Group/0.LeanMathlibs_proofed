import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PerfectClosureSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] {N : ℕ}

noncomputable abbrev mapPerfectClosure : MvPolynomial (Fin N) k →+* MvPolynomial (Fin N) (PerfectClosure k p) :=
  MvPolynomial.map (PerfectClosure.of k p)

theorem mapPerfectClosure_injective : Function.Injective (mapPerfectClosure (p := p) (k := k) (N := N)) :=
  MvPolynomial.map_injective _ (PerfectClosure.of k p).injective

theorem mk_pow_pow_eq_of (n : ℕ) (a : k) : (PerfectClosure.mk k p (n, a)) ^ (p ^ n) = PerfectClosure.of k p a := by
  rw [← iterate_frobenius]
  exact PerfectClosure.iterate_frobenius_mk k p n a

theorem mapPerfectClosure_pow_eq_pow_of_le {g : MvPolynomial (Fin N) (PerfectClosure k p)} {n : ℕ} {h : MvPolynomial (Fin N) k}
    (e : mapPerfectClosure h = g ^ (p ^ n)) (m : ℕ) (hm : n ≤ m) : mapPerfectClosure (h ^ (p ^ (m - n))) = g ^ (p ^ m) := by
  rw [map_pow, e, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hm]

theorem exists_mapPerfectClosure_eq_pow (g : MvPolynomial (Fin N) (PerfectClosure k p)) :
    ∃ n : ℕ, ∃ h : MvPolynomial (Fin N) k, mapPerfectClosure h = g ^ (p ^ n) := by
  refine MvPolynomial.induction_on (motive := fun g => ∃ n : ℕ, ∃ h : MvPolynomial (Fin N) k,
    mapPerfectClosure h = g ^ (p ^ n)) g ?_ ?_ ?_
  · intro c
    induction c using PerfectClosure.induction_on with
    | h x =>
      obtain ⟨n, a⟩ := x
      refine ⟨n, MvPolynomial.C a, ?_⟩
      rw [MvPolynomial.map_C, ← map_pow, mk_pow_pow_eq_of]
  · intro f g hf hg
    obtain ⟨n1, h1, e1⟩ := hf
    obtain ⟨n2, h2, e2⟩ := hg
    refine ⟨max n1 n2, h1 ^ (p ^ (max n1 n2 - n1)) + h2 ^ (p ^ (max n1 n2 - n2)), ?_⟩
    rw [map_add, mapPerfectClosure_pow_eq_pow_of_le e1 _ (le_max_left _ _), mapPerfectClosure_pow_eq_pow_of_le e2 _ (le_max_right _ _), add_pow_char_pow]
  · intro f i hf
    obtain ⟨n, h, e⟩ := hf
    refine ⟨n, h * MvPolynomial.X i ^ (p ^ n), ?_⟩
    rw [map_mul, e, map_pow, MvPolynomial.map_X, mul_pow]

section
variable (w : MvPolynomial (Fin N) k → ℝ≥0) (hw : IsMulUltrametricSeminorm w)

include hw in
theorem apply_pow (x : MvPolynomial (Fin N) k) (m : ℕ) : w (x ^ m) = w x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact hw.2.1
  | succ m ih => rw [pow_succ, hw.2.2.1, ih, pow_succ]

include hw in
theorem rpow_inv_eq_of_mapPerfectClosure_eq_pow_of_le {g : MvPolynomial (Fin N) (PerfectClosure k p)} {n n' : ℕ} {h h' : MvPolynomial (Fin N) k}
    (e : mapPerfectClosure h = g ^ (p ^ n)) (e' : mapPerfectClosure h' = g ^ (p ^ n')) (hle : n ≤ n') :
    w h ^ ((1 : ℝ) / ((p ^ n : ℕ) : ℝ)) = w h' ^ ((1 : ℝ) / ((p ^ n' : ℕ) : ℝ)) := by
  have hh : h' = h ^ (p ^ (n' - n)) := mapPerfectClosure_injective (by rw [e', mapPerfectClosure_pow_eq_pow_of_le e n' hle])
  rw [hh, apply_pow w hw, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
  congr 1
  have hc : ((p ^ n' : ℕ) : ℝ) = ((p ^ n : ℕ) : ℝ) * ((p ^ (n' - n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hle]
  rw [hc]
  have h1 : ((p ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)
  have h2 : ((p ^ (n' - n) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)
  field_simp

include hw in
theorem rpow_inv_eq_of_mapPerfectClosure_eq_pow {g : MvPolynomial (Fin N) (PerfectClosure k p)} {n n' : ℕ} {h h' : MvPolynomial (Fin N) k}
    (e : mapPerfectClosure h = g ^ (p ^ n)) (e' : mapPerfectClosure h' = g ^ (p ^ n')) :
    w h ^ ((1 : ℝ) / ((p ^ n : ℕ) : ℝ)) = w h' ^ ((1 : ℝ) / ((p ^ n' : ℕ) : ℝ)) := by
  rcases le_total n n' with hle | hle
  · exact rpow_inv_eq_of_mapPerfectClosure_eq_pow_of_le w hw e e' hle
  · exact (rpow_inv_eq_of_mapPerfectClosure_eq_pow_of_le w hw e' e hle).symm

noncomputable def extendedSeminorm (g : MvPolynomial (Fin N) (PerfectClosure k p)) : ℝ≥0 :=
  w (exists_mapPerfectClosure_eq_pow g).choose_spec.choose ^ ((1 : ℝ) / ((p ^ (exists_mapPerfectClosure_eq_pow g).choose : ℕ) : ℝ))

include hw in
theorem extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow {g : MvPolynomial (Fin N) (PerfectClosure k p)} {n : ℕ} {h : MvPolynomial (Fin N) k}
    (e : mapPerfectClosure h = g ^ (p ^ n)) : extendedSeminorm w g = w h ^ ((1 : ℝ) / ((p ^ n : ℕ) : ℝ)) :=
  rpow_inv_eq_of_mapPerfectClosure_eq_pow w hw (exists_mapPerfectClosure_eq_pow g).choose_spec.choose_spec e

include hw in
theorem extendedSeminorm_mapPerfectClosure (h : MvPolynomial (Fin N) k) : extendedSeminorm w (mapPerfectClosure h) = w h := by
  rw [extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw (n := 0) (h := h) (by rw [pow_zero, pow_one])]
  simp

end

section
variable (w : MvPolynomial (Fin N) k → ℝ≥0) (hw : IsMulUltrametricSeminorm w)

theorem exists_common_pow_mapPerfectClosure_eq (x y : MvPolynomial (Fin N) (PerfectClosure k p)) : ∃ m : ℕ, ∃ hx hy : MvPolynomial (Fin N) k,
    mapPerfectClosure hx = x ^ (p ^ m) ∧ mapPerfectClosure hy = y ^ (p ^ m) := by
  obtain ⟨n1, h1, e1⟩ := exists_mapPerfectClosure_eq_pow (p := p) x
  obtain ⟨n2, h2, e2⟩ := exists_mapPerfectClosure_eq_pow (p := p) y
  exact ⟨max n1 n2, _, _, mapPerfectClosure_pow_eq_pow_of_le e1 _ (le_max_left _ _), mapPerfectClosure_pow_eq_pow_of_le e2 _ (le_max_right _ _)⟩

include hw in
theorem isMulUltrametricSeminorm_extendedSeminorm : IsMulUltrametricSeminorm (extendedSeminorm (p := p) w) := by
  refine ⟨?_, ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw (n := 0) (h := 0) (by simp)]
    simp [hw.1]
  · rw [extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw (n := 0) (h := 1) (by simp)]
    simp [hw.2.1]
  · obtain ⟨m, hx, hy, ex, ey⟩ := exists_common_pow_mapPerfectClosure_eq (p := p) x y
    rw [extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw (n := m) (h := hx * hy) (by rw [map_mul, ex, ey, mul_pow]), extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw ex, extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw ey,
      hw.2.2.1, NNReal.mul_rpow]
  · obtain ⟨m, hx, hy, ex, ey⟩ := exists_common_pow_mapPerfectClosure_eq (p := p) x y
    rw [extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw (n := m) (h := hx + hy) (by rw [map_add, ex, ey, add_pow_char_pow]), extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw ex,
      extendedSeminorm_eq_rpow_of_mapPerfectClosure_eq_pow w hw ey]
    have hz : (0 : ℝ) ≤ 1 / ((p ^ m : ℕ) : ℝ) := by positivity
    refine (NNReal.rpow_le_rpow (hw.2.2.2 hx hy) hz).trans ?_
    rcases le_total (w hx) (w hy) with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _

theorem extendedSeminorm_le_one (h1 : ∀ g, w g ≤ 1) (g : MvPolynomial (Fin N) (PerfectClosure k p)) : extendedSeminorm (p := p) w g ≤ 1 := by
  unfold extendedSeminorm
  exact NNReal.rpow_le_one (h1 _) (by positivity)

end

theorem exists_ringHom_eq_of_boundedSeminormsArePullbacks {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V k → ∀ (N : ℕ) (w : MvPolynomial (Fin N) k → ℝ≥0), IsMulUltrametricSeminorm w → (∀ g, w g ≤ 1) →
      ∃ f : MvPolynomial (Fin N) k →+* O, ∀ g, w g = V.v (f g) := by
  intro hF N w hw h1
  obtain ⟨f', hf'⟩ := hF N (extendedSeminorm (p := p) w) (isMulUltrametricSeminorm_extendedSeminorm w hw) (extendedSeminorm_le_one w h1)
  exact ⟨f'.comp mapPerfectClosure, fun g => by rw [← extendedSeminorm_mapPerfectClosure w hw g, hf']; rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PerfectClosureSeminorm
