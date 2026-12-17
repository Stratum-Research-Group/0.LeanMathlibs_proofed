import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompletedAlgebraicClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.PerfectionFrobeniusRoots
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerUntiltRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_ne_zero_norm_lt_one_dvd {Ω : Type*} [CommRing Ω] (nΩ : Ω → ℝ≥0) (hz0 : nΩ 0 = 0)
    (hdiv : ∀ a b : Ω, nΩ a ≤ nΩ b → b ≠ 0 → b ∣ a) {k : ℕ} (c : Fin k → Ω) (g0 : Ω) (hg0 : 0 < nΩ g0)
    (hg1 : nΩ g0 < 1) (hlt : ∀ i, nΩ (c i) < 1) :
    ∃ ϖ : Ω, ϖ ≠ 0 ∧ nΩ ϖ < 1 ∧ nΩ g0 ≤ nΩ ϖ ∧ ∀ i, ϖ ∣ c i := by
  classical
  let f : Option (Fin k) → Ω := fun o => o.elim g0 c
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => nΩ (f o)) ⟨none, Finset.mem_univ _⟩
  have hge : nΩ g0 ≤ nΩ (f o) := ho none (Finset.mem_univ _)
  have hne : f o ≠ 0 := fun e => by rw [e, hz0] at hge; exact absurd hge (not_le.2 hg0)
  refine ⟨f o, hne, ?_, hge, fun i => hdiv _ _ (ho (some i) (Finset.mem_univ _)) hne⟩
  cases o with
  | none => exact hg1
  | some i => exact hlt i

section

variable {Ω : Type*} [CommRing Ω] (nΩ : Ω → ℝ≥0) (hn : IsMulUltrametricSeminorm nΩ) (hn1 : ∀ a, nΩ a ≤ 1)

def normPowLeIdeal (q : ℕ) (hq : q ≠ 0) (a : ℝ≥0) : Ideal Ω where
  carrier := {x | nΩ x ^ q ≤ a}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at *
    calc nΩ (x + y) ^ q ≤ (max (nΩ x) (nΩ y)) ^ q := pow_le_pow_left₀ (zero_le) (hn.2.2.2 x y) q
      _ = max (nΩ x ^ q) (nΩ y ^ q) := _root_.max_pow (nΩ x) (nΩ y) q
      _ ≤ a := max_le hx hy
  zero_mem' := by simp only [Set.mem_ofPred_eq, hn.1, zero_pow hq, zero_le]
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [hn.2.2.1, mul_pow]
    exact (mul_le_of_le_one_left (zero_le) (pow_le_one₀ (zero_le) (hn1 c))).trans hx

theorem mem_normPowLeIdeal (q : ℕ) (hq : q ≠ 0) (a : ℝ≥0) (x : Ω) :
    x ∈ normPowLeIdeal nΩ hn hn1 q hq a ↔ nΩ x ^ q ≤ a := Iff.rfl

theorem normPowLeIdeal_pow_le (q : ℕ) (hq : q ≠ 0) (a : ℝ≥0) (k : ℕ) :
    normPowLeIdeal nΩ hn hn1 q hq a ^ k ≤ normPowLeIdeal nΩ hn hn1 q hq (a ^ k) := by
  induction k with
  | zero =>
    intro x _
    rw [mem_normPowLeIdeal, pow_zero]
    exact pow_le_one₀ (zero_le) (hn1 x)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono_left ih).trans (Ideal.mul_le.2 fun x hx y hy => ?_)
    rw [mem_normPowLeIdeal] at *
    rw [hn.2.2.1, mul_pow]
    exact mul_le_mul' hx hy

end

theorem ker_frobenius_pow_eq_bot {Ω : Type u} [CommRing Ω] [Fact ¬IsUnit (p : Ω)] (nΩ : Ω → ℝ≥0) (hn : IsMulUltrametricSeminorm nΩ)
    (hn1 : ∀ a, nΩ a ≤ 1) (hz : ∀ a, nΩ a = 0 → a = 0) (hdiv : ∀ a b : Ω, nΩ a ≤ nΩ b → b ≠ 0 → b ∣ a) :
    (RingHom.ker (frobenius (ModP Ω p) p)) ^ p = ⊥ := by
  set D := normPowLeIdeal nΩ hn hn1 p hp.out.ne_zero (nΩ (p : Ω))
  have h1 : RingHom.ker (frobenius (ModP Ω p) p) ≤ D.map (Ideal.Quotient.mk _) := by
    intro b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [RingHom.mem_ker, frobenius_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton'] at hb
    obtain ⟨c, hc⟩ := hb
    apply Ideal.mem_map_of_mem
    show nΩ x ^ p ≤ nΩ (p : Ω)
    rw [← seminorm_pow hn, ← hc, hn.2.2.1]
    exact mul_le_of_le_one_left (zero_le) (hn1 c)
  have h2 : D ^ p ≤ Ideal.span {(p : Ω)} := by
    intro x hx
    have hx' := normPowLeIdeal_pow_le nΩ hn hn1 p hp.out.ne_zero (nΩ (p : Ω)) p hx
    rw [mem_normPowLeIdeal] at hx'
    have hle : nΩ x ≤ nΩ (p : Ω) := (pow_le_pow_iff_left₀ (zero_le) (zero_le) hp.out.ne_zero).1 hx'
    by_cases hp0 : (p : Ω) = 0
    · rw [hp0, hn.1] at hle
      rw [hz x (le_antisymm hle (zero_le))]
      exact Ideal.zero_mem _
    · exact Ideal.mem_span_singleton.2 (hdiv x _ hle hp0)
  refine le_bot_iff.1 ?_
  calc RingHom.ker (frobenius (ModP Ω p) p) ^ p ≤ (D.map (Ideal.Quotient.mk _)) ^ p := Ideal.pow_right_mono h1 p
    _ = (D ^ p).map (Ideal.Quotient.mk _) := (Ideal.map_pow _ _ _).symm
    _ ≤ (Ideal.span {(p : Ω)}).map (Ideal.Quotient.mk (Ideal.span {(p : Ω)})) := Ideal.map_mono h2
    _ = ⊥ := Ideal.map_quotient_self _

section

variable {Ω : Type u} [CommRing Ω]

def tiltOfCompatibleRoots (a : ℕ → Ω) (ha : ∀ k, a (k + 1) ^ p = a k) : PreTilt Ω p :=
  ⟨fun n => Ideal.Quotient.mk _ (a n), fun n => by rw [← map_pow, ha]⟩

theorem pow_pow_eq_of_forall_pow_succ_eq (a : ℕ → Ω) (ha : ∀ k, a (k + 1) ^ p = a k) (n : ℕ) : a n ^ p ^ n = a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, ha, ih]

theorem untilt_tiltOfCompatibleRoots [Fact ¬IsUnit (p : Ω)] [IsAdicComplete (Ideal.span {(p : Ω)}) Ω]
    (a : ℕ → Ω) (ha : ∀ k, a (k + 1) ^ p = a k) : (tiltOfCompatibleRoots a ha).untilt = a 0 := by
  show Perfection.teichmuller p _ (tiltOfCompatibleRoots a ha) = a 0
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨a n, rfl, ?_⟩
  rw [pow_pow_eq_of_forall_pow_succ_eq a ha n]

end

theorem le_max_sub_of_isMulUltrametricSeminorm {Ω : Type*} [CommRing Ω] {nΩ : Ω → ℝ≥0} (hn : IsMulUltrametricSeminorm nΩ) (x y : Ω) :
    nΩ x ≤ max (nΩ y) (nΩ (x - y)) := by
  have h := hn.2.2.2 y (x - y)
  rwa [add_sub_cancel] at h

theorem max_eq_max_of_sub_le {Ω : Type*} [CommRing Ω] {nΩ : Ω → ℝ≥0} (hn : IsMulUltrametricSeminorm nΩ) (x y : Ω) (a : ℝ≥0)
    (h : nΩ (x - y) ≤ a) : max (nΩ x) a = max (nΩ y) a := by
  have h1 := le_max_sub_of_isMulUltrametricSeminorm hn x y
  have h2 := le_max_sub_of_isMulUltrametricSeminorm hn y x
  rw [← neg_sub, seminorm_neg hn] at h2
  apply le_antisymm
  · exact max_le (h1.trans (max_le_max le_rfl h)) (le_max_right _ _)
  · exact max_le (h2.trans (max_le_max le_rfl h)) (le_max_right _ _)

theorem le_of_forall_max_pow_eq {X Y a : ℝ≥0} (ha : a < 1) (h : ∀ M : ℕ, max X (a ^ M) = max Y (a ^ M)) : X ≤ Y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := NNReal.exists_pow_lt_of_lt_one (lt_of_le_of_lt (zero_le) hlt) ha
  have e := h M
  rw [max_eq_left hM.le] at e
  have : max Y (a ^ M) < X := max_lt hlt hM
  rw [← e] at this
  exact lt_irrefl _ this

theorem eq_of_forall_max_pow_eq {X Y a : ℝ≥0} (ha : a < 1) (h : ∀ M : ℕ, max X (a ^ M) = max Y (a ^ M)) : X = Y :=
  le_antisymm (le_of_forall_max_pow_eq ha h) (le_of_forall_max_pow_eq ha fun M => (h M).symm)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
