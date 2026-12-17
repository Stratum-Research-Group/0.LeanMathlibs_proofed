import Mathlib

universe u v w

open MvPowerSeries

namespace Foliation.AllRanks.Local.GoodLocus

theorem withTopInt_one_le_of_pos {a : WithTop ℤ} (h : 0 < a) : ((1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe n =>
    have : (0 : ℤ) < n := by exact_mod_cast h
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)

theorem withTopInt_coe_add_lt_add {a b : ℤ} {x y : WithTop ℤ} (hx : (a : WithTop ℤ) ≤ x) (hy : (b : WithTop ℤ) < y) :
    ((a + b : ℤ) : WithTop ℤ) < x + y := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe y =>
      have h1 : a ≤ x := by exact_mod_cast hx
      have h2 : b < y := by exact_mod_cast hy
      exact_mod_cast (show a + b < x + y by omega)

theorem withTopInt_lt_add_of_lt_of_nonneg {a : ℤ} {x y : WithTop ℤ} (hx : (a : WithTop ℤ) < x) (hy : 0 ≤ y) :
    (a : WithTop ℤ) < x + y := by
  have := withTopInt_coe_add_lt_add (a := 0) (b := a) hy hx
  rwa [zero_add, add_comm] at this

theorem exists_rightInverse_of_linearIndependent_rows {K : Type u} [Field K] {τ : Type v} [Fintype τ] [DecidableEq τ] {q : ℕ} (w : Fin q → τ → K)
    (hw : LinearIndependent K w) :
    ∃ V : τ → Fin q → K, ∀ k l, ∑ i, w k i * V i l = (Pi.single k (1 : K) : Fin q → K) l := by
  classical
  let T : (Fin q → K) →ₗ[K] (τ → K) := ∑ k, (LinearMap.proj k : (Fin q → K) →ₗ[K] K).smulRight (w k)
  have hT : ∀ c, T c = ∑ k, c k • w k := fun c => by simp [T, LinearMap.sum_apply]
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [hT] at hc
    funext k
    exact Fintype.linearIndependent_iff.1 hw c hc k
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective T hker
  refine ⟨fun i l => G (Pi.single i 1) l, fun k l => ?_⟩
  have hwk : w k = ∑ i, w k i • (Pi.single i (1 : K) : τ → K) := by
    funext x; simp [Finset.sum_apply, Pi.single_apply]
  have hTk : T (Pi.single k 1) = w k := by
    rw [hT]; simp [Pi.single_apply]
  have hGk : G (w k) = Pi.single k 1 := by
    rw [← hTk, ← LinearMap.comp_apply, hG, LinearMap.id_apply]
  show ∑ i, w k i * G (Pi.single i 1) l = _
  calc ∑ i, w k i * G (Pi.single i 1) l = G (∑ i, w k i • (Pi.single i (1 : K) : τ → K)) l := by
        rw [map_sum, Finset.sum_apply]; simp [map_smul]
    _ = _ := by rw [← hwk, hGk]

section Core

variable {K : Type u} [Field K] {τ : Type v} [Fintype τ] [DecidableEq τ] {F : Type w} [Field F]

theorem valuation_ge_of_mem_maximalIdeal_pow (φ : MvPowerSeries τ K →+* F) (μ : AddValuation F (WithTop ℤ))
    (h0 : ∀ f, 0 ≤ μ (φ f)) (h1 : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ K), 0 < μ (φ f)) (d : ℕ) :
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ K) ^ d, (((d : ℤ)) : WithTop ℤ) ≤ μ (φ f) := by
  induction d with
  | zero => intro f _; simpa using h0 f
  | succ d ih =>
    intro f hf
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun r hr s hs => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, AddValuation.map_mul]
      have e : (((d + 1 : ℕ) : ℤ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) + ((d : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add]; congr 1; push_cast; ring
      rw [e]; exact add_le_add (withTopInt_one_le_of_pos (h1 r hr)) (ih s hs)
    · rw [map_add]; exact le_trans (le_min hx hy) (AddValuation.map_add _ _ _)

theorem valuation_coeffs_nonneg_of_torus_data (φ : MvPowerSeries τ K →+* F) (hφ : Function.Injective φ) (μ : AddValuation F (WithTop ℤ))
    (h0 : ∀ f, 0 ≤ μ (φ f)) (h1 : ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ K), 0 < μ (φ f))
    {q : ℕ} (S Z : Fin q → Derivation K (MvPowerSeries τ K) (MvPowerSeries τ K)) (w : Fin q → τ → K)
    (z : τ → MvPowerSeries τ K) (hw : LinearIndependent K w) (hz0 : ∀ i, z i ≠ 0)
    (hzm : ∀ i, z i ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ K))
    (hSz : ∀ j i, S j (z i) = algebraMap K (MvPowerSeries τ K) (w j i) * z i)
    (hSN : ∀ i j, ⁅S i, Z j - S j⁆ = 0)
    (hL : ∀ d : ℕ, ∃ L : ℕ, ∀ js : Fin L → Fin q,
      ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ K) ^ d,
        (List.ofFn fun l => (Z (js l) - S (js l)).toLinearMap).prod f ∈
          IsLocalRing.maximalIdeal (MvPowerSeries τ K) ^ (d + 1))
    (h : Fin q → F) (hθ : ∀ f, μ (φ f) ≤ μ (∑ k, h k * φ (Z k f))) : ∀ k, 0 ≤ μ (h k) := by
  classical
  by_contra hneg
  push_neg at hneg
  obtain ⟨k1, hk1⟩ := hneg
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ (fun k => μ (h k)) ⟨k1, Finset.mem_univ _⟩
  have hm0neg : μ (h k0) < 0 := lt_of_le_of_lt (hk0 k1 (Finset.mem_univ _)) hk1
  obtain ⟨m0, hm0⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hm0neg)

  obtain ⟨V, hV⟩ := exists_rightInverse_of_linearIndependent_rows w hw
  have step6 : ∃ i, μ (∑ k, h k * φ (algebraMap K _ (w k i))) ≤ (m0 : WithTop ℤ) := by
    by_contra hc
    push_neg at hc
    have key : ∑ i, (∑ k, h k * φ (algebraMap K _ (w k i))) * φ (algebraMap K _ (V i k0)) = h k0 := by
      simp only [Finset.sum_mul, _root_.mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← map_sum, hV]
      simp [Pi.single_apply]
    have hlt : (m0 : WithTop ℤ) < μ (h k0) := by
      rw [← key]
      refine AddValuation.map_lt_sum μ WithTop.coe_ne_top (fun i _ => ?_)
      rw [AddValuation.map_mul]
      exact withTopInt_lt_add_of_lt_of_nonneg (hc i) (h0 _)
    rw [← hm0] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hi⟩ := step6

  let W : Set (MvPowerSeries τ K) := {f | ∀ j, S j f = algebraMap K _ (w j i) * f}
  have hNW : ∀ j, ∀ f ∈ W, (Z j - S j) f ∈ W := by
    intro j f hf l
    have := congrArg (fun D => D f) (hSN l j)
    simp only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at this
    rw [this, hf l, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]

  have step7 : ∃ f ∈ W, μ (φ f) ≠ ⊤ ∧ ∀ j, μ (φ f) < μ (φ ((Z j - S j) f)) := by
    by_contra hc
    push_neg at hc
    have hA : ∀ n : ℕ, ∀ f ∈ W, μ (φ f) ≠ ⊤ → ∃ js : Fin n → Fin q,
        (List.ofFn fun l => (Z (js l) - S (js l)).toLinearMap).prod f ∈ W ∧
        μ (φ ((List.ofFn fun l => (Z (js l) - S (js l)).toLinearMap).prod f)) ≤ μ (φ f) := by
      intro n
      induction n with
      | zero => intro f hf _; exact ⟨Fin.elim0, by simpa using hf, by simp⟩
      | succ n ih =>
        intro f hf hft
        obtain ⟨js, hjsW, hjsle⟩ := ih f hf hft
        obtain ⟨j, hj⟩ := hc _ hjsW (ne_top_of_le_ne_top hft hjsle)
        refine ⟨Fin.cons j js, ?_, ?_⟩
        · simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, Module.End.mul_apply]
          exact hNW j _ hjsW
        · simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, Module.End.mul_apply]
          exact le_trans hj hjsle
    have hzi : μ (φ (z i)) ≠ ⊤ := by
      rw [Ne, AddValuation.top_iff, map_eq_zero_iff φ hφ]; exact hz0 i
    have hzW : z i ∈ W := fun j => hSz j i
    have hB : ∀ d : ℕ, ∃ g ∈ W, g ∈ IsLocalRing.maximalIdeal (MvPowerSeries τ K) ^ (d + 1) ∧
        μ (φ g) ≤ μ (φ (z i)) := by
      intro d
      induction d with
      | zero => exact ⟨z i, hzW, by simpa using hzm i, le_rfl⟩
      | succ d ih =>
        obtain ⟨g, hgW, hgm, hgle⟩ := ih
        obtain ⟨L, hLd⟩ := hL (d + 1)
        obtain ⟨js, hjsW, hjsle⟩ := hA L g hgW (ne_top_of_le_ne_top hzi hgle)
        exact ⟨_, hjsW, hLd js g hgm, le_trans hjsle hgle⟩
    obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.1 hzi
    obtain ⟨g, -, hgm, hgle⟩ := hB M.toNat
    have h2 := le_trans (valuation_ge_of_mem_maximalIdeal_pow φ μ h0 h1 _ g hgm) hgle
    rw [← hM] at h2
    have h3 : ((M.toNat + 1 : ℕ) : ℤ) ≤ M := by exact_mod_cast h2
    have h4 := Int.self_le_toNat M
    push_cast at h3
    omega

  obtain ⟨f, hfW, hft, hfN⟩ := step7
  obtain ⟨n0, hn0⟩ := WithTop.ne_top_iff_exists.1 hft
  have hsplit : ∑ k, h k * φ (Z k f) =
      (∑ k, h k * φ (algebraMap K _ (w k i))) * φ f + ∑ k, h k * φ ((Z k - S k) f) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Derivation.sub_apply, hfW k, map_sub, map_mul]; ring
  have hsecond : ((m0 + n0 : ℤ) : WithTop ℤ) < μ (∑ k, h k * φ ((Z k - S k) f)) := by
    refine AddValuation.map_lt_sum μ WithTop.coe_ne_top (fun k _ => ?_)
    rw [AddValuation.map_mul]
    exact withTopInt_coe_add_lt_add (by rw [hm0]; exact hk0 k (Finset.mem_univ _)) (by rw [hn0]; exact hfN k)
  have hfirst : μ ((∑ k, h k * φ (algebraMap K _ (w k i))) * φ f) ≤ ((m0 + n0 : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, ← hn0, WithTop.coe_add]; exact add_le_add hi le_rfl
  have hval : μ (∑ k, h k * φ (Z k f)) ≤ ((m0 + n0 : ℤ) : WithTop ℤ) := by
    rw [hsplit, AddValuation.map_add_eq_of_lt_left μ (lt_of_le_of_lt hfirst hsecond)]; exact hfirst
  have h5 := le_trans (hθ f) hval
  rw [← hn0] at h5
  have hm0' : m0 < 0 := by rw [← hm0] at hm0neg; exact_mod_cast hm0neg
  have h6 : n0 ≤ m0 + n0 := by exact_mod_cast h5
  omega

end Core

end Foliation.AllRanks.Local.GoodLocus
