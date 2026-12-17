import Mathlib
import Foliation.AllRanks.Local.Slicing.CompletionToPowerSeriesFlat

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries CodimOne.Local Slicing

theorem derivation_apply_mem_pow_of_mem_pow_succ {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) (I : Ideal R) :
    ∀ (n : ℕ) (z : R), z ∈ I ^ (n + 1) → D z ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    rw [pow_succ'] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pow_succ']
      refine add_mem (Ideal.mul_mem_mul ha (ih b hb)) ?_
      rw [← pow_succ']; exact Ideal.mul_mem_right _ _ hb
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy

section Ext

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [IsLocalRing A]
  {σ : Type*} [Fintype σ] {K : Type*} [Field K] [Algebra k K]
  (φ : A →ₐ[k] MvPowerSeries σ K)
  (h1 : ∀ z n, φ z ∈ varsIdeal σ K ^ n ↔ z ∈ maximalIdeal A ^ n)
  (h2 : ∀ f n, ∃ z, f - φ z ∈ varsIdeal σ K ^ n)

noncomputable def powerSeriesApprox (f : MvPowerSeries σ K) (n : ℕ) : A := (h2 f n).choose

theorem sub_map_powerSeriesApprox_mem_pow (f : MvPowerSeries σ K) (n : ℕ) : f - φ (powerSeriesApprox φ h2 f n) ∈ varsIdeal σ K ^ n := (h2 f n).choose_spec

noncomputable def powerSeriesExtendDerFun (D : Derivation k A A) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  mvPowerSeriesAdicLimit fun n => φ (D (powerSeriesApprox φ h2 f (n + 1)))

variable {φ h2}

include h1 in
theorem powerSeriesApprox_sub_mem_pow {f : MvPowerSeries σ K} {z : A} {N : ℕ} (hz : f - φ z ∈ varsIdeal σ K ^ N) :
    powerSeriesApprox φ h2 f N - z ∈ maximalIdeal A ^ N := by
  rw [← h1, map_sub]
  have : φ (powerSeriesApprox φ h2 f N) - φ z = (f - φ z) - (f - φ (powerSeriesApprox φ h2 f N)) := by ring
  rw [this]; exact sub_mem hz (sub_map_powerSeriesApprox_mem_pow φ h2 f N)

include h1 in
theorem powerSeriesExtendDerFun_cauchy (D : Derivation k A A) (f : MvPowerSeries σ K) (n : ℕ) :
    φ (D (powerSeriesApprox φ h2 f (n + 1 + 1))) - φ (D (powerSeriesApprox φ h2 f (n + 1))) ∈ varsIdeal σ K ^ n := by
  rw [← map_sub, ← map_sub, h1]
  apply derivation_apply_mem_pow_of_mem_pow_succ D _ n
  have := powerSeriesApprox_sub_mem_pow h1 (h2 := h2) (N := n + 1) (z := powerSeriesApprox φ h2 f (n + 1 + 1))
    (varsIdeal_pow_antitone (by omega) (sub_map_powerSeriesApprox_mem_pow φ h2 f (n + 1 + 1)))
  rw [← neg_sub]; exact neg_mem this

include h1 in

theorem powerSeriesExtendDerFun_sub_map_mem_pow (D : Derivation k A A) {f : MvPowerSeries σ K} {z : A} {N : ℕ} (hz : f - φ z ∈ varsIdeal σ K ^ (N + 1)) :
    powerSeriesExtendDerFun φ h2 D f - φ (D z) ∈ varsIdeal σ K ^ N := by
  have h0 := mvPowerSeriesAdicLimit_sub_mem (g := fun n => φ (D (powerSeriesApprox φ h2 f (n + 1)))) (powerSeriesExtendDerFun_cauchy h1 D f) N
  have ha : powerSeriesApprox φ h2 f (N + 1) - z ∈ maximalIdeal A ^ (N + 1) := powerSeriesApprox_sub_mem_pow h1 hz
  have hb : φ (D (powerSeriesApprox φ h2 f (N + 1) - z)) ∈ varsIdeal σ K ^ N := (h1 _ _).2 (derivation_apply_mem_pow_of_mem_pow_succ D _ N _ ha)
  have e : powerSeriesExtendDerFun φ h2 D f - φ (D z) = (powerSeriesExtendDerFun φ h2 D f - φ (D (powerSeriesApprox φ h2 f (N + 1)))) + φ (D (powerSeriesApprox φ h2 f (N + 1) - z)) := by
    rw [map_sub, map_sub]; ring
  rw [e]; exact add_mem h0 hb

include h1 in
theorem powerSeriesExtendDerFun_eq_of_approx (D : Derivation k A A) {f F : MvPowerSeries σ K}
    (hF : ∀ N, ∃ z, f - φ z ∈ varsIdeal σ K ^ (N + 1) ∧ F - φ (D z) ∈ varsIdeal σ K ^ N) : powerSeriesExtendDerFun φ h2 D f = F := by
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  obtain ⟨z, hz, hFz⟩ := hF N
  have : powerSeriesExtendDerFun φ h2 D f - F = (powerSeriesExtendDerFun φ h2 D f - φ (D z)) - (F - φ (D z)) := by ring
  rw [this]; exact sub_mem (powerSeriesExtendDerFun_sub_map_mem_pow h1 D hz) hFz

variable (φ h2) in

noncomputable def powerSeriesExtendDer (D : Derivation k A A) : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) :=
  Derivation.mk'
    { toFun := powerSeriesExtendDerFun φ h2 D
      map_add' := fun f g => by
        refine powerSeriesExtendDerFun_eq_of_approx h1 D fun N => ⟨powerSeriesApprox φ h2 f (N + 1) + powerSeriesApprox φ h2 g (N + 1), ?_, ?_⟩
        · have : f + g - φ (powerSeriesApprox φ h2 f (N + 1) + powerSeriesApprox φ h2 g (N + 1)) =
              (f - φ (powerSeriesApprox φ h2 f (N + 1))) + (g - φ (powerSeriesApprox φ h2 g (N + 1))) := by rw [map_add]; ring
          rw [this]; exact add_mem (sub_map_powerSeriesApprox_mem_pow φ h2 f _) (sub_map_powerSeriesApprox_mem_pow φ h2 g _)
        · have : powerSeriesExtendDerFun φ h2 D f + powerSeriesExtendDerFun φ h2 D g - φ (D (powerSeriesApprox φ h2 f (N + 1) + powerSeriesApprox φ h2 g (N + 1))) =
              (powerSeriesExtendDerFun φ h2 D f - φ (D (powerSeriesApprox φ h2 f (N + 1)))) + (powerSeriesExtendDerFun φ h2 D g - φ (D (powerSeriesApprox φ h2 g (N + 1)))) := by
            rw [map_add, map_add]; ring
          rw [this]
          exact add_mem (powerSeriesExtendDerFun_sub_map_mem_pow h1 D (sub_map_powerSeriesApprox_mem_pow φ h2 f _)) (powerSeriesExtendDerFun_sub_map_mem_pow h1 D (sub_map_powerSeriesApprox_mem_pow φ h2 g _))
      map_smul' := fun c f => by
        refine powerSeriesExtendDerFun_eq_of_approx h1 D fun N => ⟨c • powerSeriesApprox φ h2 f (N + 1), ?_, ?_⟩
        · have : c • f - φ (c • powerSeriesApprox φ h2 f (N + 1)) = c • (f - φ (powerSeriesApprox φ h2 f (N + 1))) := by
            rw [map_smul, smul_sub]
          rw [this, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (sub_map_powerSeriesApprox_mem_pow φ h2 f _)
        · have : (RingHom.id k) c • powerSeriesExtendDerFun φ h2 D f - φ (D (c • powerSeriesApprox φ h2 f (N + 1))) =
              c • (powerSeriesExtendDerFun φ h2 D f - φ (D (powerSeriesApprox φ h2 f (N + 1)))) := by
            rw [D.map_smul, map_smul, smul_sub]; rfl
          rw [this, Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (powerSeriesExtendDerFun_sub_map_mem_pow h1 D (sub_map_powerSeriesApprox_mem_pow φ h2 f _)) }
    (fun f g => by
      show powerSeriesExtendDerFun φ h2 D (f * g) = f • powerSeriesExtendDerFun φ h2 D g + g • powerSeriesExtendDerFun φ h2 D f
      refine powerSeriesExtendDerFun_eq_of_approx h1 D fun N => ⟨powerSeriesApprox φ h2 f (N + 1) * powerSeriesApprox φ h2 g (N + 1), ?_, ?_⟩
      · have : f * g - φ (powerSeriesApprox φ h2 f (N + 1) * powerSeriesApprox φ h2 g (N + 1)) =
            f * (g - φ (powerSeriesApprox φ h2 g (N + 1))) + φ (powerSeriesApprox φ h2 g (N + 1)) * (f - φ (powerSeriesApprox φ h2 f (N + 1))) := by
          rw [map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_left _ _ (sub_map_powerSeriesApprox_mem_pow φ h2 g _)) (Ideal.mul_mem_left _ _ (sub_map_powerSeriesApprox_mem_pow φ h2 f _))
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
        have : f * powerSeriesExtendDerFun φ h2 D g + g * powerSeriesExtendDerFun φ h2 D f -
            (φ (powerSeriesApprox φ h2 f (N + 1)) * φ (D (powerSeriesApprox φ h2 g (N + 1))) + φ (powerSeriesApprox φ h2 g (N + 1)) * φ (D (powerSeriesApprox φ h2 f (N + 1)))) =
            f * (powerSeriesExtendDerFun φ h2 D g - φ (D (powerSeriesApprox φ h2 g (N + 1)))) + (f - φ (powerSeriesApprox φ h2 f (N + 1))) * φ (D (powerSeriesApprox φ h2 g (N + 1))) +
            (g * (powerSeriesExtendDerFun φ h2 D f - φ (D (powerSeriesApprox φ h2 f (N + 1)))) + (g - φ (powerSeriesApprox φ h2 g (N + 1))) * φ (D (powerSeriesApprox φ h2 f (N + 1)))) := by
          ring
        rw [this]
        refine add_mem (add_mem (Ideal.mul_mem_left _ _ (powerSeriesExtendDerFun_sub_map_mem_pow h1 D (sub_map_powerSeriesApprox_mem_pow φ h2 g _))) ?_)
          (add_mem (Ideal.mul_mem_left _ _ (powerSeriesExtendDerFun_sub_map_mem_pow h1 D (sub_map_powerSeriesApprox_mem_pow φ h2 f _))) ?_)
        · exact Ideal.mul_mem_right _ _ (varsIdeal_pow_antitone (by omega) (sub_map_powerSeriesApprox_mem_pow φ h2 f _))
        · exact Ideal.mul_mem_right _ _ (varsIdeal_pow_antitone (by omega) (sub_map_powerSeriesApprox_mem_pow φ h2 g _)))

theorem powerSeriesExtendDer_apply (D : Derivation k A A) (f : MvPowerSeries σ K) : powerSeriesExtendDer φ h1 h2 D f = powerSeriesExtendDerFun φ h2 D f := rfl

theorem powerSeriesExtendDer_map (D : Derivation k A A) (a : A) : powerSeriesExtendDer φ h1 h2 D (φ a) = φ (D a) := by
  rw [powerSeriesExtendDer_apply]
  exact powerSeriesExtendDerFun_eq_of_approx h1 D fun N => ⟨a, by simp, by simp⟩

include h1 in

theorem eq_powerSeriesExtendDer (D : Derivation k A A) (T : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hT : ∀ a, T (φ a) = φ (D a)) : T = powerSeriesExtendDer φ h1 h2 D := by
  refine Derivation.ext fun f => ?_
  rw [powerSeriesExtendDer_apply]
  refine (powerSeriesExtendDerFun_eq_of_approx h1 D fun N => ⟨powerSeriesApprox φ h2 f (N + 1), sub_map_powerSeriesApprox_mem_pow φ h2 f _, ?_⟩).symm
  rw [← hT, ← map_sub]
  exact derivation_apply_mem_pow_of_mem_pow_succ T _ N _ (sub_map_powerSeriesApprox_mem_pow φ h2 f _)

include h1 h2 in
theorem powerSeries_derivation_ext_of_eq_on_map (T T' : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K))
    (h : ∀ a, T (φ a) = T' (φ a)) : T = T' := by
  refine Derivation.ext fun f => ?_
  apply eq_of_forall_sub_mem_varsIdeal_pow
  intro N
  obtain ⟨z, hz⟩ := h2 f (N + 1)
  have : T f - T' f = T (f - φ z) - T' (f - φ z) := by rw [map_sub, map_sub, h z]; ring
  rw [this]; exact sub_mem (derivation_apply_mem_pow_of_mem_pow_succ T _ N _ hz) (derivation_apply_mem_pow_of_mem_pow_succ T' _ N _ hz)

theorem powerSeriesExtendDer_add (X Y : Derivation k A A) : powerSeriesExtendDer φ h1 h2 (X + Y) = powerSeriesExtendDer φ h1 h2 X + powerSeriesExtendDer φ h1 h2 Y :=
  (eq_powerSeriesExtendDer h1 (X + Y) _ fun a => by simp [powerSeriesExtendDer_map]).symm

theorem powerSeriesExtendDer_smul (a : A) (X : Derivation k A A) : powerSeriesExtendDer φ h1 h2 (a • X) = φ a • powerSeriesExtendDer φ h1 h2 X :=
  (eq_powerSeriesExtendDer h1 (a • X) _ fun b => by simp [powerSeriesExtendDer_map]).symm

theorem powerSeriesExtendDer_lie (X Y : Derivation k A A) :
    powerSeriesExtendDer φ h1 h2 ⁅X, Y⁆ = ⁅powerSeriesExtendDer φ h1 h2 X, powerSeriesExtendDer φ h1 h2 Y⁆ :=
  (eq_powerSeriesExtendDer h1 ⁅X, Y⁆ _ fun b => by simp [Derivation.commutator_apply, powerSeriesExtendDer_map]).symm

theorem powerSeriesExtendDer_mem_maximalIdeal (X : Derivation k A A) (hX : ∀ a, X a ∈ maximalIdeal A) (f : MvPowerSeries σ K) :
    powerSeriesExtendDer φ h1 h2 X f ∈ varsIdeal σ K := by
  have h := powerSeriesExtendDerFun_sub_map_mem_pow h1 (h2 := h2) X (N := 1) (sub_map_powerSeriesApprox_mem_pow φ h2 f 2)
  have h' : φ (X (powerSeriesApprox φ h2 f 2)) ∈ varsIdeal σ K := by
    have := (h1 (X (powerSeriesApprox φ h2 f 2)) 1).2 (by rw [pow_one]; exact hX _)
    rwa [pow_one] at this
  rw [pow_one] at h
  have e : powerSeriesExtendDer φ h1 h2 X f = (powerSeriesExtendDerFun φ h2 X f - φ (X (powerSeriesApprox φ h2 f 2))) + φ (X (powerSeriesApprox φ h2 f 2)) := by
    rw [powerSeriesExtendDer_apply]; ring
  rw [e]; exact add_mem h h'

end Ext

end Foliation.AllRanks.Local.Slicing
