import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.HenselPoint
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition

section
variable {τ : Type*} {R : Type*} [CommRing R]

def orderInY (n : ℕ) : Ideal (MvPowerSeries τ R) where
  carrier := {F | ∀ K : τ →₀ ℕ, K.degree < n → coeff K F = 0}
  add_mem' := by
    intro a b ha hb K hK
    simp only [Set.mem_setOf_eq] at ha hb
    rw [map_add, ha K hK, hb K hK, add_zero]
  zero_mem' := by intro K _; simp
  smul_mem' := by
    intro c F hF K hK
    classical
    simp only [Set.mem_setOf_eq] at hF
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : x.2.degree ≤ K.degree := by rw [← hx, map_add]; omega
    rw [hF x.2 (by omega), mul_zero]

lemma orderY_mul {a b : ℕ} {F G : MvPowerSeries τ R} (hF : F ∈ orderInY a) (hG : G ∈ orderInY b) :
    F * G ∈ orderInY (a + b) := by
  classical
  intro K hK
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h | h
  · rw [hF _ h, zero_mul]
  · rw [hG _ (by omega), mul_zero]

lemma orderY_mono {a b : ℕ} (h : a ≤ b) {F : MvPowerSeries τ R} (hF : F ∈ orderInY b) : F ∈ orderInY a :=
  fun K hK => hF K (by omega)

lemma mem_orderY_zero (F : MvPowerSeries τ R) : F ∈ orderInY 0 := fun K hK => by omega

lemma mem_orderY_one {F : MvPowerSeries τ R} : F ∈ orderInY 1 ↔ constantCoeff F = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h K hK
    have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, h]

lemma eq_zero_of_orderY {F : MvPowerSeries τ R} (h : ∀ n, F ∈ orderInY n) : F = 0 := by
  ext K; rw [map_zero]; exact h (K.degree + 1) K (by omega)

lemma coeff_mul_of_orderY [DecidableEq τ] {n : ℕ} {a Δ : MvPowerSeries τ R} (hΔ : Δ ∈ orderInY n)
    {K : τ →₀ ℕ} (hK : K.degree = n) : coeff K (a * Δ) = constantCoeff a * coeff K Δ := by
  rw [coeff_mul, Finset.sum_eq_single (0, K)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hd : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
    rcases Nat.eq_zero_or_pos x.1.degree with h0 | h0
    · exfalso; apply hne
      have h1 : x.1 = 0 := (Finsupp.degree_eq_zero_iff _).1 h0
      ext <;> simp [h1, ← hx]
    · rw [hΔ x.2 (by omega), mul_zero]
  · intro h; exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp

end

section
variable {P : Type*} [CommRing P] {R : Type*} [CommRing R] [Algebra P R] {τ : Type*} {j : ℕ}
variable (φ ψ : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries τ R)

lemma C_eq_algebraMap (a : P) : (C a : MvPowerSeries (Fin j) P) = algebraMap P _ a := rfl

lemma sub_decomposition (g : MvPowerSeries (Fin j) P) :
    φ g - ψ g = ∑ m, (φ (X m) * (φ (henselPoint m g) - ψ (henselPoint m g)) + (φ (X m) - ψ (X m)) * ψ (henselPoint m g)) := by
  conv_lhs => rw [exists_decomposition g]
  simp only [map_add, map_sum, map_mul, C_eq_algebraMap, AlgHom.commutes]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

lemma pderiv_decomposition (l : Fin j) (g : MvPowerSeries (Fin j) P) :
    MvPowerSeries.pderiv (R := P) l g = ∑ m, (MvPowerSeries.pderiv (R := P) l (X m) * henselPoint m g + X m * MvPowerSeries.pderiv (R := P) l (henselPoint m g)) := by
  conv_lhs => rw [exists_decomposition g]
  simp only [map_add, map_sum, Derivation.leibniz, pderiv_C, zero_add, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

variable (F : ℕ → Ideal (MvPowerSeries τ R))
  (hF1 : ∀ M x y, x ∈ F 1 → y ∈ F M → x * y ∈ F (M + 1)) (hF0 : ∀ x, x ∈ F 0)
  (hsep : ∀ n x, (∀ M, ∃ y ∈ F M, x - y ∈ orderInY n) → x ∈ orderInY n)
  (hφ1 : ∀ l, φ (X l) ∈ F 1)
include hF1 hF0 hsep hφ1

lemma descent_orderY (n : ℕ) (hn : 1 ≤ n) (hΔ : ∀ l, φ (X l) - ψ (X l) ∈ orderInY n) (g : MvPowerSeries (Fin j) P) :
    φ g - ψ g - ∑ l, ψ (MvPowerSeries.pderiv (R := P) l g) * (φ (X l) - ψ (X l)) ∈ orderInY (n + 1) := by
  classical
  set Δ := fun l => φ (X l) - ψ (X l) with hΔdef
  set S := fun h : MvPowerSeries (Fin j) P => ∑ l, ψ (MvPowerSeries.pderiv (R := P) l h) * Δ l with hS
  have hSn : ∀ h, S h ∈ orderInY n := fun h =>
    Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hΔ l)
  have key : ∀ h, φ h - ψ h - S h = ∑ m, (φ (X m) * (φ (henselPoint m h) - ψ (henselPoint m h) - S (henselPoint m h)) +
      Δ m * S (henselPoint m h)) := by
    intro h
    have h1 := sub_decomposition φ ψ h
    have h2 : S h = ∑ m, (ψ (henselPoint m h) * Δ m + ψ (X m) * S (henselPoint m h)) := by
      simp only [hS]
      rw [show ∑ l, ψ (MvPowerSeries.pderiv (R := P) l h) * Δ l = ∑ l, ∑ m, (ψ (MvPowerSeries.pderiv (R := P) l (X m)) * ψ (henselPoint m h) +
          ψ (X m) * ψ (MvPowerSeries.pderiv (R := P) l (henselPoint m h))) * Δ l from Finset.sum_congr rfl fun l _ => by
            rw [pderiv_decomposition _ h, map_sum, Finset.sum_mul]; simp only [map_add, map_mul]]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single m]
        · rw [pderiv_X_self, map_one, one_mul]
        · intro l _ hl; rw [pderiv_X_of_ne (Ne.symm hl), map_zero, zero_mul, zero_mul]
        · simp
      · exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hΔdef]; ring
  apply hsep
  intro M
  induction M generalizing g with
  | zero => exact ⟨_, hF0 _, by rw [sub_self]; exact Ideal.zero_mem _⟩
  | succ M ih =>
    choose y hyF hy using fun m => ih (henselPoint m g)
    refine ⟨∑ m, φ (X m) * y m, Ideal.sum_mem _ fun m _ => hF1 M _ _ (hφ1 m) (hyF m), ?_⟩
    have := key g
    simp only [hS] at this
    rw [this, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun m _ => ?_
    have e : φ (X m) * (φ (henselPoint m g) - ψ (henselPoint m g) - S (henselPoint m g)) + Δ m * S (henselPoint m g) - φ (X m) * y m =
        φ (X m) * ((φ (henselPoint m g) - ψ (henselPoint m g) - S (henselPoint m g)) - y m) + Δ m * S (henselPoint m g) := by ring
    simp only [hS] at e
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hy m)) ?_
    exact orderY_mono (by omega) (orderY_mul (hΔ m) (hSn _))

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
