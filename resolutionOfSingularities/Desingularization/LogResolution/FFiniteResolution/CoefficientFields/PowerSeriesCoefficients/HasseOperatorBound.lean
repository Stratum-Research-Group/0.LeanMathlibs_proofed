import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ThickValuationBound

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {σ : Type*} [DecidableEq σ] {K : Type*} [Field K] (v : Valuation K ℝ≥0)

def coeffLeOneSubmonoid : Submonoid (MvPowerSeries σ K) where
  carrier := {f | ∀ A, v (MvPowerSeries.coeff A f) ≤ 1}
  mul_mem' := by
    intro f g hf hg A
    rw [MvPowerSeries.coeff_mul]
    refine Valuation.map_sum_le v (fun x _ => ?_)
    rw [map_mul]
    exact mul_le_one' (hf _) (hg _)
  one_mem' := by
    intro A
    rw [MvPowerSeries.coeff_one]
    split_ifs <;> simp

theorem mem_coeffLeOneSubmonoid_iff (f : MvPowerSeries σ K) : f ∈ coeffLeOneSubmonoid v ↔ ∀ A, v (MvPowerSeries.coeff A f) ≤ 1 := Iff.rfl

theorem C_add_X_mem_coeffLeOneSubmonoid (a : K) (ha : v a ≤ 1) (i : σ) :
    (MvPowerSeries.C a + MvPowerSeries.X i : MvPowerSeries σ K) ∈ coeffLeOneSubmonoid v := by
  rw [mem_coeffLeOneSubmonoid_iff]
  intro A
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  refine le_trans (Valuation.map_add v _ _) (max_le ?_ ?_) <;> split_ifs <;> simp [ha]

theorem valuation_coeff_pow_char_le [CharP K p] (g : MvPowerSeries σ K) (B : σ →₀ ℕ) (G : ℝ≥0)
    (hG : ∀ m : σ →₀ ℕ, p • m = B → v (MvPowerSeries.coeff m g) ^ p ≤ G) :
    v (MvPowerSeries.coeff B (g ^ p)) ≤ G := by
  have : CharP (MvPowerSeries σ K) p :=
    charP_of_injective_algebraMap (algebraMap K (MvPowerSeries σ K)).injective p
  set P : MvPowerSeries σ K :=
    ∑ m ∈ Finset.Iic B, MvPowerSeries.monomial m (MvPowerSeries.coeff m g) with hP
  have hR : ∀ A ≤ B, MvPowerSeries.coeff A (g - P) = 0 := by
    intro A hA
    rw [map_sub, hP, map_sum]
    simp only [MvPowerSeries.coeff_monomial]
    simp [Finset.sum_ite_eq, Finset.mem_Iic, hA]
  have hRmul : ∀ S : MvPowerSeries σ K, MvPowerSeries.coeff B ((g - P) * S) = 0 := by
    intro S
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hR x.1 (by rw [← hx]; exact le_self_add), zero_mul]
  have hgp : g ^ p = P ^ p + (g - P) ^ p := by
    rw [← add_pow_char]; congr 1; abel
  have hRp : MvPowerSeries.coeff B ((g - P) ^ p) = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
    rw [hk, pow_succ', hRmul]
  have hPp : P ^ p = ∑ m ∈ Finset.Iic B, MvPowerSeries.monomial (p • m) (MvPowerSeries.coeff m g ^ p) := by
    rw [hP, sum_pow_char]
    simp only [MvPowerSeries.monomial_pow]
  rw [hgp, map_add, hRp, add_zero, hPp, map_sum]
  refine Valuation.map_sum_le v (fun m _ => ?_)
  rw [MvPowerSeries.coeff_monomial]
  split_ifs with h
  · rw [map_pow]; exact hG m h.symm
  · simp

end

def geomSum (p N : ℕ) : ℕ := ∑ k ∈ Finset.range N, p ^ k

theorem geomSum_succ (p N : ℕ) : geomSum p (N + 1) = p * geomSum p N + 1 := by
  rw [geomSum, Finset.sum_range_succ', pow_zero, geomSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

theorem geomSum_succ_add_one_le (k : ℕ) : geomSum p (k + 1) + 1 ≤ 2 * p ^ k := by
  induction k with
  | zero => simp [geomSum]
  | succ k ihk =>
    rw [geomSum_succ p (k + 1), pow_succ]
    have h2 : 2 ≤ p := hp.out.two_le
    have := Nat.mul_le_mul_left p ihk
    nlinarith

theorem exists_const_mul_valuation_pow_le_of_isThick {K : Type u} [Field K] [CharP K p] (v : Valuation K ℝ≥0) (hth : ThickLocalUniformization.IsThick p v) {n : ℕ}
    (τ : Fin n → K) (hτ : PBasisAndFrobeniusFiniteness.IsPBasis p τ) :
    ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 ∧ ∀ (a : (Fin n → Fin p) → K) (I : Fin n → Fin p),
      c * v (a I) ^ p ≤ v (∑ J, PBasisAndFrobeniusFiniteness.pMonomial p τ J * a J ^ p) := by
  classical
  let e := Fintype.equivFin (Fin n → Fin p)
  let b : Fin (Fintype.card (Fin n → Fin p)) → K := fun j => PBasisAndFrobeniusFiniteness.pMonomial p τ (e.symm j)
  have hsum : ∀ a : (Fin n → Fin p) → K,
      ∑ j, b j * (a (e.symm j)) ^ p = ∑ J, PBasisAndFrobeniusFiniteness.pMonomial p τ J * a J ^ p := by
    intro a
    exact Equiv.sum_comp e.symm (fun J => PBasisAndFrobeniusFiniteness.pMonomial p τ J * a J ^ p)
  have hind : ThickLocalUniformization.IsPIndependent p b := by
    intro a ha j
    have h0 := (hτ 0).unique (y₁ := fun J => a (e J)) (y₂ := fun _ => 0) ?_ ?_
    · have := congrFun h0 (e.symm j)
      simpa using this
    · rw [← hsum (fun J => a (e J))]
      simp only [Equiv.apply_symm_apply]
      exact ha.symm
    · simp [zero_pow hp.out.ne_zero]
  obtain ⟨c, hc0, hc⟩ := hth _ b hind
  refine ⟨min c 1, lt_min hc0 one_pos, min_le_right _ _, fun a I => ?_⟩
  have := hc (fun j => a (e.symm j)) (e I)
  simp only [Equiv.symm_apply_apply] at this
  rw [hsum] at this
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ThickValuationBound

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ThickValuationBound

theorem hasseOperatorBound_of_prime (p : ℕ) [Fact p.Prime] : HasseOperatorBound.{u} p := by
  intro K _ _ v hthick n τ hτ hτ1 T hT0 hTτ
  classical
  obtain ⟨c, hc0, hc1, hc⟩ := exists_const_mul_valuation_pow_le_of_isThick v hthick τ hτ
  have hTmon : ∀ I : Fin n → Fin p, T (PBasisAndFrobeniusFiniteness.pMonomial p τ I) ∈ coeffLeOneSubmonoid v := by
    intro I
    rw [PBasisAndFrobeniusFiniteness.pMonomial, map_prod]
    refine Submonoid.prod_mem _ (fun i _ => ?_)
    rw [map_pow, hTτ]
    exact Submonoid.pow_mem _ (C_add_X_mem_coeffLeOneSubmonoid v _ (hτ1 i) i) _
  have key : ∀ N (h : K) (J : Fin n →₀ ℕ), (∀ i, J i < p ^ N) →
      c ^ geomSum p N * v (MvPowerSeries.coeff J (T h)) ≤ v h := by
    intro N
    induction N with
    | zero =>
      intro h J hJ
      have : J = 0 := by ext i; simpa using hJ i
      subst this
      simp [geomSum, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
    | succ N ih =>
      intro h J hJ
      obtain ⟨a, ha, -⟩ := hτ h
      subst ha
      suffices hsuf : v (MvPowerSeries.coeff J (T (∑ I, PBasisAndFrobeniusFiniteness.pMonomial p τ I * a I ^ p))) ≤
          v (∑ I, PBasisAndFrobeniusFiniteness.pMonomial p τ I * a I ^ p) * (c ^ geomSum p (N + 1))⁻¹ by
        rw [le_mul_inv_iff₀ (pow_pos hc0 _)] at hsuf
        rw [mul_comm]; exact hsuf
      rw [map_sum, map_sum]
      refine Valuation.map_sum_le v (fun I _ => ?_)
      rw [map_mul, map_pow, MvPowerSeries.coeff_mul]
      refine Valuation.map_sum_le v (fun x hx => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [map_mul]
      refine le_trans (mul_le_of_le_one_left' ((mem_coeffLeOneSubmonoid_iff v _).1 (hTmon I) x.1)) ?_
      refine valuation_coeff_pow_char_le v _ _ _ (fun m hm => ?_)
      have hmN : ∀ i, m i < p ^ N := by
        intro i
        have h1 : p * m i ≤ J i := by
          have : (p • m) i ≤ J i := by
            rw [hm, ← hx]; simp
          simpa using this
        exact Nat.lt_of_mul_lt_mul_left (a := p) (lt_of_le_of_lt h1 (by rw [← pow_succ']; exact hJ i))
      have h1 := ih (a I) m hmN
      have h2 := hc a I
      rw [le_mul_inv_iff₀ (pow_pos hc0 _)]
      calc v (MvPowerSeries.coeff m (T (a I))) ^ p * c ^ geomSum p (N + 1)
          = c * (c ^ geomSum p N * v (MvPowerSeries.coeff m (T (a I)))) ^ p := by rw [geomSum_succ]; ring
        _ ≤ c * v (a I) ^ p := by gcongr
        _ ≤ _ := h2
  refine ⟨c ^ 2, pow_pos hc0 2, fun h J => ?_⟩
  have hex : ∃ N, ∀ i, J i < p ^ N :=
    ⟨J.degree, fun i => lt_of_le_of_lt (Finsupp.le_degree i J) (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)⟩
  have hle : (c ^ 2) ^ J.degree ≤ c ^ geomSum p (Nat.find hex) := by
    rcases hN0 : Nat.find hex with _ | k
    · simp only [geomSum, Finset.range_zero, Finset.sum_empty, pow_zero]
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hc1)
    · obtain ⟨i, hi⟩ : ∃ i, p ^ k ≤ J i := by
        have := Nat.find_min hex (show k < Nat.find hex by omega)
        simp only [not_forall, not_lt] at this; exact this
      rw [← pow_mul]
      apply pow_le_pow_of_le_one (by positivity) hc1
      have h3 := geomSum_succ_add_one_le (p := p) k
      have h4 := Finsupp.le_degree i J
      linarith
  calc v (MvPowerSeries.coeff J (T h)) * (c ^ 2) ^ J.degree
      ≤ v (MvPowerSeries.coeff J (T h)) * c ^ geomSum p (Nat.find hex) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c ^ geomSum p (Nat.find hex) * v (MvPowerSeries.coeff J (T h)) := mul_comm _ _
    _ ≤ v h := key _ h J (Nat.find_spec hex)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
