import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussRestricted
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def CoeffsMem {n : ℕ} (K : Ideal (WittVector p O)) (G : MvPowerSeries (Fin n) (WittVector p O)) :
    Prop :=
  ∀ I, MvPowerSeries.coeff I G ∈ K

theorem coeffsMem_add {n : ℕ} {K : Ideal (WittVector p O)}
    {G H : MvPowerSeries (Fin n) (WittVector p O)} (hG : CoeffsMem K G)
    (hH : CoeffsMem K H) : CoeffsMem K (G + H) := fun I => by
  rw [map_add]
  exact K.add_mem (hG I) (hH I)

theorem coeffsMem_sub {n : ℕ} {K : Ideal (WittVector p O)}
    {G H : MvPowerSeries (Fin n) (WittVector p O)} (hG : CoeffsMem K G)
    (hH : CoeffsMem K H) : CoeffsMem K (G - H) := fun I => by
  rw [map_sub]
  exact K.sub_mem (hG I) (hH I)

theorem coeffsMem_mul_left {n : ℕ} {K : Ideal (WittVector p O)}
    (H : MvPowerSeries (Fin n) (WittVector p O)) {G : MvPowerSeries (Fin n) (WittVector p O)}
    (hG : CoeffsMem K G) : CoeffsMem K (H * G) := fun I => by
  rw [MvPowerSeries.coeff_mul]
  exact K.sum_mem fun q _ => K.mul_mem_left _ (hG q.2)

theorem coeffsMem_mul_right {n : ℕ} {K : Ideal (WittVector p O)}
    (H : MvPowerSeries (Fin n) (WittVector p O)) {G : MvPowerSeries (Fin n) (WittVector p O)}
    (hG : CoeffsMem K G) : CoeffsMem K (G * H) := by
  rw [mul_comm]
  exact coeffsMem_mul_left H hG

theorem coeff_sub_trunc {n : ℕ} (D : ℕ) (G : MvPowerSeries (Fin n) (WittVector p O))
    (I : Fin n →₀ ℕ) :
    MvPowerSeries.coeff I (G - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) G :
        MvPowerSeries (Fin n) (WittVector p O))) =
      if I ≤ boxIndex n D then 0 else MvPowerSeries.coeff I G := by
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc']
  split_ifs <;> simp

theorem coeffsMem_sub_trunc {n : ℕ} {K : Ideal (WittVector p O)} (D : ℕ)
    (G : MvPowerSeries (Fin n) (WittVector p O))
    (h : ∀ I, ¬ I ≤ boxIndex n D → MvPowerSeries.coeff I G ∈ K) :
    CoeffsMem K (G - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) G :
      MvPowerSeries (Fin n) (WittVector p O))) := fun I => by
  rw [coeff_sub_trunc]
  split_ifs with hI
  · exact K.zero_mem
  · exact h I hI

theorem eval_eq_sum_coeff_mul_prod {n : ℕ} (x : Fin n → WittVector p O) (P : MvPolynomial (Fin n) (WittVector p O))
    (s : Finset (Fin n →₀ ℕ))
    (hs : ∀ d, d ∉ s → P.coeff d = 0) :
    MvPolynomial.eval x P = ∑ d ∈ s, P.coeff d * ∏ i, x i ^ d i := by
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_subset (fun d hd => by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 hd) (hs d h))
  intro d _ hd
  rw [MvPolynomial.notMem_support_iff.1 hd, zero_mul]

theorem eval_mem_of_coeff_mem {n : ℕ} {K : Ideal (WittVector p O)} (x : Fin n → WittVector p O)
    (P : MvPolynomial (Fin n) (WittVector p O))
    (hP : ∀ d, P.coeff d ∈ K) : MvPolynomial.eval x P ∈ K := by
  rw [MvPolynomial.eval_eq']
  exact K.sum_mem fun d _ => K.mul_mem_right _ (hP d)

theorem eval_trunc_rescaleByTeichmuller {n : ℕ} (N : ℕ) (ρ : O) (β : Fin n → O)
    (G : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPolynomial.eval (fun i => WittVector.teichmuller p (β i))
        (MvPowerSeries.trunc' (WittVector p O) (boxIndex n N) (rescaleByTeichmuller ρ G)) =
      MvPolynomial.eval (fun i => WittVector.teichmuller p (ρ * β i))
        (MvPowerSeries.trunc' (WittVector p O) (boxIndex n N) G) := by
  classical
  have hz : ∀ (H : MvPowerSeries (Fin n) (WittVector p O)) d, d ∉ Finset.Iic (boxIndex n N) →
      (MvPowerSeries.trunc' (WittVector p O) (boxIndex n N) H).coeff d = 0 := by
    intro H d hd
    rw [Finset.mem_Iic] at hd
    rw [MvPowerSeries.coeff_trunc', if_neg hd]
  rw [eval_eq_sum_coeff_mul_prod _ _ _ (hz _), eval_eq_sum_coeff_mul_prod _ _ _ (hz _)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Iic] at hd
  rw [MvPowerSeries.coeff_trunc', MvPowerSeries.coeff_trunc', if_pos hd, if_pos hd, coeff_rescaleByTeichmuller]
  simp only [map_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : totalDegree d = ∑ i, d i := by unfold totalDegree; exact Finsupp.sum_fintype _ _ (by simp)
  rw [this]
  ring

theorem exists_le_boxIndex_of_finite {n : ℕ} (S : Set (Fin n →₀ ℕ)) (hS : S.Finite) (m : ℕ) :
    ∃ D, m ≤ D ∧ ∀ I ∈ S, I ≤ boxIndex n D := by
  refine ⟨m + hS.toFinset.sup totalDegree, Nat.le_add_right _ _, fun I hI => ?_⟩
  rw [le_boxIndex_iff]
  intro i
  have h1 : totalDegree I ≤ hS.toFinset.sup totalDegree := Finset.le_sup (hS.mem_toFinset.mpr hI)
  exact (le_totalDegree I i).trans (h1.trans (Nat.le_add_left _ _))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison
