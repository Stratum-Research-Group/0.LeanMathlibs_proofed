import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussUpperBound
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def zerothWittCoeff {n : ℕ} (G : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries (Fin n) O :=
  fun J => (MvPowerSeries.coeff J G).coeff 0

theorem coeff_zerothWittCoeff {n : ℕ} (G : MvPowerSeries (Fin n) (WittVector p O)) (J : Fin n →₀ ℕ) :
    MvPowerSeries.coeff J (zerothWittCoeff G) = (MvPowerSeries.coeff J G).coeff 0 := rfl

theorem eval_eq_sum_of_coeff_eq_zero {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (P : MvPolynomial (Fin n) R)
    (s : Finset (Fin n →₀ ℕ)) (hs : ∀ d, d ∉ s → P.coeff d = 0) :
    MvPolynomial.eval x P = ∑ d ∈ s, P.coeff d * ∏ i, x i ^ d i := by
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_subset (fun d hd => by
    by_contra h; exact (MvPolynomial.mem_support_iff.1 hd) (hs d h))
  intro d _ hd
  rw [MvPolynomial.notMem_support_iff.1 hd, zero_mul]

theorem eval_trunc_sub_teichmuller_eval_mem_span {n : ℕ} (ε : Fin n → O) (D : ℕ)
    (G : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPolynomial.eval (fun i => WittVector.teichmuller p (ε i))
        (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) G) -
      WittVector.teichmuller p
        (MvPolynomial.eval ε (MvPowerSeries.trunc' O (boxIndex n D) (zerothWittCoeff G))) ∈
        Ideal.span {(p : WittVector p O)} := by
  classical
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
    WittVector.constantCoeff_apply (x := WittVector.teichmuller p _),
    WittVector.teichmuller_coeff_zero]
  have hz : ∀ (R : Type u) [CommRing R] (H : MvPowerSeries (Fin n) R) d,
      d ∉ Finset.Iic (boxIndex n D) → (MvPowerSeries.trunc' R (boxIndex n D) H).coeff d = 0 := by
    intro R _ H d hd
    rw [Finset.mem_Iic] at hd
    rw [MvPowerSeries.coeff_trunc', if_neg hd]
  rw [eval_eq_sum_of_coeff_eq_zero _ _ _ (hz (WittVector p O) G), eval_eq_sum_of_coeff_eq_zero _ _ _ (hz O (zerothWittCoeff G)), map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Iic] at hd
  rw [MvPowerSeries.coeff_trunc', MvPowerSeries.coeff_trunc', if_pos hd, if_pos hd, coeff_zerothWittCoeff,
    map_mul, map_prod]
  simp only [map_pow, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison
