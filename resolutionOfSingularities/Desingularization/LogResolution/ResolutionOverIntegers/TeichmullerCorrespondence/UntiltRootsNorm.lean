import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.ElementarySymmetricRootBounds
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
open _root_.Polynomial
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def untiltFieldAbsoluteValue (V : PerfectCompleteValuation p O) (ξ : WittVector p O) [IsDomain (UntiltRing V ξ)] (hC : UntiltFieldIsValued V)
    (hξ : IsDistinguished V ξ) :
    AbsoluteValue (UntiltField V ξ) ℝ where
  toFun z := (untiltFieldNorm V ξ z : ℝ)
  map_mul' x y := by
    rw [(hC ξ hξ).2.2.1 x y, NNReal.coe_mul]
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' z := by
    rw [NNReal.coe_eq_zero]
    exact (hC ξ hξ).2.2.2.2.1 z
  add_le' x y := by
    have h := (hC ξ hξ).2.2.2.1 x y
    have h2 : (untiltFieldNorm V ξ (x + y) : ℝ) ≤ max (untiltFieldNorm V ξ x : ℝ) (untiltFieldNorm V ξ y) := by exact_mod_cast h
    refine h2.trans (max_le ?_ ?_)
    · linarith [NNReal.coe_nonneg (untiltFieldNorm V ξ y)]
    · linarith [NNReal.coe_nonneg (untiltFieldNorm V ξ x)]

theorem isNonarchimedean_untiltFieldAbsoluteValue (V : PerfectCompleteValuation p O) (ξ : WittVector p O) [IsDomain (UntiltRing V ξ)] (hC : UntiltFieldIsValued V)
    (hξ : IsDistinguished V ξ) :
    IsNonarchimedean (untiltFieldAbsoluteValue V ξ hC hξ) := by
  intro x y
  show (untiltFieldNorm V ξ (x + y) : ℝ) ≤ max (untiltFieldNorm V ξ x : ℝ) (untiltFieldNorm V ξ y)
  exact_mod_cast (hC ξ hξ).2.2.2.1 x y

theorem untiltFieldAbsoluteValue_algebraMap_mk (V : PerfectCompleteValuation p O) (ξ : WittVector p O) [IsDomain (UntiltRing V ξ)] (hC : UntiltFieldIsValued V)
    (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltFieldAbsoluteValue V ξ hC hξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x)) = (untiltNorm V ξ x : ℝ) := by
  show (untiltFieldNorm V ξ _ : ℝ) = _
  rw [(hC ξ hξ).2.2.2.2.2.1, (hC ξ hξ).1]

theorem coeff_X_pow_add_sum_C_mul_X_pow {R : Type*} [CommRing R] {D : ℕ} (c : Fin D → R) (i : Fin D) :
    (X ^ D + ∑ j : Fin D, C (c j) * X ^ (D - 1 - (j : ℕ)) : R[X]).coeff (D - 1 - (i : ℕ)) = c i := by
  have hi := i.2
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff,
    Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hji
    rw [coeff_C_mul_X_pow, if_neg]
    intro h
    apply hji
    apply Fin.ext
    have := j.2
    omega
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sup_untiltNorm_roots_pow_eq_sup_coeff_pow (V : PerfectCompleteValuation p O) (hC : UntiltFieldIsValued V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {D : ℕ}
    (hD : 1 ≤ D)
    (b lam : Fin D → WittVector p O)
    (hpoly : (X ^ D + ∑ i : Fin D, C (Ideal.Quotient.mk (Ideal.span {ξ}) (b i)) * X ^ (D - 1 - (i : ℕ)) :
        (UntiltRing V ξ)[X]) = ∏ k : Fin D, (X - C (Ideal.Quotient.mk (Ideal.span {ξ}) (lam k))))
    (E : ℕ) (hE : ∀ i : Fin D, ((i : ℕ) + 1) ∣ E) :
    (Finset.univ.sup fun k => untiltNorm V ξ (lam k)) ^ E =
      Finset.univ.sup fun i : Fin D => untiltNorm V ξ (b i) ^ (E / ((i : ℕ) + 1)) := by
  haveI : IsDomain (UntiltRing V ξ) := (hC ξ hξ).2.1
  set av := untiltFieldAbsoluteValue V ξ hC hξ with hav_def
  have hmk : ∀ x : WittVector p O,
      (untiltNorm V ξ x : ℝ) = av (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x)) :=
    fun x => (untiltFieldAbsoluteValue_algebraMap_mk V ξ hC hξ x).symm
  set μ : Fin D → UntiltField V ξ := fun k => algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (lam k)) with hμ
  set s : Multiset (UntiltField V ξ) := Finset.univ.val.map μ with hs
  have hcard : Multiset.card s = D := by simp [s]
  have hpoly' : (X ^ D + ∑ i : Fin D, C (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (b i))) *
      X ^ (D - 1 - (i : ℕ)) : (UntiltField V ξ)[X]) = (s.map fun t => X - C t).prod := by
    have := congrArg (Polynomial.map (algebraMap (UntiltRing V ξ) (UntiltField V ξ))) hpoly
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub] at this
    rw [this, hs, Multiset.map_map]
    rfl
  have hcoef : ∀ i : Fin D, av (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (b i))) =
      av (s.esymm ((i : ℕ) + 1)) := by
    intro i
    have hi := i.2
    have h1 := coeff_X_pow_add_sum_C_mul_X_pow (fun j => algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (b j))) i
    rw [hpoly', Multiset.prod_X_sub_C_coeff s (by rw [hcard]; omega), hcard] at h1
    have e : D - (D - 1 - (i : ℕ)) = (i : ℕ) + 1 := by omega
    rw [e] at h1
    rw [← h1, map_mul, map_pow, AbsoluteValue.map_neg, AbsoluteValue.map_one, one_pow, one_mul]
  obtain ⟨k0, -, hk0⟩ :=
    Finset.exists_max_image Finset.univ (fun k => av (μ k)) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  have hmax : ∀ x ∈ s, av x ≤ av (μ k0) := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hk0 k (Finset.mem_univ _)
  obtain ⟨hle, i0, hi1, hi2, heq⟩ := GaussNormRoots.esymm_le_pow_and_exists_eq_of_max_root (isNonarchimedean_untiltFieldAbsoluteValue V ξ hC hξ) s
    (Multiset.mem_map_of_mem _ (Finset.mem_univ_val k0)) hmax
  rw [hcard] at hi2
  have hsup : Finset.univ.sup (fun k => untiltNorm V ξ (lam k)) = untiltNorm V ξ (lam k0) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun k => untiltNorm V ξ (lam k))
      (Finset.mem_univ k0))
    have := hk0 k (Finset.mem_univ _)
    rw [← NNReal.coe_le_coe, hmk, hmk]
    exact this
  rw [hsup]
  have h0 : 0 ≤ av (μ k0) := av.nonneg _
  apply le_antisymm
  · have hi : i0 - 1 < D := by omega
    refine le_trans ?_ (Finset.le_sup (f := fun i : Fin D => untiltNorm V ξ (b i) ^ (E / ((i : ℕ) + 1)))
      (Finset.mem_univ ⟨i0 - 1, hi⟩))
    have he : i0 - 1 + 1 = i0 := by omega
    obtain ⟨q, hq⟩ := hE ⟨i0 - 1, hi⟩
    simp only [he] at hq ⊢
    rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_pow, hmk, hmk, hcoef ⟨i0 - 1, hi⟩]
    simp only [he]
    rw [heq, hq, Nat.mul_div_cancel_left q (by omega), pow_mul]
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨q, hq⟩ := hE i
    rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_pow, hmk, hmk, hcoef i, hq,
      Nat.mul_div_cancel_left q (by omega), pow_mul]
    exact pow_le_pow_left₀ (av.nonneg _) (hle _) q

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction
