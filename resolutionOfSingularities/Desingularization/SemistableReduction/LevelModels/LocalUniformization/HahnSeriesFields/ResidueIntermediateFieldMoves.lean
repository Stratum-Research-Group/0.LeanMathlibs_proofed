import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateField
open Set
open MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass

section
variable {k₀ k K κ : Type*} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k (RealHahnSeriesField κ)]
  [Algebra k₀ κ] [Algebra k₀ k] {N : ℕ}

theorem aeval_sum_monomial {L : IntermediateField k₀ κ} (x : Fin N → κ) (s : Finset (Fin N →₀ ℕ))
    (c : (Fin N →₀ ℕ) → L) :
    aeval x (∑ m ∈ s, monomial m (c m) : MvPolynomial (Fin N) L) =
      ∑ m ∈ s, (c m : κ) * ∏ i, x i ^ m i := by
  simp [aeval_monomial, Finsupp.prod_fintype]

theorem isGaussPoint_of_algebraicIndependent [hT : CoeffsInBaseField k₀ k κ] {Q : K →ₐ[k] RealHahnSeriesField κ} {a : Fin N → RealHahnSeriesField κ} (ha : ∀ j, ‖a j‖ ≤ 1)
    (h : AlgebraicIndependent (hT.residueIntermediateField Q) fun j => (a j).coeff 0) : IsGaussPoint Q a := by
  classical
  refine ⟨ha, fun f m' => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨m, hm, hmax⟩ := exists_coeff_ne_zero_norm_le Q hf
  refine (hmax m').trans ?_
  have hp : 0 < ‖Q (f.coeff m)‖ := by simpa using hm
  set g := C (f.coeff m)⁻¹ * f with hg
  have h1 : ∀ n, ‖Q (g.coeff n)‖ ≤ 1 := fun n => by
    rw [hg, coeff_C_mul, map_mul, map_inv₀, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax n) hp.le
  have h2 : g.coeff m = 1 := by rw [hg, coeff_C_mul, inv_mul_cancel₀ hm]
  have h3 : 1 ≤ ‖eval₂ (Q : K →+* RealHahnSeriesField κ) a g‖ := by
    by_contra hlt
    have h4 := (coeff_zero_eq_zero_iff (not_le.1 hlt).le).2 (not_le.1 hlt)
    rw [coeff_zero_eval₂ ha h1] at h4
    have h5 := algebraicIndependent_iff.1 h
      (∑ n ∈ g.support, monomial n (⟨(Q (g.coeff n)).coeff 0, _, h1 n, rfl⟩ : hT.residueIntermediateField Q))
      ((aeval_sum_monomial _ _ _).trans h4)
    have h6 := congrArg (coeff m) h5
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, MvPolynomial.coeff_zero_apply] at h6
    rw [if_pos (by rw [h2]; exact one_ne_zero)] at h6
    have h7 : (Q (g.coeff m)).coeff 0 = 0 := congrArg Subtype.val h6
    rw [h2, map_one, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass.coeff_zero_one] at h7
    exact one_ne_zero h7
  rw [hg, eval₂_mul, eval₂_C, norm_mul, map_inv₀, norm_inv] at h3
  exact (mul_one _).symm.trans_le ((le_inv_mul_iff₀ hp).1 h3)

theorem algebraicIndependent_of_isGaussPoint [hT : CoeffsInBaseField k₀ k κ] {Q : K →ₐ[k] RealHahnSeriesField κ} {a : Fin N → RealHahnSeriesField κ} (h : IsGaussPoint Q a) :
    AlgebraicIndependent (hT.residueIntermediateField Q) fun j => (a j).coeff 0 := by
  classical
  refine algebraicIndependent_iff.2 fun p hp => ?_
  choose l hl1 hl2 using fun x : hT.residueIntermediateField Q => hT.mem_residueIntermediateField_iff.1 x.2
  set g : MvPolynomial (Fin N) K := ∑ m ∈ p.support, monomial m (l (p.coeff m)) with hg
  have h1 : ∀ m, g.coeff m = if m ∈ p.support then l (p.coeff m) else 0 := fun m => by
    simp only [hg, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  have h2 : ∀ m, ‖Q (g.coeff m)‖ ≤ 1 := fun m => by
    rw [h1]
    split_ifs
    exacts [hl1 _, by simp]
  have h3 : ∀ m, (Q (g.coeff m)).coeff 0 = p.coeff m := fun m => by
    rw [h1]
    split_ifs with hm
    · exact (hl2 _).symm
    · simp [notMem_support_iff.1 hm]
  have h4 : (eval₂ (Q : K →+* RealHahnSeriesField κ) a g).coeff 0 = 0 := by
    rw [coeff_zero_eval₂ h.1 h2, ← hp]
    conv_rhs => rw [p.as_sum, aeval_sum_monomial]
    simp only [h3]
    refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
    · by_contra h0
      exact mem_support_iff.1 hm (by rw [h1, if_neg h0])
    · rw [← h3, notMem_support_iff.1 hm']
      simp
  have h5 := (coeff_zero_eq_zero_iff (norm_eval₂_le h.1 zero_le_one h2)).1 h4
  ext m
  rw [← h3, (coeff_zero_eq_zero_iff (h2 m)).2 ((h.2 g m).trans_lt h5)]
  simp

variable {E : Type*} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ}
variable {T : GaussPointFamily k E v N} {b : Bool} {a' : Fin N → RealHahnSeriesField κ} {Q Q' : K →ₐ[k] RealHahnSeriesField κ}

theorem residueIntermediateField_le_of_isMove [hT : CoeffsInBaseField k₀ k κ] [IsUltrametricDist E] (h : T.IsMove b a' Q Q') :
    hT.residueIntermediateField Q' ≤ hT.residueIntermediateField Q ⊔ IntermediateField.adjoin k₀ (range fun i => (a' i).coeff 0) := by
  have g1 := (isGaussPoint_of_isMove h).1
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  rintro _ ⟨f, hf, rfl⟩
  rw [h4] at hf ⊢
  generalize (if b then T.Φ else T.Φ.symm) (T.ι f) = x at hf
  rcases hf.lt_or_eq with hx | hx
  · rw [(coeff_zero_eq_zero_iff hf).2 hx]
    exact zero_mem _
  obtain ⟨p, q, hp, hq, hq1, hd⟩ := exists_norm_mul_eval₂_sub_eval₂_lt_one T ((h1 x).symm.trans hx)
  have e : ∀ p, j (eval₂ (T.ι : K →+* E) T.a p) = eval₂ (Q : K →+* RealHahnSeriesField κ) a' p := fun p => by
    rw [ResidueFieldOfClass.map_eval₂, show j.comp T.ι = Q from AlgHom.ext h2, funext h3]
  rw [← h1, map_sub, map_mul, e, e] at hd
  rw [← h1, e] at hq1
  have hm : ∀ p : MvPolynomial (Fin N) K, (∀ m, ‖T.ι (p.coeff m)‖ ≤ 1) →
      (eval₂ (Q : K →+* RealHahnSeriesField κ) a' p).coeff 0 ∈
        hT.residueIntermediateField Q ⊔ IntermediateField.adjoin k₀ (range fun i => (a' i).coeff 0) := fun p hp => by
    have hp' : ∀ m, ‖Q (p.coeff m)‖ ≤ 1 := fun m => by rw [← h2, h1]; exact hp m
    rw [coeff_zero_eval₂ g1 hp']
    refine sum_mem fun m _ => mul_mem ((le_sup_left : hT.residueIntermediateField Q ≤ _) ⟨_, hp' m, rfl⟩)
      (prod_mem fun i _ => pow_mem ?_ _)
    exact (le_sup_right : _ ≤ hT.residueIntermediateField Q ⊔ _) (IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩)
  have h5 := coeff_zero_eq_of_norm_sub_lt_one hd
  rw [coeff_zero_mul hf hq1.le] at h5
  rw [eq_div_of_mul_eq (fun h0 => ((coeff_zero_eq_zero_iff hq1.le).1 h0).ne hq1) h5]
  exact div_mem (hm p hp) (hm q hq)

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.CoeffsInBaseField
