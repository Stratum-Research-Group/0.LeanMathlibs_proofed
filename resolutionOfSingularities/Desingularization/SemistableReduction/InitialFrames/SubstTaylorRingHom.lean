import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.SubstTaylor
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

noncomputable def substTaylorRingHom (Z : Y.FullHull) : L.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
  (substAlgHom (hasSubst_originLift Z)).toRingHom.comp Y.taylor

theorem substTaylorRingHom_apply (Z : Y.FullHull) (x : L.KK) : substTaylorRingHom Z x = substTaylor Z x := by
  simp [substTaylorRingHom, substTaylor]

theorem constantCoeff_substTaylor (Z : Y.FullHull) (x : L.KK) : constantCoeff (substTaylor Z x) = x := by
  unfold substTaylor
  rw [Desingularization.Ultralimits.CoefficientVanishing.constantCoeff_subst_of_constantCoeff_eq_zero (fun a => (Z.lift_int a).2), Y.constantCoeff_taylor]

theorem substTaylor_eq_C_of_eval_eq_zero (Z : Y.FullHull) (x : L.KK) (f : Polynomial E.Q) (hf : f ≠ 0)
    (hfK : ∀ i, f.coeff i ∈ L.K') (hx : f.eval (x : E.Q) = 0) : substTaylor Z x = C (x : E.Q) := by
  have : IsAlgClosed E.Q := E.big.ac
  set T := substTaylor Z x with hTdef
  have key : f.eval₂ C T = 0 := by
    rw [Polynomial.eval₂_eq_sum_range]
    have hs : (∑ i ∈ Finset.range (f.natDegree + 1),
        (⟨f.coeff i, L.le₂ (hfK i)⟩ : L.KK) * x ^ i) = 0 := by
      apply Subtype.ext
      rw [Subfield.coe_zero, ← hx, Polynomial.eval_eq_sum_range]
      push_cast; rfl
    have h2 := congrArg (substTaylorRingHom Z) hs
    rw [map_zero, map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, substTaylorRingHom_apply, substTaylorRingHom_apply, hTdef]
    congr 1
    exact (substTaylor_baseField Z ⟨f.coeff i, hfK i⟩).symm
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hf
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f))
  rw [← hfac, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod,
    Multiset.map_map] at key
  rcases mul_eq_zero.1 key with h | h
  · exact absurd (C_injective (h.trans (map_zero C).symm) : f.leadingCoeff = 0) hlc
  · obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    simp only [Function.comp_apply, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at hb0
    have hTb : T = C b := sub_eq_zero.1 hb0
    have hc := constantCoeff_substTaylor Z x
    rw [← hTdef, hTb, constantCoeff_C] at hc
    rw [hTb, hc]

theorem isAlgebraic_over_baseField_of_mem_subtowerField (x : E.Q) (hx : x ∈ L.Kj) : ∃ f : Polynomial E.Q, f ≠ 0 ∧ (∀ i, f.coeff i ∈ L.K') ∧
    f.eval x = 0 := by
  classical
  obtain ⟨d, e, b, hb, hspan, -⟩ := L.rad
  choose c hcK hc using fun k : Fin (d + 1) => hspan (x ^ (k : ℕ)) (pow_mem hx _)
  let v : Fin (d + 1) → (Fin d → L.K') := fun k i => ⟨c k i, hcK k i⟩
  have hli : ¬ LinearIndependent L.K' v := fun h => by
    have := h.fintype_card_le_finrank; simp at this
  obtain ⟨g, hg, k0, hk0⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨∑ k : Fin (d + 1), Polynomial.C (g k : E.Q) * Polynomial.X ^ (k : ℕ), ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun f => Polynomial.coeff f (k0 : ℕ)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single k0 (fun k _ hk => if_neg (fun h => hk (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
    exact hk0 (Subtype.ext this)
  · intro i
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    exact sum_mem fun k _ => by split_ifs <;> simp [(g k).2]
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have h1 : ∀ k : Fin (d + 1), (g k : E.Q) * x ^ (k : ℕ) = ∑ i, (g k : E.Q) * c k i * b i := by
      intro k; rw [hc k, Finset.mul_sum]; simp only [mul_assoc]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := congrArg (fun w => ((w i : L.K') : E.Q)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Subfield.coe_zero] at h2
    push_cast at h2
    rw [← Finset.sum_mul, h2, zero_mul]

theorem subtowerField_le_completedField : L.Kj ≤ L.KK := by
  rw [L.KK_eq]; exact L.Kj_le.trans le_sup_left

theorem substTaylor_subtowerField (Z : Y.FullHull) (x : E.Q) (hx : x ∈ L.Kj) : substTaylor Z ⟨x, subtowerField_le_completedField hx⟩ = C x := by
  obtain ⟨f, hf, hfK, hfx⟩ := isAlgebraic_over_baseField_of_mem_subtowerField x hx
  exact substTaylor_eq_C_of_eval_eq_zero Z _ f hf hfK hfx
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
