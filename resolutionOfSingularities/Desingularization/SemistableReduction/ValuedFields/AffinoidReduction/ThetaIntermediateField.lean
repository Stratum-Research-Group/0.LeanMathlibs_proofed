import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ThetaBaseField
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

noncomputable def thetaRingHom (Z : Y.BaseHull) : L.KK →+* series (n - j) E.Q :=
  (substAlgHom (hasSubst_lift Z)).toRingHom.comp Y.expansion

theorem thetaHom_apply (Z : Y.BaseHull) (x : L.KK) : thetaRingHom Z x = theta Z x := by
  simp [thetaRingHom, theta]

theorem theta_const (Z : Y.BaseHull) (x : L.KK) : constantCoeff (theta Z x) = x := by
  unfold theta
  rw [Desingularization.SemistableReduction.RegularModels.HullDynamics.GenericTensor.constantCoeff_subst_of_zero (fun a => (Z.lift_int a).2), Y.expansion_coeff]

theorem theta_of_isRoot (Z : Y.BaseHull) (x : L.KK) (f : Polynomial E.Q) (hf : f ≠ 0)
    (hfK : ∀ i, f.coeff i ∈ L.K') (hx : f.eval (x : E.Q) = 0) : theta Z x = C (x : E.Q) := by
  have : IsAlgClosed E.Q := E.big.ac
  set T := theta Z x with hTdef
  have key : f.eval₂ C T = 0 := by
    rw [Polynomial.eval₂_eq_sum_range]
    have hs : (∑ i ∈ Finset.range (f.natDegree + 1),
        (⟨f.coeff i, L.le₂ (hfK i)⟩ : L.KK) * x ^ i) = 0 := by
      apply Subtype.ext
      rw [Subfield.coe_zero, ← hx, Polynomial.eval_eq_sum_range]
      push_cast; rfl
    have h2 := congrArg (thetaRingHom Z) hs
    rw [map_zero, map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, thetaHom_apply, thetaHom_apply, hTdef]
    congr 1
    exact (theta_mem_baseField Z ⟨f.coeff i, hfK i⟩).symm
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
    have hc := theta_const Z x
    rw [← hTdef, hTb, constantCoeff_C] at hc
    rw [hTb, hc]

theorem isAlgebraic_intermediateField (x : E.Q) (hx : x ∈ L.Kj) : ∃ f : Polynomial E.Q, f ≠ 0 ∧ (∀ i, f.coeff i ∈ L.K') ∧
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

theorem intermediateField_le_compositum : L.Kj ≤ L.KK := by
  rw [L.KK_eq]; exact L.Kj_le.trans le_sup_left

theorem theta_mem_intermediateField (Z : Y.BaseHull) (x : E.Q) (hx : x ∈ L.Kj) : theta Z ⟨x, intermediateField_le_compositum hx⟩ = C x := by
  obtain ⟨f, hf, hfK, hfx⟩ := isAlgebraic_intermediateField x hx
  exact theta_of_isRoot Z _ f hf hfK hfx
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
