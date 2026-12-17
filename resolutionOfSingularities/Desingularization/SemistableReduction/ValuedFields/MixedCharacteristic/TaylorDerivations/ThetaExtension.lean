import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.KernelBoundInduction
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open MvPowerSeries

variable {k L O V : Type*} [Field k] [Field L] [Algebra k L] [CommRing O] [CommRing V]
  [Algebra O k] [Algebra V L] [Algebra O L] [IsScalarTower O k L] [Algebra O V] [IsScalarTower O V L]
  {vC : Valuation k ℝ≥0} {v : Valuation L ℝ≥0} {n : ℕ} {t : Fin n → L} {E : ℝ≥0}
  {d : Fin n → Derivation k L L} {τ : Fin n → V}

noncomputable def structureMap (t : Fin n → L) (hind : AlgebraicIndependent O τ) :
    Algebra.adjoin O (Set.range τ) →ₐ[O] MvPowerSeries (Fin n) L :=
  (MvPolynomial.aeval (fun i => C (t i) * (1 + X i)) :
    MvPolynomial (Fin n) O →ₐ[O] MvPowerSeries (Fin n) L).comp hind.aevalEquiv.symm.toAlgHom

theorem taylorAlgebra_algebraMap (t : Fin n → L) (hind : AlgebraicIndependent O τ) :
    letI := (structureMap t hind).toRingHom.toAlgebra
    TaylorAlgebra O τ t := by
  let _ := (structureMap t hind).toRingHom.toAlgebra
  refine ⟨fun r => ?_, fun i => ?_⟩
  · change structureMap t hind (algebraMap O _ r) = _
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  · change structureMap t hind _ = _
    have hX : hind.aevalEquiv.symm ⟨τ i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ =
        MvPolynomial.X i := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquiv_apply_coe, MvPolynomial.aeval_X]
    change MvPolynomial.aeval (fun i => C (t i) * (1 + X i)) (hind.aevalEquiv.symm _) = _
    rw [hX, MvPolynomial.aeval_X]

theorem AdmissibleAlgebraData.algebraicIndependent (G : AdmissibleAlgebraData v t E d) (hO : Function.Injective (algebraMap O k))
    (hτ : ∀ i, algebraMap V L (τ i) = t i) : AlgebraicIndependent O τ := by
  have h1 : AlgebraicIndependent O t := G.indep.restrictScalars hO
  refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom O V L) ?_
  convert h1 using 1
  funext i
  exact hτ i

theorem exists_uniformizer (hO : vC.Integers O) (hE : 1 ≤ E)
    (hd : ∀ a b : ℝ≥0, 0 < a → a < b → ∃ γ : k, a < vC γ ∧ vC γ < b) :
    ∃ ϖ : O, E ^ 2 * vC (algebraMap O k ϖ) ≤ 1 ∧ 1 ≤ E ^ 3 * vC (algebraMap O k ϖ) := by
  rcases hE.eq_or_lt with rfl | hE'
  · exact ⟨1, by simp, by simp⟩
  · have hE0 : 0 < E := lt_of_lt_of_le one_pos hE
    obtain ⟨γ, h1, h2⟩ := hd (E ^ 3)⁻¹ (E ^ 2)⁻¹ (inv_pos.2 (pow_pos hE0 3))
      ((inv_lt_inv₀ (pow_pos hE0 3) (pow_pos hE0 2)).2 (pow_lt_pow_right₀ hE' (by norm_num)))
    obtain ⟨ϖ, hϖ⟩ := hO.exists_of_le_one
      (h2.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hE)))
    refine ⟨ϖ, ?_, ?_⟩
    · rw [hϖ]
      calc E ^ 2 * vC γ ≤ E ^ 2 * (E ^ 2)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (pow_pos hE0 2).ne'
    · rw [hϖ]
      calc 1 = E ^ 3 * (E ^ 3)⁻¹ := (mul_inv_cancel₀ (pow_pos hE0 3).ne').symm
        _ ≤ E ^ 3 * vC γ := by gcongr

theorem weight_le {E : ℝ≥0} (hE : 1 ≤ E) (a : ℕ) : weight E a ≤ E ^ (4 * a) := by
  unfold weight
  split_ifs with h
  · exact one_le_pow₀ hE
  · exact pow_le_pow_right₀ hE (by omega)

theorem weight_pos {E : ℝ≥0} (hE : 1 ≤ E) (a : ℕ) : 0 < weight E a := by
  unfold weight
  split_ifs with h
  · exact one_pos
  · exact pow_pos (lt_of_lt_of_le one_pos hE) _

theorem theta_extends [Algebra (Algebra.adjoin O (Set.range τ)) (MvPowerSeries (Fin n) L)]
    (T : TaylorAlgebra O τ t) (hE : 1 ≤ E) (hO : vC.Integers O) (hV : v.Integers V)
    (hext : ∀ a : k, v (algebraMap k L a) = vC a)
    (hd : ∀ a b : ℝ≥0, 0 < a → a < b → ∃ γ : k, a < vC γ ∧ vC γ < b)
    (hτ : ∀ i, algebraMap V L (τ i) = t i)
    (θV : V →ₐ[Algebra.adjoin O (Set.range τ)] MvPowerSeries (Fin n) L)
    (h0 : ∀ x, coeff 0 (θV x) = algebraMap V L x)
    (hb : ∀ x (J : Fin n →₀ ℕ), v (coeff J (θV x)) ≤ weight E J.degree) :
    ∃ θ : L →ₐ[k] MvPowerSeries (Fin n) L, (∀ h, constantCoeff (θ h) = h) ∧
      (∀ i, θ (t i) = C (t i) * (1 + X i)) ∧
      ∀ (J : Fin n →₀ ℕ) (h : L), v (coeff J (θ h)) ≤ E ^ (4 * J.degree) * v h := by
  have hfr : IsFractionRing V L := isFractionRing_of_integers hV
  have hunit : ∀ y : nonZeroDivisors V, IsUnit (θV.toRingHom y) := fun y => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
    change IsUnit (coeff 0 (θV y))
    rw [h0]
    exact IsLocalization.map_units L y
  let θ₀ : L →+* MvPowerSeries (Fin n) L := IsLocalization.lift hunit
  have hθV : ∀ x : V, θ₀ (algebraMap V L x) = θV x := fun x => IsLocalization.lift_eq hunit x
  have hθO : ∀ a : O, θ₀ (algebraMap O L a) = C (algebraMap O L a) := fun a => by
    have e : algebraMap O L a = algebraMap V L (algebraMap (Algebra.adjoin O (Set.range τ)) V
        (algebraMap O (Algebra.adjoin O (Set.range τ)) a)) := by
      rw [← IsScalarTower.algebraMap_apply O _ V, ← IsScalarTower.algebraMap_apply O V L]
    conv_lhs => rw [e]
    rw [hθV, θV.commutes, T.const]
  have hθk : ∀ c : k, θ₀ (algebraMap k L c) = C (algebraMap k L c) := fun c => by
    obtain ⟨a, b, hb0, hab⟩ := exists_eq_div_of_integers hO c
    have hb1 : algebraMap O L b ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply O k L]
      exact fun h => hb0 ((algebraMap k L).injective (h.trans (map_zero _).symm))
    have h1 : algebraMap O L b * algebraMap k L c = algebraMap O L a := by
      rw [IsScalarTower.algebraMap_apply O k L, IsScalarTower.algebraMap_apply O k L, ← map_mul, hab]
    have h2 := congrArg θ₀ h1
    rw [map_mul, hθO, hθO, ← h1, map_mul] at h2
    have h3 := congrArg (fun z => C (algebraMap O L b)⁻¹ * z) h2
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb1, map_one, one_mul] at h3
    exact h3
  have hcc : ∀ h, constantCoeff (θ₀ h) = h := fun h => by
    have hc : (constantCoeff (σ := Fin n) (R := L)).comp θ₀ = RingHom.id L :=
      IsLocalization.ringHom_ext (nonZeroDivisors V) (by
        ext x
        simp only [RingHom.comp_apply, RingHom.id_apply, hθV]
        rw [← coeff_zero_eq_constantCoeff_apply, h0])
    exact congrArg (fun f => f h) hc
  have hcomm : ∀ c : k, θ₀ (algebraMap k L c) = algebraMap k (MvPowerSeries (Fin n) L) c :=
    fun c => by rw [MvPowerSeries.algebraMap_apply]; exact hθk c
  refine ⟨{ θ₀ with commutes' := hcomm }, hcc, fun i => ?_, fun J h => ?_⟩
  · change θ₀ (t i) = _
    rw [← T.gen i, ← hτ, hθV]
    exact θV.commutes ⟨τ i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  · change v (coeff J (θ₀ h)) ≤ _
    by_cases hh : h = 0
    · simp [hh]
    have hvh : 0 < v h := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hh)
    have key : ∀ γ : k, v h < vC γ → v (coeff J (θ₀ h)) ≤ vC γ * weight E J.degree := fun γ hγ => by
      have hγ0 : algebraMap k L γ ≠ 0 := fun h' => by
        rw [← hext, h', map_zero] at hγ; exact not_lt_zero hγ
      obtain ⟨y, hy⟩ := hV.exists_of_le_one (r := (algebraMap k L γ)⁻¹ * h) (by
        rw [map_mul, map_inv₀, hext, inv_mul_eq_div]
        exact (div_le_one (lt_of_le_of_lt zero_le hγ)).2 hγ.le)
      have hsplit : h = algebraMap k L γ * algebraMap V L y := by
        rw [hy, mul_inv_cancel_left₀ hγ0]
      rw [hsplit, map_mul, hθk, hθV, coeff_C_mul, map_mul, hext]
      gcongr
      exact hb y J
    refine le_trans ?_ (mul_le_mul_left (weight_le hE J.degree) (v h))
    by_contra hlt
    rw [not_le] at hlt
    have hW := weight_pos hE J.degree
    obtain ⟨γ, h1, h2⟩ := hd (v h) (v (coeff J (θ₀ h)) / weight E J.degree) hvh
      ((lt_div_iff₀ hW).2 (by rwa [mul_comm] at hlt))
    exact absurd (key γ h1) (not_le.2 ((lt_div_iff₀ hW).1 h2))

theorem AdmissibleAlgebraData.derivations_vanish_all [CharZero L] (G : AdmissibleAlgebraData v t E d) (hO : vC.Integers O) (hV : v.Integers V)
    (hext : ∀ a : k, v (algebraMap k L a) = vC a)
    (hd : ∀ a b : ℝ≥0, 0 < a → a < b → ∃ γ : k, a < vC γ ∧ vC γ < b)
    (hτ : ∀ i, algebraMap V L (τ i) = t i) (hTf : Submodule.torsion V Ω[V⁄O] = ⊥)
    (hH : Subsingleton (Algebra.H1Cotangent (Algebra.adjoin O (Set.range τ)) V)) :
    ∃ θ : L →ₐ[k] MvPowerSeries (Fin n) L, (∀ h, constantCoeff (θ h) = h) ∧
      (∀ i, θ (t i) = C (t i) * (1 + X i)) ∧
      ∀ (J : Fin n →₀ ℕ) (h : L), v (coeff J (θ h)) ≤ E ^ (4 * J.degree) * v h := by
  obtain ⟨ϖ, h2, h3⟩ := exists_uniformizer hO G.one_le hd
  have hvO : ∀ r : O, v (algebraMap O L r) = vC (algebraMap O k r) := fun r => by
    rw [IsScalarTower.algebraMap_apply O k L, hext]
  let _ := (structureMap t (G.algebraicIndependent hO.hom_inj hτ)).toRingHom.toAlgebra
  have T : TaylorAlgebra O τ t := taylorAlgebra_algebraMap t (G.algebraicIndependent hO.hom_inj hτ)
  obtain ⟨θV, h0, hb⟩ := exists_theta T G hτ hV.map_le_one
    (fun r => by rw [hvO]; exact hO.map_le_one r) (ϖ := ϖ) (by rw [hvO]; exact h3) hH (fun x => by
      rw [← algebraMap_smul V, ← IsScalarTower.algebraMap_apply]
      exact G.derivation_apply_eq_zero hO hV hext τ hτ hTf ϖ h2 x)
  exact theta_extends T G.one_le hO hV hext hd hτ θV h0 hb

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
