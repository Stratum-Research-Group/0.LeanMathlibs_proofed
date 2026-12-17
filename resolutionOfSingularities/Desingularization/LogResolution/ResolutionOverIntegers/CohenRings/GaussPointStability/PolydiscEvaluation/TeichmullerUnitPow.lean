import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.GaussNormBound
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def teichmullerUnitPow {n l : ℕ} (q : PolydiscPoint p O n l) (m : Fin l →₀ ℤ) : WittVector p O :=
  ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (m i) : (WittVector p O)ˣ) : WittVector p O)

theorem isUnit_teichmullerUnitPow {n l : ℕ} (q : PolydiscPoint p O n l) (m : Fin l →₀ ℤ) : IsUnit (teichmullerUnitPow q m) := Units.isUnit _

theorem evalLaurent_single_eq_mul_teichmullerUnitPow {n l : ℕ} (J : Fin l →₀ ℤ) (g : MvPowerSeries (Fin n) (WittVector p O))
    (q : PolydiscPoint p O n l) : evalLaurent (Finsupp.single J g) q = q.2.1 g * teichmullerUnitPow q J := evalLaurent_single J g q

theorem teichmullerUnitPow_sub_mul {n l : ℕ} (q : PolydiscPoint p O n l) (m D : Fin l →₀ ℤ) : teichmullerUnitPow q (m - D) * teichmullerUnitPow q D = teichmullerUnitPow q m := by
  unfold teichmullerUnitPow
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_add, Finsupp.sub_apply, sub_add_cancel]

theorem teichmullerUnitPow_const {n l : ℕ} (q : PolydiscPoint p O n l) (D : ℕ) :
    teichmullerUnitPow q (Finsupp.equivFunOnFinite.symm (fun _ => (D : ℤ))) =
      (∏ i, WittVector.teichmuller p (q.2.2 i : O)) ^ D := by
  unfold teichmullerUnitPow
  rw [Units.coe_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Units.val_pow_eq_pow_val]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem exists_laurentPowerSeries_eval_eq (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P) (hP : P ∈ untiltTube X'.F X'.F.X)
    (hR : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
    (hEv : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, IsDistinguished V ξ →
      q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
        ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e)
    (a : K') (ha : a ∈ S.chartRing) :
    ∃ G : LaurentPowerSeries p O S.c.n l, ∀ (hL : a ∈ laurentSubalgebra (k := k) S.c X'.v) (q : PolydiscPoint p O S.c.n l), IsOpenUnitBallPoint V q.1 q.2.1 →
      ∀ ξ : WittVector p O, IsDistinguished V ξ → q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
      ∀ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e →
        e ⟨a, hL⟩ = algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (evalLaurent G q)) := by
  classical
  obtain ⟨B, M, D, hB⟩ := exists_mul_eq_evalPolynomial_of_mem_laurentSubalgebra (k := k) S.c X'.v a (hR ha)
  have ha₀ : uniformizerPowMulVarProdPow S M D ≠ 0 := fun h0 => v_uniformizerPowMulVarProdPow_ne_zero hC hN S M D (by rw [h0, map_zero])
  have hbd := untiltNorm_evalLaurent_le hC hN S hP hR hEv a ha B M D hB
  have hcoef : ∀ m ∈ (laurentOfPolynomial S.c S.J S.vb B).support, ∃ g k : MvPowerSeries (Fin S.c.n) (WittVector p O),
      laurentOfPolynomial S.c S.J S.vb B m =
        algebraMap (WittVector p O) _ (WittVector.teichmuller p (uniformizerPowMulVarProdPow S M D)) * g + distinguishedPowerSeries S.tiltUniformizer S.h * k :=
    fun m hm => exists_eq_teichmuller_mul_add_distinguished_mul S.tiltUniformizer (v_tiltUniformizer_lt_one S) S.h _ ha₀ _
      (fun ε ψ hq => untiltNorm_coeff_le_of_evalLaurent_le S.tiltUniformizer (v_tiltUniformizer_lt_one S) S.h _ _ hbd m hm ε ψ hq)
  choose! gg kk hgk using hcoef
  refine ⟨∑ m ∈ (laurentOfPolynomial S.c S.J S.vb B).support,
    Finsupp.single (m - Finsupp.equivFunOnFinite.symm (fun _ => (D : ℤ)))
      ((((isUnit_monomialUnitFactor S).unit⁻¹ : (MvPowerSeries (Fin S.c.n) (WittVector p O))ˣ) : MvPowerSeries _ _) ^ M * gg m), ?_⟩
  intro hL q hq ξ hξ hΦ e he
  have hΘx : ∀ x, algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ x) =
      ((algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp (Ideal.Quotient.mk (Ideal.span {ξ}))) x := fun x => rfl
  set Θ := (algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp (Ideal.Quotient.mk (Ideal.span {ξ})) with hΘ
  set Dv : Fin l →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun _ => (D : ℤ)) with hDv
  have hψU : q.2.1 (((isUnit_monomialUnitFactor S).unit⁻¹ : (MvPowerSeries (Fin S.c.n) (WittVector p O))ˣ) :
      MvPowerSeries _ _) * q.2.1 (monomialUnitFactor S) = 1 := by
    rw [← map_mul, IsUnit.val_inv_mul, map_one]
  set z : WittVector p O := WittVector.teichmuller p (uniformizerPowMulVarProdPow S M D) * (q.2.1 (monomialUnitFactor S) ^ M * teichmullerUnitPow q Dv) with hz
  have hzu : IsUnit (q.2.1 (monomialUnitFactor S) ^ M * teichmullerUnitPow q Dv) := (((isUnit_monomialUnitFactor S).map q.2.1).pow M).mul (isUnit_teichmullerUnitPow q Dv)
  have hnz : untiltFieldNorm V ξ (Θ z) ≠ 0 := by
    rw [← hΘx, untiltFieldNorm_algebraMap_mk hC hξ, hz, untiltNorm_teichmuller_mul_unit hN hξ _ _ hzu]; exact v_uniformizerPowMulVarProdPow_ne_zero hC hN S M D
  have hi : e ⟨a, hL⟩ * Θ z = Θ (evalLaurent (laurentOfPolynomial S.c S.J S.vb B) q) := by
    have h1 := eval_evalPolynomial_eq_evalLaurent S.c S.J S.vb X'.v q ξ e he B
    rw [eval_evalPolynomial_eq S e a hL B M D hB, he.1 _ S.c.C.monomial (toQuotient_boundaryMonomial S.c).symm (toExtensionField_mem_laurentSubalgebra S.c X'.v _), map_formalExpansion_monomial] at h1
    simp only [he.2 _ (var_mem_laurentSubalgebra S.c X'.v _), hΘx] at h1
    rw [← h1, hz, hDv, teichmullerUnitPow_const, uniformizerPowMulVarProdPow]
    simp only [map_mul, map_pow, map_prod, Finset.prod_mul_distrib, mul_pow]
    ring
  have hG : evalLaurent (laurentOfPolynomial S.c S.J S.vb B) q =
      WittVector.teichmuller p (uniformizerPowMulVarProdPow S M D) * (∑ m ∈ (laurentOfPolynomial S.c S.J S.vb B).support, q.2.1 (gg m) * teichmullerUnitPow q m) +
      q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) * (∑ m ∈ (laurentOfPolynomial S.c S.J S.vb B).support, q.2.1 (kk m) * teichmullerUnitPow q m) := by
    conv_lhs => rw [← Finsupp.sum_single (laurentOfPolynomial S.c S.J S.vb B)]
    rw [Finsupp.sum, evalLaurent_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [evalLaurent_single_eq_mul_teichmullerUnitPow, hgk m hm, map_add, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  have hE : evalLaurent ((∑ m ∈ (laurentOfPolynomial S.c S.J S.vb B).support, Finsupp.single (m - Dv)
      ((((isUnit_monomialUnitFactor S).unit⁻¹ : (MvPowerSeries (Fin S.c.n) (WittVector p O))ˣ) : MvPowerSeries _ _) ^ M * gg m) :
        LaurentPowerSeries p O S.c.n l)) q *
      (q.2.1 (monomialUnitFactor S) ^ M * teichmullerUnitPow q Dv) = ∑ m ∈ (laurentOfPolynomial S.c S.J S.vb B).support, q.2.1 (gg m) * teichmullerUnitPow q m := by
    rw [evalLaurent_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [evalLaurent_single_eq_mul_teichmullerUnitPow, map_mul, map_pow, ← teichmullerUnitPow_sub_mul q m Dv]
    have hpow := congrArg (fun x => x ^ M) hψU
    simp only [one_pow] at hpow
    linear_combination (q.2.1 (gg m) * teichmullerUnitPow q (m - Dv) * teichmullerUnitPow q Dv) * hpow
  have hΦ0 : Θ (q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)) = 0 := by
    rw [hΘ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hΦ, map_zero]
  apply mul_right_cancel_of_untiltFieldNorm_ne_zero hC hξ _ _ (Θ z) hnz
  rw [hi, hΘx, ← map_mul, hG, map_add, map_mul Θ (q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)), hΦ0, zero_mul, add_zero, hz, ← hE]
  congr 1
  ring
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
