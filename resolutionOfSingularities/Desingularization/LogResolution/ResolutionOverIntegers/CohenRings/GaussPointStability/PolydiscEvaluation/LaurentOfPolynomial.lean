import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentSubalgebra
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {π : IdealSheaf k K} {U : PointSpace k K}

noncomputable def laurentOfPolynomial (c : ZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ}
    (vb : Fin l → O) (B : MvPolynomial (Fin l) c.A) : LaurentPowerSeries p O c.n l :=
  ∑ m ∈ B.support, Finsupp.single (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.castExponents m)
    (J (liftFromChartRing c (B.coeff m)) * algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, vb i ^ m i)))

theorem laurentOfPolynomial_castExponents (c : ZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ}
    (vb : Fin l → O) (B : MvPolynomial (Fin l) c.A) (m : Fin l →₀ ℕ) :
    laurentOfPolynomial c J vb B (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.castExponents m) =
      J (liftFromChartRing c (B.coeff m)) * algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, vb i ^ m i)) := by
  classical
  unfold laurentOfPolynomial
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; rw [Finsupp.single_apply, if_neg (fun h => hb (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.castExponents_injective h))]
  · intro hm; rw [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm, liftFromChartRing_zero]

theorem evalLaurent_laurentOfPolynomial (c : ZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ}
    (vb : Fin l → O) (B : MvPolynomial (Fin l) c.A) (q : PolydiscPoint p O c.n l) :
    evalLaurent (laurentOfPolynomial c J vb B) q = ∑ m ∈ B.support, q.2.1 (J (liftFromChartRing c (B.coeff m))) *
      ∏ i, WittVector.teichmuller p (vb i * q.2.2 i) ^ m i := by
  rw [laurentOfPolynomial, evalLaurent_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [evalLaurent_single, map_mul]
  simp only [AlgHom.commutes, Units.coe_prod, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.castExponents_apply, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.coe_map, map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem eval_evalPolynomial_eq_evalLaurent {V : PerfectCompleteValuation p O} (c : ZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O))
    {l : ℕ} (vb : Fin l → O) (v : Fin l → K') (q : PolydiscPoint p O c.n l) (ξ : WittVector p O)
    (e : laurentSubalgebra (k := k) c v →+* UntiltField V ξ) (he : IsEvalAt V c J vb v q ξ e) (B : MvPolynomial (Fin l) c.A) :
    e ⟨evalPolynomial c v B, evalPolynomial_mem_laurentSubalgebra c v B⟩ =
      algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (evalLaurent (laurentOfPolynomial c J vb B) q)) := by
  rw [evalLaurent_laurentOfPolynomial]
  let evL : MvPolynomial (Fin l) c.A →+* laurentSubalgebra (k := k) c v :=
    (evalPolynomial c v).codRestrict (laurentSubalgebra (k := k) c v) (evalPolynomial_mem_laurentSubalgebra c v)
  let upL : c.A →+* laurentSubalgebra (k := k) c v := evL.comp MvPolynomial.C
  have key : e.comp evL = MvPolynomial.eval₂Hom (e.comp upL) (fun i => e ⟨v i, var_mem_laurentSubalgebra c v i⟩) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [upL]
    · intro i
      have h1 : evL (MvPolynomial.X i) = ⟨v i, var_mem_laurentSubalgebra c v i⟩ := Subtype.ext (evalPolynomial_X c v i)
      simp [h1]
  have hB : e ⟨evalPolynomial c v B, evalPolynomial_mem_laurentSubalgebra c v B⟩ = (e.comp evL) B := rfl
  rw [hB, key, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hC : (e.comp upL) (B.coeff m) =
      algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (q.2.1 (J (liftFromChartRing c (B.coeff m))))) := by
    have h1 : upL (B.coeff m) = ⟨toExtensionField c (B.coeff m), toExtensionField_mem_laurentSubalgebra c v _⟩ := Subtype.ext (evalPolynomial_C c v _)
    rw [RingHom.comp_apply, h1]; exact he.1 _ _ (mk_liftFromChartRing c _) _
  rw [hC, map_mul, map_mul, map_prod, map_prod]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [he.2 i (var_mem_laurentSubalgebra c v i), map_pow, map_pow]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
