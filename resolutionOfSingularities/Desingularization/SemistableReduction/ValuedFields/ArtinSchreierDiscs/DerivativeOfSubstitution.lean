import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PartialDerivativeKernel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TotalOrder
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_congr (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (hT : ∀ f, constantCoeff (T f) = f) (u w : series j P) (d : ℕ)
    (h : ∀ I : Fin j →₀ ℕ, I.degree < d → coeff I u = coeff I w) (K I : Fin j →₀ ℕ)
    (hI : I.degree + K.degree < d) : coeff I (coeff K (T u)) = coeff I (coeff K (T w)) := by
  have := order_coeff_T T hT (u - w) d (fun I hI => by rw [map_sub, h I hI, sub_self]) K I hI
  rwa [map_sub, map_sub, map_sub, sub_eq_zero] at this

lemma coeff_subst_trunc (e : Fin j → series j P) (he0 : ∀ m, constantCoeff (e m) = 0) (G : series j P)
    (d : ℕ) (I : Fin j →₀ ℕ) (hI : I.degree < d) :
    coeff I (subst e G) = coeff I (MvPolynomial.aeval e (truncTotal d G)) := by
  have h := congrArg (fun Q => MvPolynomial.coeff I Q)
    (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := d) (f := G) he0)
  simp only [coeff_truncTotal _ hI] at h
  rw [h, subst_coe]

variable (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (q : ℕ)

lemma aeval_eq_zero (e : Fin j → series j P) (he : ∀ m, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q (e m))
    (Q : MvPolynomial (Fin j) P) : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q (MvPolynomial.aeval e Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact mem_ker_algebraMap i q a
  | add f g hf hg => rw [map_add]; exact mem_ker_add i q hf hg
  | mul_X f m hf => rw [map_mul, MvPolynomial.aeval_X]; exact mem_ker_mul i q hf (he m)

lemma derivative_aeval (hT : ∀ f, constantCoeff (T f) = f) (hq : 0 < q) (e : Fin j → series j P)
    (he : ∀ m, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q (e m)) (Q : MvPolynomial (Fin j) P) :
    divisor T i q (MvPolynomial.aeval e Q) =
      ∑ m, MvPolynomial.aeval e (MvPolynomial.pderiv m Q) * divisor T i q (e m) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [partialDeriv_algebraMap, hq.ne']
  | add f g hf hg =>
    rw [map_add, partialDeriv_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X f m hf =>
    rw [map_mul, MvPolynomial.aeval_X, partialDeriv_leibniz hT i q hq (aeval_eq_zero T i q e he f) (he m), hf]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      ring
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
end

section
theorem subst_eq_zero {j : ℕ} {P : Type u} [NormedField P] (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (e : Fin j → series j P)
    (he0 : ∀ m, constantCoeff (e m) = 0) (he : ∀ m, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q (e m)) (G : series j P) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q (subst e G) := by
  intro n h0 hn
  ext I
  rw [coeff_congr T hT (subst e G) (MvPolynomial.aeval e (truncTotal (I.degree + n + 1) G))
    (I.degree + n + 1) (fun I' hI' => coeff_subst_trunc e he0 G _ I' hI') _ I
    (by rw [Finsupp.degree_single]; omega)]
  rw [aeval_eq_zero T i q e he _ n h0 hn, map_zero]

theorem derivative_subst {j : ℕ} {P : Type u} [NormedField P] (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (hq : 0 < q) (e : Fin j → series j P)
    (he0 : ∀ m, constantCoeff (e m) = 0) (he : ∀ m, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q (e m)) (G : series j P) :
    divisor T i q (subst e G) = ∑ m, subst e (MvPowerSeries.pderiv (R := P) m G) * divisor T i q (e m) := by
  ext I
  have hL : coeff I (divisor T i q (subst e G)) =
      coeff I (divisor T i q (MvPolynomial.aeval e (truncTotal (I.degree + q + 2) G))) :=
    coeff_congr T hT _ _ (I.degree + q + 2)
      (fun I' hI' => coeff_subst_trunc e he0 G _ I' hI') _ I
      (by rw [Finsupp.degree_single]; omega)
  rw [hL, derivative_aeval T i q hT hq e he]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  have hx1 : x.1.degree ≤ I.degree := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, map_add]; omega
  rw [show MvPolynomial.aeval e (MvPolynomial.pderiv m (truncTotal (I.degree + q + 2) G)) =
      subst e (MvPowerSeries.pderiv (R := P) m ((truncTotal (I.degree + q + 2) G : MvPolynomial (Fin j) P) : series j P)) by
    rw [pderiv_coe, subst_coe]]
  rw [coeff_subst_trunc e he0 _ (I.degree + 1) x.1 (by omega),
    coeff_subst_trunc e he0 _ (I.degree + 1) x.1 (by omega)]
  congr 2
  ext J
  rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
  split_ifs with hJ
  · rw [coeff_pderiv, coeff_pderiv, MvPolynomial.coeff_coe, coeff_truncTotal]
    rw [map_add, Finsupp.degree_single]; omega
  · rfl
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
