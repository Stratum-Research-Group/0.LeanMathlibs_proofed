import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PthRootSeries.KilledByHasseDerivs
import Desingularization.SemistableReduction.PthRootSeries.LeadingVarQuotient
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_coeff_map_congr_of_degree_lt (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : ∀ f, constantCoeff (T f) = f) (u w : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : ℕ)
    (h : ∀ I : Fin j →₀ ℕ, I.degree < d → coeff I u = coeff I w) (K I : Fin j →₀ ℕ)
    (hI : I.degree + K.degree < d) : coeff I (coeff K (T u)) = coeff I (coeff K (T w)) := by
  have := coeff_coeff_taylor_eq_zero_of_degree_lt T hT (u - w) d (fun I hI => by rw [map_sub, h I hI, sub_self]) K I hI
  rwa [map_sub, map_sub, map_sub, sub_eq_zero] at this

lemma coeff_subst_eq_coeff_aeval_truncTotal (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (he0 : ∀ m, constantCoeff (e m) = 0) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (d : ℕ) (I : Fin j →₀ ℕ) (hI : I.degree < d) :
    coeff I (subst e G) = coeff I (MvPolynomial.aeval e (truncTotal d G)) := by
  have h := congrArg (fun Q => MvPolynomial.coeff I Q)
    (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := d) (f := G) he0)
  simp only [coeff_truncTotal _ hI] at h
  rw [h, subst_coe]

variable (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (q : ℕ)

lemma isKilledByHasseDerivs_aeval (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (he : ∀ m, Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q (e m))
    (Q : MvPolynomial (Fin j) P) : Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q (MvPolynomial.aeval e Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact isKilledByHasseDerivs_algebraMap i q a
  | add f g hf hg => rw [map_add]; exact isKilledByHasseDerivs_add i q hf hg
  | mul_X f m hf => rw [map_mul, MvPolynomial.aeval_X]; exact isKilledByHasseDerivs_mul i q hf (he m)

lemma hasseDerivAlong_aeval (hT : ∀ f, constantCoeff (T f) = f) (hq : 0 < q) (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (he : ∀ m, Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q (e m)) (Q : MvPolynomial (Fin j) P) :
    hasseDerivAlong T i q (MvPolynomial.aeval e Q) =
      ∑ m, MvPolynomial.aeval e (MvPolynomial.pderiv m Q) * hasseDerivAlong T i q (e m) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hasseDerivAlong_algebraMap, hq.ne']
  | add f g hf hg =>
    rw [map_add, hasseDerivAlong_add, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X f m hf =>
    rw [map_mul, MvPolynomial.aeval_X, hasseDerivAlong_mul_of_isKilledByHasseDerivs hT i q hq (isKilledByHasseDerivs_aeval T i q e he f) (he m), hf]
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
theorem isKilledByHasseDerivs_subst {j : ℕ} {P : Type u} [NormedField P] (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (he0 : ∀ m, constantCoeff (e m) = 0) (he : ∀ m, Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q (e m)) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q (subst e G) := by
  intro n h0 hn
  ext I
  rw [coeff_coeff_map_congr_of_degree_lt T hT (subst e G) (MvPolynomial.aeval e (truncTotal (I.degree + n + 1) G))
    (I.degree + n + 1) (fun I' hI' => coeff_subst_eq_coeff_aeval_truncTotal e he0 G _ I' hI') _ I
    (by rw [Finsupp.degree_single]; omega)]
  rw [isKilledByHasseDerivs_aeval T i q e he _ n h0 hn, map_zero]

theorem hasseDerivAlong_subst {j : ℕ} {P : Type u} [NormedField P] (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (hq : 0 < q) (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (he0 : ∀ m, constantCoeff (e m) = 0) (he : ∀ m, Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q (e m)) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i q (subst e G) = ∑ m, subst e (MvPowerSeries.pderiv (R := P) m G) * hasseDerivAlong T i q (e m) := by
  ext I
  have hL : coeff I (hasseDerivAlong T i q (subst e G)) =
      coeff I (hasseDerivAlong T i q (MvPolynomial.aeval e (truncTotal (I.degree + q + 2) G))) :=
    coeff_coeff_map_congr_of_degree_lt T hT _ _ (I.degree + q + 2)
      (fun I' hI' => coeff_subst_eq_coeff_aeval_truncTotal e he0 G _ I' hI') _ I
      (by rw [Finsupp.degree_single]; omega)
  rw [hL, hasseDerivAlong_aeval T i q hT hq e he]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  have hx1 : x.1.degree ≤ I.degree := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, map_add]; omega
  rw [show MvPolynomial.aeval e (MvPolynomial.pderiv m (truncTotal (I.degree + q + 2) G)) =
      subst e (MvPowerSeries.pderiv (R := P) m ((truncTotal (I.degree + q + 2) G : MvPolynomial (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) by
    rw [pderiv_coe, subst_coe]]
  rw [coeff_subst_eq_coeff_aeval_truncTotal e he0 _ (I.degree + 1) x.1 (by omega),
    coeff_subst_eq_coeff_aeval_truncTotal e he0 _ (I.degree + 1) x.1 (by omega)]
  congr 2
  ext J
  rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
  split_ifs with hJ
  · rw [coeff_pderiv, coeff_pderiv, MvPolynomial.coeff_coe, coeff_truncTotal]
    rw [map_add, Finsupp.degree_single]; omega
  · rfl
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
