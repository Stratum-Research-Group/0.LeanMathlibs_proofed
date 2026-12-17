import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PthRootSeries.PowEqSubstOfFiberConstant
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  [CharP P p]

lemma mvPolynomial_pow_char_eq_sum_monomial (T : MvPolynomial (Fin j) P) :
    T ^ p = ∑ I ∈ T.support, MvPolynomial.monomial (p • I) (MvPolynomial.coeff I T ^ p) := by
  conv_lhs => rw [T.as_sum]
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.monomial_pow]

lemma mvPolynomial_coeff_smul_pow_char (T : MvPolynomial (Fin j) P) (I : Fin j →₀ ℕ) :
    MvPolynomial.coeff (p • I) (T ^ p) = MvPolynomial.coeff I T ^ p := by
  classical
  rw [mvPolynomial_pow_char_eq_sum_monomial, MvPolynomial.coeff_sum]
  have hinj : Function.Injective fun J : Fin j →₀ ℕ => p • J :=
    smul_right_injective _ hp.out.ne_zero
  by_cases hI : I ∈ T.support
  · rw [Finset.sum_eq_single I]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro J _ hJ
      rw [MvPolynomial.coeff_monomial, if_neg (fun h => hJ (hinj h))]
    · intro h
      exact absurd hI h
  · rw [MvPolynomial.notMem_support_iff.1 hI, zero_pow hp.out.ne_zero]
    refine Finset.sum_eq_zero fun J hJ => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    rw [hinj h] at hJ
    exact hI hJ

lemma mvPolynomial_coeff_pow_char_eq_zero_of_ne_smul (T : MvPolynomial (Fin j) P) {K : Fin j →₀ ℕ} (hK : ¬∃ I, K = p • I) :
    MvPolynomial.coeff K (T ^ p) = 0 := by
  classical
  rw [mvPolynomial_pow_char_eq_sum_monomial, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [MvPolynomial.coeff_monomial, if_neg]
  intro h
  exact hK ⟨J, h.symm⟩

lemma coeff_pow_char_eq_coeff_trunc_pow (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (H ^ p) = MvPolynomial.coeff K (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox K.degree H ^ p) := by
  have := Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.charP_mvPowerSeries (j := j) (P := P) p
  have hsplit : H = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox K.degree H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (H - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox K.degree H) := by ring
  have hR := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox K.degree H).pow p
  conv_lhs => rw [hsplit]
  rw [add_pow_char, map_add, hR K (by
      have := hp.out.one_lt
      calc K.degree < K.degree + 1 := Nat.lt_succ_self _
        _ ≤ (K.degree + 1) * p := Nat.le_mul_of_pos_right _ (by omega)), add_zero,
    ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

lemma coeff_smul_pow_char (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff (p • I) (H ^ p) = coeff I H ^ p := by
  rw [coeff_pow_char_eq_coeff_trunc_pow, mvPolynomial_coeff_smul_pow_char, ← MvPolynomial.coeff_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_truncBox, if_pos]
  rw [Finsupp.le_def]
  intro m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boxExponent, Finsupp.equivFunOnFinite_symm_apply_apply]
  refine le_trans ?_ (Finsupp.le_degree m (p • I))
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_left _ hp.out.pos

lemma coeff_pow_char_eq_zero_of_ne_smul (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {K : Fin j →₀ ℕ} (hK : ¬∃ I, K = p • I) : coeff K (H ^ p) = 0 := by
  rw [coeff_pow_char_eq_coeff_trunc_pow, mvPolynomial_coeff_pow_char_eq_zero_of_ne_smul _ hK]

variable [IsAlgClosed P]

theorem exists_pow_char_eq_of_pd_eq_zero {G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) (hpd : ∀ m, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m G = 0) :
    ∃ G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G₁ ∧ G₁ ^ p = G := by
  classical
  let root : P → P := fun x => Classical.choose (IsAlgClosed.exists_pow_nat_eq x hp.out.pos)
  have hroot : ∀ x, root x ^ p = x := fun x =>
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x hp.out.pos)
  let G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => root (coeff (p • I) G)
  have hc : ∀ I, coeff I G₁ = root (coeff (p • I) G) := fun _ => rfl
  refine ⟨G₁, ⟨max 1 (Desingularization.NonarchimedeanAnalysis.supNorm G), fun I => ?_⟩, ?_⟩
  · rw [hc]
    by_cases h1 : ‖root (coeff (p • I) G)‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      refine le_trans ?_ (le_max_right _ _)
      calc ‖root (coeff (p • I) G)‖ ≤ ‖root (coeff (p • I) G)‖ ^ p :=
            le_self_pow₀ h1.le hp.out.ne_zero
        _ = ‖coeff (p • I) G‖ := by rw [← norm_pow, hroot]
        _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG _
  · ext K
    by_cases h : ∃ I, K = p • I
    · obtain ⟨I, rfl⟩ := h
      rw [coeff_smul_pow_char, hc, hroot]
    · rw [coeff_pow_char_eq_zero_of_ne_smul _ h]
      symm
      have hm : ∃ m, ¬ p ∣ K m := by
        by_contra hc'
        push Not at hc'
        refine h ⟨K.mapRange (· / p) (Nat.zero_div p), Finsupp.ext fun m => ?_⟩
        rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Nat.mul_div_cancel' (hc' m)]
      obtain ⟨m, hm⟩ := hm
      have hK0 : K m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
      have hle : Finsupp.single m 1 ≤ K := by
        rw [Finsupp.single_le_iff]
        omega
      have := congrArg (coeff (K - Finsupp.single m 1)) (hpd m)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_zero, tsub_add_cancel_of_le hle] at this
      have hcast : ((((K - Finsupp.single m 1 : Fin j →₀ ℕ)) m + 1 : ℕ) : P) ≠ 0 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_add_cancel (by omega)]
        rw [Ne, CharP.cast_eq_zero_iff P p]
        exact hm
      exact (mul_eq_zero.1 this).resolve_left hcast

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal
