import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DerivationPredicate
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
variable {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP E p]
  (tay : E →+* MvPowerSeries (Fin j) E)

noncomputable def monomialDerivative (m : Fin j) (x : E) : E := constantCoeff (MvPowerSeries.pderiv (R := E) m (tay x))

lemma derivation_eq (m : Fin j) (x : E) : monomialDerivative tay m x = coeff (Finsupp.single m 1) (tay x) := by
  simp [monomialDerivative, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]

lemma derivation_add (m : Fin j) (x y : E) : monomialDerivative tay m (x + y) = monomialDerivative tay m x + monomialDerivative tay m y := by
  simp [monomialDerivative]

variable {tay} (htc : ∀ x, constantCoeff (tay x) = x) {u : Fin j → E}
  (htu : ∀ m, tay (u m) = C (u m) + X m)
include htc htu

lemma derivation_isDerivation (m : Fin j) : IsDerivation (RingHom.id E) (monomialDerivative tay m) where
  add x y := by simp [monomialDerivative]
  mul x y := by simp [monomialDerivative, Derivation.leibniz, htc]

lemma pderiv_taylor (hu : IsOrthogonalBasis p u) (m : Fin j) (x : E) :
    MvPowerSeries.pderiv (R := E) m (tay x) = tay (monomialDerivative tay m x) := by
  have : CharP (MvPowerSeries (Fin j) E) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin j) (R := E)) p
  set δ : E → MvPowerSeries (Fin j) E := fun x => MvPowerSeries.pderiv (R := E) m (tay x) - tay (monomialDerivative tay m x)
  have hδ : IsDerivation tay δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [δ, map_add, derivation_add]; abel
    · simp only [δ, map_mul, Derivation.leibniz, smul_eq_mul, (derivation_isDerivation htc htu m).mul,
        RingHom.id_apply, map_add]; ring
  have h0 : ∀ m', δ (u m') = 0 := by
    classical
    intro m'
    simp only [δ, monomialDerivative, htu, map_add, pderiv_C, zero_add]
    by_cases h : m' = m
    · subst h; simp
    · simp [pderiv_X_of_ne h]
  exact sub_eq_zero.mp (hδ.eq_zero_of_vanishing hu h0 x)

end

lemma natSub_le {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {j : ℕ}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {tay : E →+* MvPowerSeries (Fin j) E} (htle : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
  {S : E →+* H} (hS : ∀ x, ‖S x‖ = ‖x‖)
include htle hS

lemma isBounded_map (x : E) : IsBounded (map S (tay x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hS]; exact htle x I⟩

noncomputable def testPoint {a : Fin j → H} (ha : ∀ m, ‖a m‖ < 1) : E →+* H where
  toFun x := evalAt a (map S (tay x))
  map_one' := by simp [SeriesComposition.eval_one]
  map_mul' x y := by
    simp only [map_mul]; exact SeriesComposition.eval_mul ha (isBounded_map htle hS x) (isBounded_map htle hS y)
  map_zero' := by simp [SeriesComposition.eval_zero]
  map_add' x y := by
    simp only [map_add]; exact SeriesComposition.eval_add ha (isBounded_map htle hS x) (isBounded_map htle hS y)

variable {a : Fin j → H} (ha : ∀ m, ‖a m‖ < 1)

lemma expansion_apply (x : E) : testPoint htle hS ha x = evalAt a (map S (tay x)) := rfl

lemma expansion_unit {u : Fin j → E} (htu : ∀ m, tay (u m) = C (u m) + X m) (m : Fin j) :
    testPoint htle hS ha (u m) = S (u m) + a m := by
  rw [expansion_apply, htu, map_add, map_C, map_X,
    SeriesComposition.eval_add ha (SeriesComposition.hasBoundedCoeffs_C _) (SeriesComposition.hasBoundedCoeffs_X _), SeriesComposition.eval_C, SeriesComposition.eval_X]

lemma expansion_le (x : E) : ‖testPoint htle hS ha x‖ ≤ ‖x‖ :=
  (SeriesComposition.norm_eval_le (fun m => (ha m).le) _ (isBounded_map htle hS x)).trans
    (SeriesComposition.supNorm_le (norm_nonneg _) fun I => by rw [coeff_map, hS]; exact htle x I)

lemma expansion_sub (htc : ∀ x, constantCoeff (tay x) = x) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (haρ : ∀ m, ‖a m‖ ≤ ρ) (x : E) : ‖testPoint htle hS ha x - S x‖ ≤ ρ * ‖x‖ := by
  classical
  rw [expansion_apply, ← SeriesComposition.eval_C a (S x),
    ← SeriesComposition.eval_sub ha (isBounded_map htle hS x) (SeriesComposition.hasBoundedCoeffs_C _), SeriesComposition.eval_eq_tsum]
  refine SeriesComposition.norm_tsum_le_of_le (by positivity) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simp [coeff_zero_eq_constantCoeff_apply, htc]; positivity
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, coeff_map, norm_mul, hS]
    have hdeg : I.degree ≠ 0 := fun h => hI ((Finsupp.degree_eq_zero_iff I).mp h)
    calc ‖coeff I (tay x)‖ * ‖SeriesComposition.monomial a I‖ ≤ ‖x‖ * ρ ^ I.degree :=
          mul_le_mul (htle x I) (SeriesComposition.norm_monomial_le hρ0 haρ I) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖x‖ * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1 hdeg) (norm_nonneg _)
      _ = ρ * ‖x‖ := mul_comm _ _

lemma eq_expansion {p : ℕ} [Fact p.Prime] [CharP E p] (htc : ∀ x, constantCoeff (tay x) = x)
    {u : Fin j → E} (hu : IsOrthogonalBasis p u) (htu : ∀ m, tay (u m) = C (u m) + X m)
    (T : E →+* H) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) :
    ∃ ha : ∀ m, ‖T (u m) - S (u m)‖ < 1, T = testPoint htle hS ha := by
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := (hu.2 (fun _ => 0) (fun _ => 0)).2
  have haρ : ∀ m, ‖T (u m) - S (u m)‖ ≤ d := fun m =>
    (hd _).trans (by simpa using mul_le_mul_of_nonneg_left (hu1 m) hd0)
  have ha : ∀ m, ‖T (u m) - S (u m)‖ < 1 := fun m => (haρ m).trans_lt hd1
  refine ⟨ha, (unique hu (testPoint htle hS ha) T (expansion_le htle hS ha) hd0 hd1 (fun x => ?_)
    (fun m => by rw [expansion_unit htle hS ha htu]; ring)).symm⟩
  have e1 : testPoint htle hS ha x - T x = (testPoint htle hS ha x - S x) - (T x - S x) := by ring
  rw [e1]
  exact (natSub_le _ _).trans
    (max_le (expansion_sub htle hS ha htc hd0 hd1.le haρ x) (hd x))

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
