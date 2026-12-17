import Desingularization.CompleteValuedFields.DerivationOver
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {E : Type u} [NormedField E] {j p : ℕ} [Fact p.Prime] [CharP E p]
  (tay : E →+* MvPowerSeries (Fin j) E)

noncomputable def firstHasseDeriv (m : Fin j) (x : E) : E := constantCoeff (MvPowerSeries.pderiv (R := E) m (tay x))

lemma firstHasseDeriv_eq_coeff (m : Fin j) (x : E) : firstHasseDeriv tay m x = coeff (Finsupp.single m 1) (tay x) := by
  simp [firstHasseDeriv, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]

lemma firstHasseDeriv_add (m : Fin j) (x y : E) : firstHasseDeriv tay m (x + y) = firstHasseDeriv tay m x + firstHasseDeriv tay m y := by simp [firstHasseDeriv]

variable {tay} (htc : ∀ x, constantCoeff (tay x) = x) {u : Fin j → E}
  (htu : ∀ m, tay (u m) = C (u m) + X m)
include htc htu

lemma isDerivationOver_firstHasseDeriv (m : Fin j) : IsDerivationOver (RingHom.id E) (firstHasseDeriv tay m) where
  add x y := by simp [firstHasseDeriv]
  mul x y := by simp [firstHasseDeriv, Derivation.leibniz, htc]

lemma pderiv_taylor_eq_taylor_firstHasseDeriv (hu : IsOrthonormalPBasis p u) (m : Fin j) (x : E) :
    MvPowerSeries.pderiv (R := E) m (tay x) = tay (firstHasseDeriv tay m x) := by
  have : CharP (MvPowerSeries (Fin j) E) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin j) (R := E)) p
  set δ : E → MvPowerSeries (Fin j) E := fun x => MvPowerSeries.pderiv (R := E) m (tay x) - tay (firstHasseDeriv tay m x)
  have hδ : IsDerivationOver tay δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [δ, map_add, firstHasseDeriv_add]; abel
    · simp only [δ, map_mul, Derivation.leibniz, smul_eq_mul, (isDerivationOver_firstHasseDeriv htc htu m).mul,
        RingHom.id_apply, map_add]; ring
  have h0 : ∀ m', δ (u m') = 0 := by
    classical
    intro m'
    simp only [δ, firstHasseDeriv, htu, map_add, pderiv_C, zero_add]
    by_cases h : m' = m
    · subst h; simp
    · simp [pderiv_X_of_ne h]
  have := hδ.eq_zero_of_isOrthonormalPBasis hu h0 x
  exact sub_eq_zero.mp this

end

lemma norm_sub_le_max {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {j : ℕ}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {tay : E →+* MvPowerSeries (Fin j) E} (htle : ∀ x I, ‖coeff I (tay x)‖ ≤ ‖x‖)
  {S : E →+* H} (hS : ∀ x, ‖S x‖ = ‖x‖)
include htle hS

lemma hasBoundedCoeffs_map (x : E) : HasBoundedCoeffs (map S (tay x)) :=
  ⟨‖x‖, fun I => by rw [coeff_map, hS]; exact htle x I⟩

noncomputable def taylorPointHom {a : Fin j → H} (ha : ∀ m, ‖a m‖ < 1) : E →+* H where
  toFun x := evalTsum a (map S (tay x))
  map_one' := by simp [PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by
    simp only [map_mul]; exact PolydiscSeriesComposition.evalTsum_mul ha (hasBoundedCoeffs_map htle hS x) (hasBoundedCoeffs_map htle hS y)
  map_zero' := by simp [PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by
    simp only [map_add]; exact PolydiscSeriesComposition.evalTsum_add ha (hasBoundedCoeffs_map htle hS x) (hasBoundedCoeffs_map htle hS y)

variable {a : Fin j → H} (ha : ∀ m, ‖a m‖ < 1)

lemma taylorPointHom_apply (x : E) : taylorPointHom htle hS ha x = evalTsum a (map S (tay x)) := rfl

lemma taylorPointHom_apply_of_taylor_eq {u : Fin j → E} (htu : ∀ m, tay (u m) = C (u m) + X m) (m : Fin j) :
    taylorPointHom htle hS ha (u m) = S (u m) + a m := by
  rw [taylorPointHom_apply, htu, map_add, map_C, map_X,
    PolydiscSeriesComposition.evalTsum_add ha (PolydiscSeriesComposition.hasBoundedCoeffs_C _) (PolydiscSeriesComposition.hasBoundedCoeffs_X _), PolydiscSeriesComposition.evalTsum_C, PolydiscSeriesComposition.evalTsum_X]

lemma norm_taylorPointHom_le (x : E) : ‖taylorPointHom htle hS ha x‖ ≤ ‖x‖ :=
  (PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (ha m).le) _ (hasBoundedCoeffs_map htle hS x)).trans
    (PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => by rw [coeff_map, hS]; exact htle x I)

lemma norm_taylorPointHom_sub_le (htc : ∀ x, constantCoeff (tay x) = x) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (haρ : ∀ m, ‖a m‖ ≤ ρ) (x : E) : ‖taylorPointHom htle hS ha x - S x‖ ≤ ρ * ‖x‖ := by
  classical
  rw [taylorPointHom_apply, ← PolydiscSeriesComposition.evalTsum_C a (S x),
    ← PolydiscSeriesComposition.evalTsum_sub ha (hasBoundedCoeffs_map htle hS x) (PolydiscSeriesComposition.hasBoundedCoeffs_C _), PolydiscSeriesComposition.evalTsum_eq]
  refine PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simp [coeff_zero_eq_constantCoeff_apply, htc]; positivity
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, coeff_map, norm_mul, hS]
    have hdeg : I.degree ≠ 0 := by
      intro h; exact hI ((Finsupp.degree_eq_zero_iff I).mp h)
    calc ‖coeff I (tay x)‖ * ‖PolydiscSeriesComposition.monomialEval a I‖ ≤ ‖x‖ * ρ ^ I.degree :=
          mul_le_mul (htle x I) (PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 haρ I) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖x‖ * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1 hdeg) (norm_nonneg _)
      _ = ρ * ‖x‖ := mul_comm _ _

lemma exists_eq_taylorPointHom {p : ℕ} [Fact p.Prime] [CharP E p] (htc : ∀ x, constantCoeff (tay x) = x)
    {u : Fin j → E} (hu : IsOrthonormalPBasis p u) (htu : ∀ m, tay (u m) = C (u m) + X m)
    (T : E →+* H) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) :
    ∃ ha : ∀ m, ‖T (u m) - S (u m)‖ < 1, T = taylorPointHom htle hS ha := by
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := (hu.2 (fun _ => 0) (fun _ => 0)).2
  have haρ : ∀ m, ‖T (u m) - S (u m)‖ ≤ d := fun m =>
    (hd _).trans (by simpa using mul_le_mul_of_nonneg_left (hu1 m) hd0)
  have ha : ∀ m, ‖T (u m) - S (u m)‖ < 1 := fun m => (haρ m).trans_lt hd1
  refine ⟨ha, (eq_of_norm_sub_le_of_eq_on_basis hu (taylorPointHom htle hS ha) T (norm_taylorPointHom_le htle hS ha) hd0 hd1 (fun x => ?_)
    (fun m => by rw [taylorPointHom_apply_of_taylor_eq htle hS ha htu]; ring)).symm⟩
  have e1 : taylorPointHom htle hS ha x - T x = (taylorPointHom htle hS ha x - S x) - (T x - S x) := by ring
  rw [e1]
  exact (norm_sub_le_max _ _).trans
    (max_le (norm_taylorPointHom_sub_le htle hS ha htc hd0 hd1.le haρ x) (hd x))

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents
