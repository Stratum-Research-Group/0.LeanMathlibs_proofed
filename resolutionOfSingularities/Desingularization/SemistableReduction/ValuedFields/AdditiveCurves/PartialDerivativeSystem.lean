import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MonomialDerivative
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
variable {P : Type u} [Field P] {j p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]

noncomputable def toField (K : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (K m : ℕ)

noncomputable def fieldGenerator (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) : MvPowerSeries (Fin j) P :=
  fun J => (frobeniusEquiv P p).symm (coeff (toField K + p • J) f)

lemma coeff_reduction (f : MvPowerSeries (Fin j) P) (K : Fin j → Fin p) (J : Fin j →₀ ℕ) :
    coeff J (fieldGenerator f K) = (frobeniusEquiv P p).symm (coeff (toField K + p • J) f) := rfl

lemma coeff_pow_char (g : MvPowerSeries (Fin j) P) (L : Fin j →₀ ℕ) :
    coeff L (g ^ p) = frobenius P p (coeff L (expand p (Fact.out : p.Prime).ne_zero g)) := by
  rw [← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map]

lemma exists_decomposition (f : MvPowerSeries (Fin j) P) :
    f = ∑ K : Fin j → Fin p, MvPowerSeries.monomial (toField K) (1 : P) * fieldGenerator f K ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  ext I
  rw [map_sum]
  let K0 : Fin j → Fin p := fun m => ⟨I m % p, Nat.mod_lt _ hp.pos⟩
  let Jq : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => I m / p
  have hK0 : toField K0 ≤ I := fun m => by simp [toField, K0, Nat.mod_le]
  have hIq : I - toField K0 = p • Jq := by
    ext m
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, toField, K0, Jq,
      Finsupp.coe_equivFunOnFinite_symm]
    have := Nat.div_add_mod (I m) p
    omega
  have hI : toField K0 + p • Jq = I := by rw [← hIq]; exact add_tsub_cancel_of_le hK0
  rw [Finset.sum_eq_single K0]
  · rw [coeff_monomial_mul, if_pos hK0, one_mul, coeff_pow_char, hIq, coeff_expand_smul, coeff_reduction, hI]
    simp
  · intro K _ hK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul, coeff_pow_char]
      obtain ⟨m, hm⟩ : ∃ m, K m ≠ K0 m := by
        by_contra h; push Not at h; exact hK (funext h)
      have hnd : ¬ p ∣ (I - toField K) m := by
        intro hd
        apply hm; ext
        have hle' := hle m
        simp only [toField, Finsupp.coe_equivFunOnFinite_symm] at hle'
        simp only [Finsupp.coe_tsub, Pi.sub_apply, toField, Finsupp.coe_equivFunOnFinite_symm] at hd
        simp only [K0]
        have h1 := (K m).2
        obtain ⟨c, hc⟩ := hd
        have : I m = K m + p * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      rw [coeff_expand_of_not_dvd p hp.ne_zero _ hnd, map_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ K0) h

lemma prod_X_pow (e : Fin j → ℕ) :
    ∏ m, (X m : MvPowerSeries (Fin j) P) ^ e m = MvPowerSeries.monomial (∑ m, Finsupp.single m (e m)) 1 := by
  classical
  induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
  | empty => simp [monomial_zero_eq_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

lemma toField_eq (K : Fin j → Fin p) : toField K = ∑ m, Finsupp.single m (K m : ℕ) := by
  classical
  ext m'; simp [toField, Finsupp.finsetSum_apply, Finsupp.single_apply]

end

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable {k : Type u} [Field k] {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [CharP P p] [PerfectRing P p] (G : GlobalFrame p j P)

lemma bddAbove_pderiv {f : MvPowerSeries (Fin j) P} (hf : IsBounded f) (m : Fin j) :
    IsBounded (MvPowerSeries.pderiv (R := P) m f) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨C0, fun n => ?_⟩
  rw [coeff_pderiv, norm_mul]
  have h1 : ‖((n m : P) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one P (n m + 1); push_cast at this; exact this
  calc _ ≤ C0 * 1 := mul_le_mul (hC _) h1 (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    _ = C0 := mul_one _

noncomputable def partialDerivative (m : Fin j) (f : G.O) : G.O :=
  ⟨MvPowerSeries.pderiv (R := P) m (f : MvPowerSeries (Fin j) P), (G.O_eq _).mpr (bddAbove_pderiv ((G.O_eq _).mp f.2) m)⟩

lemma valuation_coeff_bounded {f : MvPowerSeries (Fin j) P} (hf : IsBounded f) (K : Fin j → Fin p) : IsBounded (fieldGenerator f K) := by
  obtain ⟨C0, hC⟩ := hf
  refine ⟨max 1 C0, fun J => ?_⟩
  rw [coeff_reduction]
  set t := ‖(frobeniusEquiv P p).symm (coeff (toField K + p • J) f)‖
  have ht : t ^ p ≤ C0 := by
    rw [← norm_pow]
    have : ((frobeniusEquiv P p).symm (coeff (toField K + p • J) f)) ^ p = coeff (toField K + p • J) f := by
      have := (frobeniusEquiv P p).apply_symm_apply (coeff (toField K + p • J) f)
      rwa [frobeniusEquiv_apply, frobenius_def] at this
    rw [this]; exact hC _
  by_cases h1 : t ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    exact ((le_self_pow₀ h1.le (Fact.out : p.Prime).ne_zero).trans ht).trans (le_max_right _ _)

lemma charP_residueField : CharP G.E p :=
  charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p

lemma pderiv_integral_unit (m m' : Fin j) : partialDerivative G m (G.u m') = if m' = m then 1 else 0 := by
  apply Subtype.ext
  simp only [partialDerivative, G.u_eq]
  by_cases h : m' = m
  · subst h; simp
  · simp [pderiv_X_of_ne h, h]

lemma exists_decomposition_integral (f : G.O) : f = ∑ K : Fin j → Fin p, (∏ m, G.u m ^ (K m : ℕ)) *
    (⟨fieldGenerator (f : MvPowerSeries (Fin j) P) K,
      (G.O_eq _).mpr (valuation_coeff_bounded ((G.O_eq _).mp f.2) K)⟩ : G.O) ^ p := by
  apply Subtype.ext
  conv_lhs => rw [exists_decomposition (f : MvPowerSeries (Fin j) P)]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    SubmonoidClass.coe_finsetProd, G.u_eq]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [prod_X_pow, toField_eq]

lemma iteratedDerivative_eval (m : Fin j) (f : G.O) : monomialDerivative G.taylor m (G.ψ f) = G.ψ (partialDerivative G m f) := by
  have := charP_residueField G
  have htc := G.taylor_coeff
  have htu : ∀ m, G.taylor (G.ψ (G.u m)) = C (G.ψ (G.u m)) + X m := G.taylor_unit
  set δ : G.O → G.E := fun f => monomialDerivative G.taylor m (G.ψ f) - G.ψ (partialDerivative G m f)
  have hδ : IsDerivation G.ψ δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have : partialDerivative G m (x + y) = partialDerivative G m x + partialDerivative G m y := Subtype.ext (by simp [partialDerivative])
      simp only [δ, map_add, derivation_add, this]; abel
    · have : partialDerivative G m (x * y) = x * partialDerivative G m y + y * partialDerivative G m x :=
        Subtype.ext (by simp [partialDerivative, Derivation.leibniz, smul_eq_mul])
      simp only [δ, map_mul, (derivation_isDerivation htc htu m).mul, RingHom.id_apply, this, map_add]; ring
  have hu0 : ∀ m', δ (G.u m') = 0 := by
    classical
    intro m'
    simp only [δ, pderiv_integral_unit, monomialDerivative, htu, map_add, pderiv_C, zero_add]
    by_cases h : m' = m
    · subst h; simp
    · simp [pderiv_X_of_ne h, h]
  have h0 : δ f = 0 := by
    rw [exists_decomposition_integral G f, hδ.sum]
    refine Finset.sum_eq_zero fun K _ => ?_
    rw [hδ.mul, hδ.pow_char p, hδ.prod_zero _ _ fun m' _ => by rw [hδ.pow, hu0]; simp]
    simp
  exact sub_eq_zero.mp h0

lemma pderiv_eq {R : Type u} [CommRing R] (m : Fin j) (f : MvPowerSeries (Fin j) R) :
    pairing m f = MvPowerSeries.pderiv (R := R) m f := by
  ext n
  rw [coeff_pderiv, show coeff n (pairing m f) = ((n m + 1 : ℕ) : R) * coeff (n + Finsupp.single m 1) f
    from rfl]
  push_cast; ring

lemma det_derivativeMatrix_ne_zero (β : Fin j → G.O) (hj : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian fun m => (β m : MvPowerSeries (Fin j) P))) :
    Matrix.det (Matrix.of fun i m => monomialDerivative G.taylor m (G.ψ (β i))) ≠ 0 := by
  have e1 : Matrix.of (fun i m => monomialDerivative G.taylor m (G.ψ (β i))) =
      G.ψ.mapMatrix (Matrix.of fun i m => partialDerivative G m (β i)) := by
    ext i m; simp [iteratedDerivative_eval]
  rw [e1, ← RingHom.map_det]
  set JO := Matrix.det (Matrix.of fun i m => partialDerivative G m (β i))
  have e2 : (JO : MvPowerSeries (Fin j) P) = jacobian fun m => (β m : MvPowerSeries (Fin j) P) := by
    simp only [JO, jacobian]
    rw [show ((Matrix.det (Matrix.of fun i m => partialDerivative G m (β i)) : G.O) : MvPowerSeries (Fin j) P) =
      (G.O.val : G.O →+* MvPowerSeries (Fin j) P) (Matrix.det (Matrix.of fun i m => partialDerivative G m (β i)))
      from rfl, RingHom.map_det]
    congr 1; ext i m; simp [partialDerivative, pderiv_eq]
  intro h0
  have h1 := G.iso JO
  rw [h0, norm_zero, e2] at h1
  have hb : IsBounded (jacobian fun m => (β m : MvPowerSeries (Fin j) P)) := by
    rw [← e2]; exact (G.O_eq _).mp JO.2
  have h2 := SeriesComposition.norm_coeff_le_supNorm hb 0
  rw [← h1, coeff_zero_eq_constantCoeff_apply] at h2
  exact hj.1 (norm_le_zero_iff.mp h2)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
