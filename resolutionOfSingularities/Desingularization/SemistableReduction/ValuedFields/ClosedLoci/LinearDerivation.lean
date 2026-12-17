import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstitutionClosure
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility

section
variable {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : GlobalFrame p j P)

lemma mem_bigO {f : series j P} (hf : IsBounded f) : f ∈ G.O := (G.O_eq f).2 hf

lemma hasBoundedCoeffs_of_isBigO (g : G.O) : IsBounded (g : series j P) := (G.O_eq _).1 g.2

lemma pderiv_X_self (b m : Fin j) : pairing b (X m : series j P) = if b = m then 1 else 0 := by
  classical
  rw [pderiv_eq, pderiv_X]; split_ifs <;> simp_all

noncomputable def linearDerivation (b : Fin j) : G.O →+ G.E where
  toFun g := coeff (Finsupp.single b 1) (G.taylor (G.ψ g)) -
    G.ψ ⟨pairing b g, mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G g) b)⟩
  map_zero' := by
    have : (⟨pairing b ((0 : G.O) : series j P), mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G 0) b)⟩ : G.O) = 0 :=
      Subtype.ext (by ext I; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv])
    rw [this]; simp
  map_add' g h := by
    have : (⟨pairing b ((g + h : G.O) : series j P), mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G (g + h)) b)⟩ : G.O) =
        ⟨pairing b g, mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G g) b)⟩ + ⟨pairing b h, mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G h) b)⟩ :=
      Subtype.ext (by simp [pderiv_add])
    simp only [this, map_add]; ring

lemma linearDerivation_apply (b : Fin j) (g : G.O) : linearDerivation G b g = coeff (Finsupp.single b 1) (G.taylor (G.ψ g)) -
    G.ψ ⟨pairing b g, mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G g) b)⟩ := rfl

lemma linearDerivation_mul (b : Fin j) (g h : G.O) : linearDerivation G b (g * h) = G.ψ g * linearDerivation G b h + G.ψ h * linearDerivation G b g := by
  classical
  rw [linearDerivation_apply, linearDerivation_apply, linearDerivation_apply, map_mul, map_mul, coeff_single_one_mul, G.taylor_coeff, G.taylor_coeff]
  have : (⟨pairing b ((g * h : G.O) : series j P), mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G (g * h)) b)⟩ : G.O) =
      g * ⟨pairing b h, mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G h) b)⟩ + h * ⟨pairing b g, mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G g) b)⟩ :=
    Subtype.ext (by simp [pderiv_eq, Derivation.leibniz, smul_eq_mul])
  rw [this, map_add, map_mul, map_mul]; ring

lemma linearDerivation_one (b : Fin j) : linearDerivation G b 1 = 0 := by
  have h := linearDerivation_mul G b 1 1
  simp only [mul_one, one_mul, map_one] at h
  linear_combination -1 * h

lemma linearDerivation_pow_succ (b : Fin j) (g : G.O) (n : ℕ) :
    linearDerivation G b (g ^ (n + 1)) = ((n : G.E) + 1) * G.ψ g ^ n * linearDerivation G b g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, linearDerivation_mul, ih, map_pow]; push_cast; ring

lemma linearDerivation_pow (b : Fin j) {g : G.O} (hg : linearDerivation G b g = 0) (n : ℕ) : linearDerivation G b (g ^ n) = 0 := by
  cases n with
  | zero => rw [pow_zero]; exact linearDerivation_one G b
  | succ n => rw [linearDerivation_pow_succ, hg, mul_zero]

lemma linearDerivation_pow_char [hp : Fact p.Prime] [CharP P p] (b : Fin j) (g : G.O) : linearDerivation G b (g ^ p) = 0 := by
  have := charP_extension G
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have e : g ^ p = g ^ (n + 1) := congrArg (fun k => g ^ k) hn
  rw [e, linearDerivation_pow_succ]
  have h0 : ((n : G.E) + 1) = 0 := by
    have h := CharP.cast_eq_zero G.E p
    have e2 : ((p : ℕ) : G.E) = ((n + 1 : ℕ) : G.E) := congrArg (fun k : ℕ => (k : G.E)) hn
    rw [e2] at h; push_cast at h; exact h
  rw [h0, zero_mul, zero_mul]

lemma linearDerivation_unit (b m : Fin j) : linearDerivation G b (G.u m) = 0 := by
  classical
  rw [linearDerivation_apply, G.taylor_unit, map_add, coeff_C, if_neg (by simp [Finsupp.single_eq_zero]), zero_add, coeff_X]
  have : (⟨pairing b ((G.u m : G.O) : series j P), mem_bigO G (isBounded_pderiv (hasBoundedCoeffs_of_isBigO G (G.u m)) b)⟩ : G.O) =
      if b = m then 1 else 0 := by
    apply Subtype.ext
    show pairing b (G.u m : series j P) = _
    rw [G.u_eq, pderiv_X_self]; split_ifs <;> simp
  rw [this]
  by_cases h : b = m
  · subst h; simp
  · rw [if_neg h, if_neg (by rw [Finsupp.single_left_inj one_ne_zero]; exact h)]; simp

theorem taylor_linear [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {f : series j P} (hf : IsBounded f)
    (b : Fin j) : coeff (Finsupp.single b 1) (G.taylor (chartMap G f hf)) = chartMap G (pairing b f) (isBounded_pderiv hf b) := by
  classical
  obtain ⟨a, ha, hdec⟩ := decompose_eq (p := p) hf
  let g : G.O := ⟨f, mem_bigO G hf⟩
  let xo : (Fin j → Fin p) → G.O := fun I => ∏ m, G.u m ^ (I m : ℕ)
  let ao : (Fin j → Fin p) → G.O := fun I => ⟨a I, mem_bigO G (ha I).1⟩
  have hg : g = ∑ I, xo I * ao I ^ p := by
    apply Subtype.ext
    simp only [g, xo, ao, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_finsetProd, G.u_eq]
    rw [hdec]; rfl
  have hxo : ∀ I, linearDerivation G b (xo I) = 0 := by
    intro I
    simp only [xo]
    induction (Finset.univ : Finset (Fin j)) using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact linearDerivation_one G b
    | insert m s hm ih =>
      rw [Finset.prod_insert hm, linearDerivation_mul, ih, linearDerivation_pow G b (linearDerivation_unit G b m)]; ring
  have hD : linearDerivation G b g = 0 := by
    rw [hg, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [linearDerivation_mul, hxo, linearDerivation_pow_char]; ring
  have := hD; rw [linearDerivation_apply] at this
  exact sub_eq_zero.1 this

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.QuotientAdmissibility
