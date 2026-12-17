import Desingularization.SemistableReduction.OrthonormalFrames.LayerFieldData
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor

section
variable {j : ℕ} {P : Type u} [NormedField P]

abbrev IteratedPowerSeries (j : ℕ) (P : Type u) [NormedField P] := MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

noncomputable def taylor (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IteratedPowerSeries j P := fun I => hasseDeriv I f

lemma coeff_taylor (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (taylor f) = hasseDeriv I f := rfl

lemma coeff_hasseDeriv (I J : Fin j →₀ ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    coeff J (hasseDeriv I f) = (∏ s, ((J s + I s).choose (I s) : P)) * coeff (J + I) f := rfl

lemma hasseDeriv_add (I : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv I (f + g) = hasseDeriv I f + hasseDeriv I g := by
  ext J; simp only [coeff_hasseDeriv, map_add, mul_add]

lemma hasseDeriv_C_mul (I : Fin j →₀ ℕ) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv I (C c * f) = C c * hasseDeriv I f := by
  ext J; simp only [coeff_hasseDeriv, coeff_C_mul]; ring

lemma hasseDeriv_zero_apply (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv 0 f = f := by
  ext J; simp [coeff_hasseDeriv]

lemma eq_zero_of_add_eq_zero_right {I J : Fin j →₀ ℕ} (h : J + I = 0) : I = 0 := by
  ext s; have := DFunLike.congr_fun h s; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega

lemma hasseDeriv_C (I : Fin j →₀ ℕ) (c : P) : hasseDeriv I (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if I = 0 then C c else 0 := by
  split_ifs with h
  · subst h; exact hasseDeriv_zero_apply _
  · ext J
    rw [coeff_hasseDeriv, coeff_C, if_neg (fun h' => h (eq_zero_of_add_eq_zero_right h')), mul_zero, map_zero]

lemma prod_eq_add_of_eq_add_at (F G H : Fin j → P) (b : Fin j) (hs : ∀ s, s ≠ b → G s = F s ∧ H s = F s)
    (hb : F b = G b + H b) : ∏ s, F s = ∏ s, G s + ∏ s, H s := by
  rw [← Finset.mul_prod_erase _ F (Finset.mem_univ b), ← Finset.mul_prod_erase _ G (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ H (Finset.mem_univ b)]
  have h1 : ∏ s ∈ Finset.univ.erase b, G s = ∏ s ∈ Finset.univ.erase b, F s :=
    Finset.prod_congr rfl fun s hs' => (hs s (Finset.ne_of_mem_erase hs')).1
  have h2 : ∏ s ∈ Finset.univ.erase b, H s = ∏ s ∈ Finset.univ.erase b, F s :=
    Finset.prod_congr rfl fun s hs' => (hs s (Finset.ne_of_mem_erase hs')).2
  rw [h1, h2, hb]; ring

lemma coeff_X_mul_eq_ite (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (X b * f) = if Finsupp.single b 1 ≤ K then coeff (K - Finsupp.single b 1) f else 0 := by
  rw [X_def, coeff_monomial_mul]; split_ifs <;> simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma choose_one_add_add_one_eq_add (a c : ℕ) :
    (1 + a + (1 + c)).choose (1 + c) = (a + (1 + c)).choose (1 + c) + (1 + a + c).choose c := by
  rw [show 1 + a + (1 + c) = (a + c + 1) + 1 by omega, show 1 + c = c + 1 by omega, Nat.choose_succ_succ,
    show a + (c + 1) = a + c + 1 by omega, show 1 + a + c = a + c + 1 by omega]; ring

lemma hasseDeriv_X_mul (K : Fin j →₀ ℕ) (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv K (X b * f) = X b * hasseDeriv K f +
      (if Finsupp.single b 1 ≤ K then hasseDeriv (K - Finsupp.single b 1) f else 0) := by
  ext J
  rw [map_add, coeff_hasseDeriv, coeff_X_mul_eq_ite]
  by_cases hK : Finsupp.single b 1 ≤ K <;> by_cases hJ : Finsupp.single b 1 ≤ J
  · obtain ⟨K', rfl⟩ := le_iff_exists_add.1 hK
    obtain ⟨J', rfl⟩ := le_iff_exists_add.1 hJ
    have h1 : Finsupp.single b 1 ≤ Finsupp.single b 1 + J' + (Finsupp.single b 1 + K') :=
      Finsupp.single_le_iff.2 (by simp; omega)
    rw [if_pos h1, if_pos hK, coeff_X_mul_eq_ite, if_pos hJ, coeff_hasseDeriv, coeff_hasseDeriv, add_tsub_cancel_left,
      add_tsub_cancel_left, show Finsupp.single b 1 + J' + (Finsupp.single b 1 + K') - Finsupp.single b 1 =
        J' + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) by rw [add_assoc, add_tsub_cancel_left],
      show Finsupp.single b 1 + J' + K' = J' + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) by abel]
    have hb : ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) b + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) b).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) b) : ℕ) : P) = (((J' b + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) b).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) b) : ℕ) : P) + ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) b + K' b).choose (K' b) : ℕ) : P) := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      rw [choose_one_add_add_one_eq_add]; push_cast; ring
    have hs : ∀ s, s ≠ b → ((((J' s + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) s).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) s) : ℕ) : P) = ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) s + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) s).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) s) : ℕ) : P) ∧ ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) s + K' s).choose (K' s) : ℕ) : P) =
        ((((Finsupp.single b 1 + J' : Fin j →₀ ℕ) s + (Finsupp.single b 1 + K' : Fin j →₀ ℕ) s).choose
        ((Finsupp.single b 1 + K' : Fin j →₀ ℕ) s) : ℕ) : P)) := fun s hs =>
      ⟨by simp [Finsupp.single_apply, Ne.symm hs], by simp [Finsupp.single_apply, Ne.symm hs]⟩
    rw [prod_eq_add_of_eq_add_at _ _ _ b hs hb]
    ring
  · obtain ⟨K', rfl⟩ := le_iff_exists_add.1 hK
    have hJb : J b = 0 := by
      by_contra h; exact hJ (Finsupp.single_le_iff.2 (by omega))
    have h1 : Finsupp.single b 1 ≤ J + (Finsupp.single b 1 + K') := Finsupp.single_le_iff.2 (by simp; omega)
    rw [if_pos h1, if_pos hK, coeff_X_mul_eq_ite, if_neg hJ, coeff_hasseDeriv, add_tsub_cancel_left,
      show J + (Finsupp.single b 1 + K') - Finsupp.single b 1 = J + K' by
        rw [add_left_comm, add_tsub_cancel_left]]
    rw [zero_add]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = b
    · subst hs; simp [hJb]
    · simp [Finsupp.single_apply, Ne.symm hs]
  · have hKb : K b = 0 := by
      by_contra h; exact hK (Finsupp.single_le_iff.2 (by omega))
    obtain ⟨J', rfl⟩ := le_iff_exists_add.1 hJ
    have h1 : Finsupp.single b 1 ≤ Finsupp.single b 1 + J' + K := Finsupp.single_le_iff.2 (by simp; omega)
    rw [if_pos h1, if_neg hK, coeff_X_mul_eq_ite, if_pos hJ, coeff_hasseDeriv, add_tsub_cancel_left, map_zero,
      add_zero, show Finsupp.single b 1 + J' + K - Finsupp.single b 1 = J' + K by
        rw [add_assoc, add_tsub_cancel_left]]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = b
    · subst hs; simp [hKb]
    · simp [Finsupp.single_apply, Ne.symm hs]
  · have hKb : K b = 0 := by
      by_contra h; exact hK (Finsupp.single_le_iff.2 (by omega))
    have hJb : J b = 0 := by
      by_contra h; exact hJ (Finsupp.single_le_iff.2 (by omega))
    have h1 : ¬ Finsupp.single b 1 ≤ J + K := fun h => by
      have := Finsupp.single_le_iff.1 h; simp [hJb, hKb] at this
    rw [if_neg h1, if_neg hK, coeff_X_mul_eq_ite, if_neg hJ]; simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeff_X_mul_eq_ite_of_commSemiring {R : Type*} [CommSemiring R] (b : Fin j) (F : MvPowerSeries (Fin j) R)
    (K : Fin j →₀ ℕ) :
    coeff K (X b * F) = if Finsupp.single b 1 ≤ K then coeff (K - Finsupp.single b 1) F else 0 := by
  rw [X_def, coeff_monomial_mul]; split_ifs <;> simp

lemma taylor_add (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (f + g) = taylor f + taylor g := by
  ext I; simp only [coeff_taylor, map_add, hasseDeriv_add]

lemma taylor_C (c : P) : taylor (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (C c) := by
  ext I; rw [coeff_taylor, hasseDeriv_C, coeff_C]

lemma taylor_zero : taylor (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by simpa using taylor_C (j := j) (0 : P)

lemma taylor_one : taylor (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1 := by simpa using taylor_C (j := j) (1 : P)

lemma taylor_C_mul (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (C c * f) = C (C c) * taylor f := by
  refine MvPowerSeries.ext fun I => ?_; rw [coeff_taylor, hasseDeriv_C_mul, coeff_C_mul, coeff_taylor]

lemma taylor_X_mul (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (X b * f) = (C (X b) + X b) * taylor f := by
  refine MvPowerSeries.ext fun K => ?_
  rw [coeff_taylor, hasseDeriv_X_mul, add_mul, map_add, coeff_C_mul, coeff_taylor, coeff_X_mul_eq_ite_of_commSemiring]
  split_ifs <;> simp [coeff_taylor]

lemma taylor_X (b : Fin j) : taylor (X b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (X b) + X b := by
  simpa [taylor_one] using taylor_X_mul (P := P) b 1

lemma taylor_coe_mul (p : MvPolynomial (Fin j) P) :
    ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, taylor ((p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * g) = taylor (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * taylor g := by
  induction p using MvPolynomial.induction_on with
  | C a => intro g; rw [MvPolynomial.coe_C, taylor_C_mul, taylor_C]
  | add p q hp hq => intro g; rw [MvPolynomial.coe_add, add_mul, taylor_add, hp, hq, taylor_add, add_mul]
  | mul_X p b hp =>
    intro g
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_assoc, hp, taylor_X_mul, hp, taylor_X]; ring

def VanishesToTotalDegree (n : ℕ) (F : IteratedPowerSeries j P) : Prop :=
  ∀ I J : Fin j →₀ ℕ, I.degree + J.degree ≤ n → coeff J (coeff I F) = 0

lemma VanishesToTotalDegree.sub {n : ℕ} {F G : IteratedPowerSeries j P} (hF : VanishesToTotalDegree n F) (hG : VanishesToTotalDegree n G) : VanishesToTotalDegree n (F - G) := fun I J h => by
  rw [map_sub, map_sub, hF I J h, hG I J h, sub_zero]

lemma VanishesToTotalDegree.mul_left {n : ℕ} {G : IteratedPowerSeries j P} (hG : VanishesToTotalDegree n G) (F : IteratedPowerSeries j P) : VanishesToTotalDegree n (F * G) := by
  intro I J hNe
  rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
  have h1 := congrArg Finsupp.degree hx'
  have h2 := congrArg Finsupp.degree hy'
  rw [map_add] at h1 h2
  rw [hG x.2 y.2 (by omega), mul_zero]

lemma VanishesToTotalDegree.mul_right {n : ℕ} {F : IteratedPowerSeries j P} (hF : VanishesToTotalDegree n F) (G : IteratedPowerSeries j P) : VanishesToTotalDegree n (F * G) := by
  rw [mul_comm]; exact hF.mul_left G

lemma vanishesToTotalDegree_taylor_of_hasOrderGe {n : ℕ} {r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hr : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (n + 1) r) : VanishesToTotalDegree n (taylor r) := by
  intro I J h
  rw [coeff_taylor, coeff_hasseDeriv, hr _ (by rw [map_add]; omega), mul_zero]

lemma eq_of_forall_vanishesToTotalDegree_sub {F G : IteratedPowerSeries j P} (h : ∀ n, VanishesToTotalDegree n (F - G)) : F = G := by
  refine MvPowerSeries.ext fun I => MvPowerSeries.ext fun J => ?_
  have := h (I.degree + J.degree) I J le_rfl
  rwa [map_sub, map_sub, sub_eq_zero] at this

lemma taylor_mul (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylor (f * g) = taylor f * taylor g := by
  refine eq_of_forall_vanishesToTotalDegree_sub fun n => ?_
  have hr := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox n f
  have key : taylor (f * g) - taylor f * taylor g =
      taylor ((f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * g) - taylor (f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * taylor g := by
    have hf : f = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (f - (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox n f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by ring
    conv_lhs => rw [hf]
    rw [add_mul, taylor_add, taylor_coe_mul, taylor_add]; ring
  rw [key]
  refine (vanishesToTotalDegree_taylor_of_hasOrderGe ?_).sub ((vanishesToTotalDegree_taylor_of_hasOrderGe hr).mul_right _)
  rw [mul_comm]; exact hr.mul_left g

noncomputable def taylorHom : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* IteratedPowerSeries j P where
  toFun := taylor
  map_one' := taylor_one
  map_mul' := taylor_mul
  map_zero' := taylor_zero
  map_add' := taylor_add

lemma taylorHom_apply (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : taylorHom f = taylor f := rfl

end

end Desingularization.SemistableReduction.AffinoidFrames.ArtinSchreierTaylor
