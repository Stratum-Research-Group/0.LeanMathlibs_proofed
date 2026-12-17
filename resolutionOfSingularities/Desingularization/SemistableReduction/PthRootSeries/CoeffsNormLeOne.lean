import Desingularization.CompleteValuedFields.VanishesBelowDegree
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def closedUnitBall (P : Type u) [NormedField P] [IsUltrametricDist P] : Subring P where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

variable {σ : Type}

noncomputable def liftToUnitBall (f : MvPowerSeries σ P) (hf : AlgClosedValuedFields.CoeffsNormLeOne f) : MvPowerSeries σ (closedUnitBall P) :=
  fun I => ⟨coeff I f, hf I⟩

lemma coeff_liftToUnitBall (f : MvPowerSeries σ P) (hf : AlgClosedValuedFields.CoeffsNormLeOne f) (I : σ →₀ ℕ) :
    ((coeff I (liftToUnitBall f hf) : closedUnitBall P) : P) = coeff I f := rfl

lemma map_subtype_liftToUnitBall (f : MvPowerSeries σ P) (hf : AlgClosedValuedFields.CoeffsNormLeOne f) :
    map (closedUnitBall P).subtype (liftToUnitBall f hf) = f := by
  ext I; rw [coeff_map]; rfl

lemma coeffsNormLeOne_map_subtype (f : MvPowerSeries σ (closedUnitBall P)) : AlgClosedValuedFields.CoeffsNormLeOne (map (closedUnitBall P).subtype f) := by
  intro I; rw [coeff_map]; exact (coeff I f).2

end

section
variable {n : ℕ}

noncomputable def linearPartMatrix {R : Type u} [CommRing R] (c : Fin n → MvPowerSeries (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun l m => coeff (Finsupp.single m 1) (c l)

lemma hasSubst_of_constantCoeff_eq_zero {R : Type u} [CommRing R] {c : Fin n → MvPowerSeries (Fin n) R}
    (h : ∀ m, constantCoeff (c m) = 0) : HasSubst c := hasSubst_of_constantCoeff_zero h

theorem exists_subst_inverse_of_mul_eq_one {R : Type u} [CommRing R] (E : Fin n → MvPowerSeries (Fin n) R) (A B : Matrix (Fin n) (Fin n) R)
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    ∃ G : Fin n → MvPowerSeries (Fin n) R, (∀ m, constantCoeff (G m) = 0) ∧
      (∀ m l, coeff (Finsupp.single l 1) (G m) = B m l) ∧ (∀ m, subst G (E m) = X m) ∧
      ∀ m, subst E (G m) = X m := by
  obtain ⟨G, hG0, hG1, hG⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one E A B hE0 hE1 hAB
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  obtain ⟨H, hH0, -, hH⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one G B A hG0 hG1 hBA
  have hEH : ∀ m, E m = H m := by
    intro m
    have key := subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hG0) (hasSubst_of_constantCoeff_eq_zero hH0) (E m)
    rw [hG m, subst_X (hasSubst_of_constantCoeff_eq_zero hH0)] at key
    rw [key]
    have : (fun s => subst H (G s)) = fun s => (X s : MvPowerSeries (Fin n) R) := funext hH
    rw [this, subst_self]; rfl
  refine ⟨G, hG0, hG1, hG, fun m => ?_⟩
  have : E = H := funext hEH
  rw [this]; exact hH m

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma constantCoeff_liftToUnitBall {σ : Type} (f : MvPowerSeries σ P) (hf : AlgClosedValuedFields.CoeffsNormLeOne f) :
    ((constantCoeff (liftToUnitBall f hf) : closedUnitBall P) : P) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]; rfl

theorem exists_subst_inverse_coeffsNormLeOne (c : Fin n → MvPowerSeries (Fin n) P)
    (hc : ∀ m, AlgClosedValuedFields.CoeffsNormLeOne (c m) ∧ constantCoeff (c m) = 0) (hdet : ‖(linearPartMatrix c).det‖ = 1) :
    ∃ d : Fin n → MvPowerSeries (Fin n) P, (∀ m, AlgClosedValuedFields.CoeffsNormLeOne (d m) ∧ constantCoeff (d m) = 0) ∧
      (∀ m, subst d (c m) = X m) ∧ (∀ m, subst c (d m) = X m) ∧ linearPartMatrix c * linearPartMatrix d = 1 := by
  set E : Fin n → MvPowerSeries (Fin n) (closedUnitBall P) := fun m => liftToUnitBall (c m) (hc m).1 with hEdef
  have hEc : ∀ m, map (closedUnitBall P).subtype (E m) = c m := fun m => map_subtype_liftToUnitBall _ _
  have hE0 : ∀ m, constantCoeff (E m) = 0 := fun m => by
    apply Subtype.ext; rw [constantCoeff_liftToUnitBall, (hc m).2]; rfl
  have hAc : (linearPartMatrix E).map (closedUnitBall P).subtype = linearPartMatrix c := by
    ext l m; simp only [Matrix.map_apply, linearPartMatrix, Matrix.of_apply]; rfl
  have hdA : ‖((linearPartMatrix E).det : P)‖ = 1 := by
    have := RingHom.map_det (closedUnitBall P).subtype (linearPartMatrix E)
    rw [show (closedUnitBall P).subtype (linearPartMatrix E).det = ((linearPartMatrix E).det : P) from rfl] at this
    rw [this, RingHom.mapMatrix_apply, hAc, hdet]
  have hU : IsUnit (linearPartMatrix E).det := by
    refine isUnit_iff_exists_inv.2 ⟨⟨((linearPartMatrix E).det : P)⁻¹, ?_⟩, ?_⟩
    · show ‖((linearPartMatrix E).det : P)⁻¹‖ ≤ 1
      rw [norm_inv, hdA, inv_one]
    · apply Subtype.ext
      show ((linearPartMatrix E).det : P) * ((linearPartMatrix E).det : P)⁻¹ = 1
      apply mul_inv_cancel₀
      intro h; rw [h, norm_zero] at hdA; exact zero_ne_one hdA
  obtain ⟨G, hG0, hG1, hGE, hEG⟩ := exists_subst_inverse_of_mul_eq_one E (linearPartMatrix E) (linearPartMatrix E)⁻¹ hE0 (fun m l => rfl)
    (Matrix.mul_nonsing_inv _ hU)
  refine ⟨fun m => map (closedUnitBall P).subtype (G m), fun m => ⟨coeffsNormLeOne_map_subtype _, ?_⟩, fun m => ?_, fun m => ?_, ?_⟩
  · rw [constantCoeff_map, hG0, map_zero]
  · rw [← hEc m, ← map_subst (hasSubst_of_constantCoeff_eq_zero hG0), hGE, map_X]
  · have : c = fun i => map (closedUnitBall P).subtype (E i) := funext fun i => (hEc i).symm
    show subst c (map (closedUnitBall P).subtype (G m)) = X m
    rw [this, ← map_subst (hasSubst_of_constantCoeff_eq_zero hE0), hEG, map_X]
  · have hd : linearPartMatrix (fun m => map (closedUnitBall P).subtype (G m)) = ((linearPartMatrix E)⁻¹).map (closedUnitBall P).subtype := by
      ext l m; simp only [Matrix.map_apply, linearPartMatrix, Matrix.of_apply, coeff_map]; rw [hG1]; rfl
    rw [hd, ← hAc, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hU, Matrix.map_one _ (map_zero _) (map_one _)]

end

section
variable {σ τ : Type} [Fintype σ] {R : Type u} [CommRing R]

lemma exists_eq_single_of_degree_eq_one (J : σ →₀ ℕ) (h : J.degree = 1) : ∃ l, J = Finsupp.single l 1 := by
  classical
  rw [Finsupp.degree_eq_sum] at h
  obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
    by_contra hc; push Not at hc; simp [hc] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hJi : J i = 1 := by omega
  have hrest : ∀ j ∈ Finset.univ.erase i, J j = 0 := Finset.sum_eq_zero_iff.1 (by omega)
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp [hJi]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
    exact hrest j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)

lemma coeff_single_one_prod_pow {a : σ → MvPowerSeries τ R} (ha : ∀ l, constantCoeff (a l) = 0)
    (d : σ →₀ ℕ) (m : τ) :
    coeff (Finsupp.single m 1) (d.prod fun s e => a s ^ e) =
      if d.degree = 1 then ∑ l, (if d = Finsupp.single l 1 then coeff (Finsupp.single m 1) (a l) else 0)
      else 0 := by
  classical
  by_cases h1 : d.degree = 1
  · rw [if_pos h1]
    obtain ⟨l, rfl⟩ := exists_eq_single_of_degree_eq_one d h1
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · simp
  · rw [if_neg h1]
    by_cases h0 : d = 0
    · subst h0; simp only [Finsupp.prod_zero_index]; rw [coeff_one, if_neg]
      intro h; have := congrArg (fun x => x m) h; simp at this
    · have hd2 : 2 ≤ d.degree := by
        have : d.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff d).1 h)
        omega
      have hord : (d.degree : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
        unfold Finsupp.prod
        refine le_trans ?_ (le_order_prod _ _)
        rw [Finsupp.degree_apply]; push_cast
        exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (ha s)
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ hord
      rw [Finsupp.degree_single]; exact_mod_cast (by omega : 1 < d.degree)

theorem coeff_single_one_subst {a : σ → MvPowerSeries τ R} (ha : ∀ l, constantCoeff (a l) = 0)
    (f : MvPowerSeries σ R) (m : τ) :
    coeff (Finsupp.single m 1) (subst a f) =
      ∑ l, coeff (Finsupp.single l 1) f * coeff (Finsupp.single m 1) (a l) := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  rw [coeff_subst hs]
  simp_rw [coeff_single_one_prod_pow ha, smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun l => Finsupp.single l 1)]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [if_pos (by simp), Finset.sum_eq_single l]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · simp
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    by_cases h1 : d.degree = 1
    · obtain ⟨l, rfl⟩ := exists_eq_single_of_degree_eq_one d h1
      simp
    · rw [if_neg h1, mul_zero] at hd; exact absurd rfl hd

end

section
variable {τ : Type} {K : Type u} [NormedField K] [IsUltrametricDist K]
open Desingularization.SemistableReduction.AlgClosedValuedFields (CoeffsNormLeOne)

lemma coeffsNormLeOne_one : CoeffsNormLeOne (1 : MvPowerSeries τ K) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma coeffsNormLeOne_X (i : τ) : CoeffsNormLeOne (X i : MvPowerSeries τ K) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma coeffsNormLeOne_C {a : K} (ha : ‖a‖ ≤ 1) : CoeffsNormLeOne (C a : MvPowerSeries τ K) := fun I => by
  classical
  rw [coeff_C]; split_ifs <;> simp [ha]

lemma coeffsNormLeOne_add {f g : MvPowerSeries τ K} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffsNormLeOne_neg {f : MvPowerSeries τ K} (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma coeffsNormLeOne_sub {f g : MvPowerSeries τ K} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f - g) := by
  rw [sub_eq_add_neg]; exact coeffsNormLeOne_add hf (coeffsNormLeOne_neg hg)

lemma coeffsNormLeOne_mul {f g : MvPowerSeries τ K} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f * g) := by
  classical
  intro J; rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffsNormLeOne_pow {f : MvPowerSeries τ K} (hf : CoeffsNormLeOne f) (n : ℕ) : CoeffsNormLeOne (f ^ n) := by
  induction n with
  | zero => simpa using coeffsNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffsNormLeOne_mul ih hf

lemma coeffsNormLeOne_prod_pow {σ : Type} {a : σ → MvPowerSeries τ K} (ha : ∀ s, CoeffsNormLeOne (a s)) (d : σ →₀ ℕ) :
    CoeffsNormLeOne (d.prod fun s e => a s ^ e) := by
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun x : MvPowerSeries τ K => CoeffsNormLeOne x)
    (fun x y hx hy => coeffsNormLeOne_mul hx hy) coeffsNormLeOne_one (fun s _ => coeffsNormLeOne_pow (ha s) _)

lemma norm_coeff_subst_le {σ : Type} [Finite σ] {a : σ → MvPowerSeries τ K}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha1 : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ K} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B) (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ B := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB
  intro d _
  rw [smul_eq_mul, norm_mul]
  calc _ ≤ B * 1 := mul_le_mul (hf d) (coeffsNormLeOne_prod_pow ha1 d e) (norm_nonneg _) hB
    _ = B := mul_one B

lemma coeffsNormLeOne_subst {σ : Type} [Finite σ] {a : σ → MvPowerSeries τ K}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha1 : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ K}
    (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (subst a f) := norm_coeff_subst_le ha0 ha1 zero_le_one hf

lemma exists_norm_coeff_subst_le_norm_coeff {σ : Type} [Finite σ] {a : σ → MvPowerSeries τ K}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha1 : ∀ s, CoeffsNormLeOne (a s)) (f : MvPowerSeries σ K)
    (e : τ →₀ ℕ) : ∃ d, ‖coeff e (subst a f)‖ ≤ ‖coeff d f‖ := by
  classical
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e)]
  set s := (coeff_subst_finite ha f e).toFinset
  by_cases hs : s.Nonempty
  · obtain ⟨d, _, hd⟩ := s.exists_max_image (fun d => ‖coeff d f‖) hs
    refine ⟨d, IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d' hd' => ?_⟩
    rw [smul_eq_mul, norm_mul]
    calc _ ≤ ‖coeff d' f‖ * 1 := mul_le_mul le_rfl (coeffsNormLeOne_prod_pow ha1 d' e) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖coeff d f‖ := by rw [mul_one]; exact hd d' hd'
  · rw [Finset.not_nonempty_iff_eq_empty.1 hs]; exact ⟨0, by simp⟩

end

section
variable {σ : Type} {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

lemma coeff_smul_index_pow (f : MvPowerSeries σ R) (I : σ →₀ ℕ) : coeff (p • I) (f ^ p) = coeff I f ^ p := by
  rw [← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map, coeff_expand_smul,
    frobenius_def]

lemma coeff_pow_eq_zero_of_not_dvd (f : MvPowerSeries σ R) {J : σ →₀ ℕ} {i : σ} (h : ¬ p ∣ J i) :
    coeff J (f ^ p) = 0 := by
  rw [← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, coeff_map,
    coeff_expand_of_not_dvd p _ f h, map_zero]

lemma norm_coeff_le_of_norm_coeff_pow_le {K : Type u} [NormedField K] [CharP K p] {T : MvPowerSeries σ K}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ I, ‖coeff I (T ^ p)‖ ≤ c ^ p) (I : σ →₀ ℕ) : ‖coeff I T‖ ≤ c := by
  have := h (p • I)
  rw [coeff_smul_index_pow, norm_pow] at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc (Fact.out : p.Prime).ne_zero).1 this

lemma coeffsNormLeOne_of_pow {K : Type u} [NormedField K] [CharP K p] {T : MvPowerSeries σ K}
    (h : AlgClosedValuedFields.CoeffsNormLeOne (T ^ p)) : AlgClosedValuedFields.CoeffsNormLeOne T :=
  norm_coeff_le_of_norm_coeff_pow_le p zero_le_one (fun I => by rw [one_pow]; exact h I)

lemma constantCoeff_eq_zero_of_constantCoeff_pow_eq_zero {K : Type u} [Field K] {T : MvPowerSeries σ K}
    (h : constantCoeff (T ^ p) = 0) : constantCoeff T = 0 := by
  rw [map_pow] at h; exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution
