import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.QuotientTowers
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.HahnSeriesAlgClosed
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := by
  classical
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c : series j P) := by
  classical
  intro I; rw [coeff_C]; split_ifs <;> simp [hc]

lemma isIntegral_one : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (1 : series j P) := by
  simpa using isIntegral_C (j := j) (c := (1 : P)) (by simp)

lemma isIntegral_zero : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (0 : series j P) := fun I => by simp

lemma isIntegral_add {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_neg {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma isIntegral_sub {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f - g) := by
  rw [sub_eq_add_neg]; exact isIntegral_add hf (isIntegral_neg hg)

lemma isIntegral_mul {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f * g) := fun I => by
  classical
  simpa using norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma isIntegral_pow {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (n : ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f ^ n) := by
  induction n with
  | zero => simpa using isIntegral_one
  | succ n ih => rw [pow_succ]; exact isIntegral_mul ih hf

lemma isIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → series j P) (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f i)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegral_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegral_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isIntegral_prod {ι : Type*} (s : Finset ι) (f : ι → series j P) (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f i)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegral_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isIntegral_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma HasIntegralCoeffs.hasBoundedCoeffs {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, hf⟩

lemma HasIntegralCoeffs.supNorm_le_one {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : supNorm f ≤ 1 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_le zero_le_one hf

lemma isIntegral_of_supNorm_le {f : series j P} (hf : IsBounded f) (h : supNorm f ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f :=
  fun I => (norm_coeff_le_supNorm hf I).trans h

def integerRing : Subring (series j P) where
  carrier := {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f}
  mul_mem' := isIntegral_mul
  one_mem' := isIntegral_one
  add_mem' := isIntegral_add
  zero_mem' := isIntegral_zero
  neg_mem' := isIntegral_neg

lemma isIntegral_det (M : Matrix (Fin j) (Fin j) (series j P)) (h : ∀ a b, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (M a b)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral M.det := by
  let M' : Matrix (Fin j) (Fin j) (integerRing (j := j) (P := P)) := fun a b => ⟨M a b, h a b⟩
  have : M = M'.map (integerRing (j := j) (P := P)).subtype := by ext a b; rfl
  have h2 := RingHom.map_det (integerRing (j := j) (P := P)).subtype M'
  rw [RingHom.mapMatrix_apply] at h2
  rw [this, ← h2]
  exact (Matrix.det M').2

lemma isAdmissible_zero_iff {τ : Fin j → series j P} : IsAdmissible 0 τ ↔ ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m) ∧ constantCoeff (τ m) = 0 := by
  constructor
  · intro h m; exact ⟨(h m).1, norm_le_zero_iff.1 (h m).2⟩
  · intro h m; exact ⟨(h m).1, by rw [(h m).2, norm_zero]⟩

lemma isAdmissible_const_zero {τ : Fin j → series j P} (h : IsAdmissible 0 τ) (m : Fin j) : constantCoeff (τ m) = 0 :=
  (isAdmissible_zero_iff.1 h m).2

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def closure (ε : ℝ) (f g : series j P) : Prop := ∀ I, ‖coeff I (f - g)‖ ≤ ε

lemma closure_refl {ε : ℝ} (hε : 0 ≤ ε) (f : series j P) : closure ε f f := fun I => by simpa using hε

lemma closure.mul {ε : ℝ} {f f' g g' : series j P} (hε : 0 ≤ ε) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g')
    (h1 : closure ε f f') (h2 : closure ε g g') : closure ε (f * g) (f' * g') := fun I => by
  classical
  have e : f * g - f' * g' = f * (g - g') + (f - f') * g' := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simpa using norm_coeff_mul_le zero_le_one hε hf h2 I
  · simpa using norm_coeff_mul_le hε zero_le_one h1 hg' I

lemma closure.pow {ε : ℝ} {f f' : series j P} (hε : 0 ≤ ε) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hf' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f')
    (h : closure ε f f') (n : ℕ) : closure ε (f ^ n) (f' ^ n) := by
  induction n with
  | zero => simpa using closure_refl hε (1 : series j P)
  | succ n ih => rw [pow_succ, pow_succ]; exact closure.mul hε (isIntegral_pow hf n) hf' ih h

lemma monomials_single (τ : Fin j → series j P) (s : Fin j) (n : ℕ) :
    monomialSet τ (Finsupp.single s n) = τ s ^ n := by
  simp [monomialSet, Finsupp.prod_single_index]

lemma isIntegral_monomials {τ : Fin j → series j P} (hτ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m)) (I : Fin j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (monomialSet τ I) := by
  unfold monomialSet Finsupp.prod; exact isIntegral_prod _ _ fun m _ => isIntegral_pow (hτ m) _

lemma closure_monomials {ε : ℝ} (hε : 0 ≤ ε) {τ τ' : Fin j → series j P} (hτ : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ m))
    (hτ' : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (τ' m)) (h : ∀ m, closure ε (τ m) (τ' m)) (I : Fin j →₀ ℕ) :
    closure ε (monomialSet τ I) (monomialSet τ' I) := by
  refine Finsupp.induction I ?_ ?_
  · rw [monomialSum_zero, monomialSum_zero]; exact closure_refl hε _
  · intro s n I _ _ ih
    rw [monomialSum_add, monomialSum_add, monomials_single, monomials_single]
    exact closure.mul hε (isIntegral_pow (hτ s) n) (isIntegral_monomials hτ' I) (closure.pow hε (hτ s) (hτ' s) (h s) n) ih

lemma closure_comp [CompleteSpace P] {ε : ℝ} (hε : 0 ≤ ε) {τ τ' : Fin j → series j P} (hτ : IsAdmissible 0 τ)
    (hτ' : IsAdmissible 0 τ') (h : ∀ m, closure ε (τ m) (τ' m)) {f : series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) :
    ‖coeff J (comparison τ f - comparison τ' f)‖ ≤ ε * supNorm f := by
  rw [map_sub, coeff_comp, coeff_comp, ← Summable.tsum_sub (summable_comp hτ le_rfl zero_lt_one hf J)
    (summable_comp hτ' le_rfl zero_lt_one hf J)]
  refine norm_tsum_le_of_le (mul_nonneg hε (supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, norm_mul, mul_comm ε]
  refine mul_le_mul (norm_coeff_le_supNorm hf I) ?_ (norm_nonneg _) (supNorm_nonneg f)
  have := closure_monomials hε (fun m => (hτ m).1) (fun m => (hτ' m).1) h I J
  rwa [map_sub] at this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isBounded_of_isLocallyConstant {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : IsBounded f := ⟨_, hf.2⟩

lemma constScale_mul {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (f * g) := by
  classical
  refine ⟨by rw [map_mul (constantCoeff (σ := Fin j) (R := P))]; exact mul_ne_zero hf.1 hg.1, fun I => ?_⟩
  have e : constantCoeff (f * g) = constantCoeff f * constantCoeff g := map_mul _ _ _
  rw [e, norm_mul]
  exact norm_coeff_mul_le (norm_nonneg _) (norm_nonneg _) hf.2 hg.2 I

lemma const_comp [CompleteSpace P] {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {f : series j P}
    (hf : IsBounded f) : constantCoeff (comparison τ f) = constantCoeff f := by
  have h1 : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have hb : IsBounded (f - C (constantCoeff f)) := hasBoundedCoeffs_sub hf (hasBoundedCoeffs_C _)
  conv_lhs => rw [h1]
  rw [comp_add hτ le_rfl zero_lt_one (hasBoundedCoeffs_C _) hb, comp_C, map_add, constantCoeff_C]
  have h0 : constantCoeff (comparison τ (f - C (constantCoeff f))) = 0 := by
    rw [comp_eq_subst (fun m => isAdmissible_const_zero hτ m)]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero fun m => isAdmissible_const_zero hτ m)
      (fun m => isAdmissible_const_zero hτ m) (by simp)
  rw [h0, add_zero]

lemma constScale_comp [CompleteSpace P] {τ : Fin j → series j P} (hτ : IsAdmissible 0 τ) {f : series j P}
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (comparison τ f) := by
  refine ⟨by rw [const_comp hτ (isBounded_of_isLocallyConstant hf)]; exact hf.1, fun I => ?_⟩
  rw [const_comp hτ (isBounded_of_isLocallyConstant hf)]
  have := mem_filtration_comp hτ le_rfl zero_le_one (norm_nonneg _) (mem_filtration_of_hasBoundedCoeffs (ρ := 0) hf.2) I
  simpa using this

lemma constScale_jacobian_aut {v : Fin j → series j P} (hv : IsAutomorphism v) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian v) := by
  refine ⟨fun h => ?_, fun I => ?_⟩
  · have := hv.2; rw [h, norm_zero] at this; exact zero_ne_one this
  · rw [hv.2]; exact isIntegral_det _ (fun a b => by simp only [Matrix.of_apply]; exact isIntegral_pderiv (hv.1 a).1 b) I

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ)

lemma aeval_self (a : Fin j) (π : P) : artinSchreier p a π a = X a ^ p - C (π ^ (p - 1)) * X a := by simp [artinSchreier]

lemma aeval_ne_zero {a m : Fin j} (π : P) (h : m ≠ a) : artinSchreier p a π m = X m := by simp [artinSchreier, h]

lemma isAdmissible_aeval (hp : 1 ≤ p) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) : IsAdmissible 0 (artinSchreier p a π) := by
  rw [isAdmissible_zero_iff]; intro m
  by_cases h : m = a
  · subst h; rw [aeval_self]
    refine ⟨isIntegral_sub (isIntegral_pow (isIntegral_X _) _) (isIntegral_mul (isIntegral_C ?_) (isIntegral_X _)), ?_⟩
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ
    · simp [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow (by omega : p ≠ 0)]
  · rw [aeval_ne_zero p π h]; exact ⟨isIntegral_X m, constantCoeff_X m⟩

lemma charP_powerSeries [CharP P p] : CharP (series j P) p :=
  charP_of_injective_algebraMap (algebraMap P (series j P)).injective p

lemma derivative_X (b m : Fin j) : pairing b (X m : series j P) = if b = m then 1 else 0 := by
  classical
  rw [pderiv_eq, pderiv_X]; split_ifs <;> simp_all

lemma derivative_rootSet [Fact p.Prime] [CharP P p] (a b m : Fin j) (π : P) :
    pairing b (artinSchreier p a π m) = if b = m then (if m = a then -C (π ^ (p - 1)) else 1) else 0 := by
  classical
  have := charP_powerSeries (j := j) (P := P) p
  by_cases h : m = a
  · subst h
    rw [aeval_self, pderiv_eq, map_sub, Derivation.leibniz, pderiv_pow, pderiv_C, ← pderiv_eq, derivative_X]
    simp only [CharP.cast_eq_zero, zero_mul, smul_eq_mul]
    split_ifs <;> simp_all
  · rw [aeval_ne_zero p π h, derivative_X]; simp [h]

lemma jacobian_aeval [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) :
    jacobian (artinSchreier p a π) = -C (π ^ (p - 1)) := by
  classical
  unfold jacobian
  have : (Matrix.of fun m b => pairing b (artinSchreier p a π m)) =
      Matrix.diagonal (fun m => if m = a then -C (π ^ (p - 1)) else 1) := by
    ext m b
    rw [Matrix.of_apply, derivative_rootSet, Matrix.diagonal_apply]
    by_cases h : m = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [this, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']

lemma constScale_jacobian_aeval [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ : π ≠ 0) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (artinSchreier p a π)) := by
  classical
  rw [jacobian_aeval]
  refine ⟨by simp [hπ], fun I => ?_⟩
  rw [← map_neg, coeff_C, constantCoeff_C]; split_ifs <;> simp

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData
