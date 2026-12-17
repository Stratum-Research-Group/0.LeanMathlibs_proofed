import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.AgreementUpToOrder
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis)

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

def initialIndex : Fin n → Fin p := fun _ => ⟨0, hp.out.pos⟩

def indexMap (m : Fin n) : Fin n → Fin p := fun m' => if m' = m then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩

lemma monotone_zero : monomialOf z (initialIndex (p := p)) = 1 := by simp [monomialOf, initialIndex]

lemma strictMono_zero : monomialSet z (initialIndex (p := p)) = 1 := by simp [monomialSet, initialIndex]

lemma monotone_succ (m : Fin n) : monomialOf z (indexMap (p := p) m) = z m := by
  unfold monomialOf indexMap
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ m) h

lemma strictMono_succ (m : Fin n) : monomialSet z (indexMap (p := p) m) = C (z m) + X m := by
  unfold monomialSet indexMap
  rw [Finset.prod_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ m) h

lemma apply_one (hu : IsOrthogonalBasis p z) (N : ℕ) : truncatedSeries hu N 1 = 1 := by
  induction N with
  | zero => simp [apply_zero]
  | succ N ih =>
    have h1 : (1 : E) = monomialOf z (initialIndex (p := p)) * 1 ^ p := by rw [monotone_zero]; simp
    conv_lhs => rw [h1]
    rw [tau_single, ih, strictMono_zero]
    simp

lemma apply_coord (hu : IsOrthogonalBasis p z) (N : ℕ) (m : Fin n) : AgreesUpTo p N (truncatedSeries hu N (z m)) (C (z m) + X m) := by
  cases N with
  | zero =>
    rw [agrees_zero_iff, constantCoeff_tau]
    simp
  | succ N =>
    have h1 : z m = monomialOf z (indexMap (p := p) m) * 1 ^ p := by rw [monotone_succ]; simp
    conv_lhs => rw [h1]
    rw [tau_single, apply_one, strictMono_succ]
    simp only [one_pow, mul_one]
    exact AgreesUpTo.refl _ _

lemma apply_compatible (hu : IsOrthogonalBasis p z) (N : ℕ) (x : E) : AgreesUpTo p N (truncatedSeries hu (N + 1) x) (truncatedSeries hu N x) := by
  induction N generalizing x with
  | zero => rw [agrees_zero_iff, constantCoeff_tau, constantCoeff_tau]
  | succ N ih =>
    rw [apply_succ hu (N + 1), apply_succ hu N]
    exact AgreesUpTo.sum _ fun I _ => (AgreesUpTo.refl _ _).mul (ih _).frobenius

lemma apply_le (hu : IsOrthogonalBasis p z) {M N : ℕ} (h : M ≤ N) (x : E) :
    AgreesUpTo p M (truncatedSeries hu N x) (truncatedSeries hu M x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact AgreesUpTo.refl _ _
  | succ k ih =>
    exact ((apply_compatible hu (M + k) x).mono hp.out.pos (by omega)).trans (ih (by omega))

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

lemma apply_mul (hu : IsOrthogonalBasis p z) (N : ℕ) :
    ∀ x y : E, AgreesUpTo p N (truncatedSeries hu N (x * y)) (truncatedSeries hu N x * truncatedSeries hu N y) := by
  induction N with
  | zero =>
    intro x y
    rw [agrees_zero_iff, map_mul, constantCoeff_tau, constantCoeff_tau, constantCoeff_tau]
  | succ N ih =>
    have hprod : ∀ {ι : Type} (s : Finset ι) (w : ι → E),
        AgreesUpTo p N (truncatedSeries hu N (∏ m ∈ s, w m)) (∏ m ∈ s, truncatedSeries hu N (w m)) := by
      intro ι s w
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.prod_empty, apply_one]
        exact AgreesUpTo.refl _ _
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (ih _ _).trans ((AgreesUpTo.refl _ _).mul ihs)
    have hpow : ∀ (w : E) (k : ℕ), AgreesUpTo p N (truncatedSeries hu N (w ^ k)) (truncatedSeries hu N w ^ k) := by
      intro w k
      simpa using hprod (Finset.range k) (fun _ => w)
    have hW : ∀ Q : Fin n → ℕ, AgreesUpTo p N (truncatedSeries hu N (∏ m, z m ^ Q m))
        (∏ m, (C (z m) + X m) ^ Q m) := fun Q =>
      (hprod Finset.univ _).trans (AgreesUpTo.prod _ fun m _ => (hpow _ _).trans ((apply_coord hu N m).pow _))
    intro x y
    have ex_xy : x * y = ∑ I, ∑ J, monomialOf z (addMod I J) *
        ((∏ m, z m ^ (((I m : ℕ) + J m) / p)) * (exponent hu x I * exponent hu y J)) ^ p := by
      conv_lhs => rw [expansion_spec hu x, expansion_spec hu y]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      have h := prod_split z I J
      rw [show monomialOf z I * exponent hu x I ^ p * (monomialOf z J * exponent hu y J ^ p) =
        (monomialOf z I * monomialOf z J) * (exponent hu x I * exponent hu y J) ^ p by ring]
      unfold monomialOf
      rw [h, mul_pow, mul_pow]
      simp only [addMod]
      ring
    rw [ex_xy]
    simp only [apply_sum, tau_single]
    rw [apply_succ hu N x, apply_succ hu N y, Finset.sum_mul_sum]
    refine AgreesUpTo.sum _ fun I _ => AgreesUpTo.sum _ fun J _ => ?_
    have hS : monomialSet z I * monomialSet z J = monomialSet z (addMod I J) *
        (∏ m, (C (z m) + X m) ^ (((I m : ℕ) + J m) / p)) ^ p := by
      unfold monomialSet
      rw [prod_split]
      rfl
    rw [show monomialSet z I * truncatedSeries hu N (exponent hu x I) ^ p * (monomialSet z J * truncatedSeries hu N (exponent hu y J) ^ p) =
      (monomialSet z I * monomialSet z J) * (truncatedSeries hu N (exponent hu x I) * truncatedSeries hu N (exponent hu y J)) ^ p by ring,
      hS, mul_assoc, ← mul_pow]
    exact (AgreesUpTo.refl _ _).mul (AgreesUpTo.frobenius ((ih _ _).trans ((hW _).mul (ih _ _))))

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}
  [IsUltrametricDist E]

def bound (c : ℝ) (f : MvPowerSeries (Fin n) E) : Prop := ∀ I, ‖coeff I f‖ ≤ c

lemma bound.mul {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) {f g : MvPowerSeries (Fin n) E} (hf : bound c f)
    (hg : bound d g) : bound (c * d) (f * g) := fun I => by
  classical
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hd) fun x _ => by
    rw [norm_mul]
    exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hc

lemma bound.sum {c : ℝ} (hc : 0 ≤ c) {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (h : ∀ i ∈ s, bound c (f i)) : bound c (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i hi => h i hi I

lemma bound_one : bound 1 (1 : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_one]
  split_ifs <;> simp

lemma bound.pow {c : ℝ} (hc : 0 ≤ c) {f : MvPowerSeries (Fin n) E} (hf : bound c f) (k : ℕ) :
    bound (c ^ k) (f ^ k) := by
  induction k with
  | zero => simpa using bound_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul (pow_nonneg hc k) hc hf

lemma bound_base {m : Fin n} (hz : ‖z m‖ ≤ 1) : bound 1 (C (z m) + X m : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [map_add, coeff_C, coeff_X]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp [hz]

lemma bound_strictMono (hz : ∀ m, ‖z m‖ ≤ 1) (I : Fin n → Fin p) : bound 1 (monomialSet z I) := by
  unfold monomialSet
  classical
  have : ∀ s : Finset (Fin n), bound 1 (∏ m ∈ s, (C (z m) + X m) ^ (I m : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using bound_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      simpa using ((bound_base (hz a)).pow zero_le_one (I a : ℕ)).mul (by simp) zero_le_one ih
  exact this _

lemma norm_le (hu : IsOrthogonalBasis p z) (m : Fin n) : ‖z m‖ ≤ 1 := (hu.2 (fun _ => 0) initialIndex).2 m

lemma apply_le_bound (hu : IsOrthogonalBasis p z) (N : ℕ) (x : E) : bound ‖x‖ (truncatedSeries hu N x) := by
  induction N generalizing x with
  | zero =>
    intro I
    classical
    rw [apply_zero, coeff_C]
    split_ifs <;> simp
  | succ N ih =>
    rw [apply_succ]
    refine bound.sum (norm_nonneg _) _ fun I _ => ?_
    have h := (bound_strictMono (norm_le hu) I).mul zero_le_one (by positivity)
      ((ih (exponent hu x I)).pow (norm_nonneg _) p)
    exact fun J => (h J).trans (by rw [one_mul]; exact expansion_normalize hu x I)

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
