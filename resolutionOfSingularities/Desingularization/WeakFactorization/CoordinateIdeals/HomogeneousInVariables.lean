import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.IntersectionCentre
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CoordinateIdeals
open IsLocalRing MvPolynomial
universe u

section
variable {R : Type u} [CommRing R] {n : ℕ} (z : Fin n → R)

abbrev coordinateIdeal (S : Finset (Fin n)) : Ideal R := Ideal.span (z '' (S : Set (Fin n)))

def IsHomogeneousInVars (T : Finset (Fin n)) (N : ℕ) (F : MvPolynomial (Fin n) R) : Prop :=
  (∀ β, F.coeff β ≠ 0 → β.degree = N) ∧ ∀ β, F.coeff β ≠ 0 → ∀ i ∉ T, β i = 0

def IsFormValue (J : Ideal R) (T : Finset (Fin n)) (N : ℕ) (x : R) : Prop :=
  ∃ F : MvPolynomial (Fin n) R, IsHomogeneousInVars T N F ∧ (∀ β, F.coeff β ∈ J) ∧ eval z F = x

variable {z}

theorem isHomogeneousInVars_zero {T : Finset (Fin n)} {N : ℕ} : IsHomogeneousInVars T N (0 : MvPolynomial (Fin n) R) := by
  refine ⟨fun β h => ?_, fun β h => ?_⟩ <;> simp at h

theorem isHomogeneousInVars_add {T : Finset (Fin n)} {N : ℕ} {F G : MvPolynomial (Fin n) R} (hF : IsHomogeneousInVars T N F)
    (hG : IsHomogeneousInVars T N G) : IsHomogeneousInVars T N (F + G) := by
  have key : ∀ β, (F + G).coeff β ≠ 0 → F.coeff β ≠ 0 ∨ G.coeff β ≠ 0 := by
    intro β h
    by_contra hc
    push Not at hc
    apply h
    rw [MvPolynomial.coeff_add_apply, hc.1, hc.2, add_zero]
  refine ⟨fun β h => ?_, fun β h => ?_⟩
  · rcases key β h with h' | h'
    · exact hF.1 β h'
    · exact hG.1 β h'
  · rcases key β h with h' | h'
    · exact hF.2 β h'
    · exact hG.2 β h'

theorem isHomogeneousInVars_sub {T : Finset (Fin n)} {N : ℕ} {F G : MvPolynomial (Fin n) R} (hF : IsHomogeneousInVars T N F)
    (hG : IsHomogeneousInVars T N G) : IsHomogeneousInVars T N (F - G) := by
  have key : ∀ β, (F - G).coeff β ≠ 0 → F.coeff β ≠ 0 ∨ G.coeff β ≠ 0 := by
    intro β h
    by_contra hc
    push Not at hc
    apply h
    rw [AddMonoidAlgebra.coeff_sub_apply, hc.1, hc.2, sub_zero]
  refine ⟨fun β h => ?_, fun β h => ?_⟩
  · rcases key β h with h' | h'
    · exact hF.1 β h'
    · exact hG.1 β h'
  · rcases key β h with h' | h'
    · exact hF.2 β h'
    · exact hG.2 β h'

theorem isHomogeneousInVars_C_mul {T : Finset (Fin n)} {N : ℕ} {F : MvPolynomial (Fin n) R} (c : R)
    (hF : IsHomogeneousInVars T N F) : IsHomogeneousInVars T N (C c * F) := by
  refine ⟨fun β h => hF.1 β ?_, fun β h => hF.2 β ?_⟩ <;>
  · rw [coeff_C_mul] at h
    exact right_ne_zero_of_mul h

theorem isHomogeneousInVars_X_mul {T : Finset (Fin n)} {N : ℕ} {F : MvPolynomial (Fin n) R} {i : Fin n} (hi : i ∈ T)
    (hF : IsHomogeneousInVars T N F) : IsHomogeneousInVars T (N + 1) (X i * F) := by
  classical
  refine ⟨fun β h => ?_, fun β h j hj => ?_⟩
  · rw [coeff_X_mul'] at h
    split_ifs at h with hβ
    · have hle : Finsupp.single i 1 ≤ β :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hβ))
      rw [← tsub_add_cancel_of_le hle, map_add, hF.1 _ h, Finsupp.degree_single]
    · exact absurd rfl h
  · rw [coeff_X_mul'] at h
    split_ifs at h with hβ
    · have hle : Finsupp.single i 1 ≤ β :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hβ))
      have h0 := hF.2 _ h j hj
      have hji : i ≠ j := fun e => hj (e ▸ hi)
      rw [← tsub_add_cancel_of_le hle, Finsupp.add_apply, h0, zero_add, Finsupp.single_apply, if_neg hji]
    · exact absurd rfl h

theorem isHomogeneousInVars_mono {T S : Finset (Fin n)} {N : ℕ} {F : MvPolynomial (Fin n) R} (hTS : T ⊆ S)
    (hF : IsHomogeneousInVars T N F) : IsHomogeneousInVars S N F := by
  exact ⟨hF.1, fun β h i hi => hF.2 β h i fun hiT => hi (hTS hiT)⟩

variable (z)

theorem isFormValue_zero {J : Ideal R} {T : Finset (Fin n)} {N : ℕ} : IsFormValue z J T N 0 := by
  exact ⟨0, isHomogeneousInVars_zero, fun β => by simp, by simp⟩

variable {z}

theorem isFormValue_add {J : Ideal R} {T : Finset (Fin n)} {N : ℕ} {x y : R} (hx : IsFormValue z J T N x)
    (hy : IsFormValue z J T N y) : IsFormValue z J T N (x + y) := by
  obtain ⟨F, hF, hFJ, rfl⟩ := hx
  obtain ⟨G, hG, hGJ, rfl⟩ := hy
  refine ⟨F + G, isHomogeneousInVars_add hF hG, fun β => ?_, by rw [map_add]⟩
  rw [MvPolynomial.coeff_add_apply]
  exact J.add_mem (hFJ β) (hGJ β)

theorem isFormValue_mul {J : Ideal R} {T : Finset (Fin n)} {N : ℕ} {x : R} (c : R) (hx : IsFormValue z J T N x) :
    IsFormValue z J T N (c * x) := by
  obtain ⟨F, hF, hFJ, rfl⟩ := hx
  refine ⟨C c * F, isHomogeneousInVars_C_mul c hF, fun β => ?_, by rw [map_mul, eval_C]⟩
  rw [coeff_C_mul]
  exact J.mul_mem_left c (hFJ β)

theorem isFormValue_mul_of_mem {J : Ideal R} {T : Finset (Fin n)} {N : ℕ} {x j : R} (hj : j ∈ J)
    (hx : IsFormValue z ⊤ T N x) : IsFormValue z J T N (j * x) := by
  obtain ⟨F, hF, -, rfl⟩ := hx
  refine ⟨C j * F, isHomogeneousInVars_C_mul j hF, fun β => ?_, by rw [map_mul, eval_C]⟩
  rw [coeff_C_mul]
  exact J.mul_mem_right _ hj

theorem isFormValue_coordinate_mul {J : Ideal R} {T : Finset (Fin n)} {N : ℕ} {x : R} {i : Fin n} (hi : i ∈ T)
    (hx : IsFormValue z J T N x) : IsFormValue z J T (N + 1) (z i * x) := by
  classical
  obtain ⟨F, hF, hFJ, rfl⟩ := hx
  refine ⟨X i * F, isHomogeneousInVars_X_mul hi hF, fun β => ?_, by rw [map_mul, eval_X]⟩
  rw [coeff_X_mul']
  split_ifs
  · exact hFJ _
  · exact J.zero_mem

variable (z)

theorem isFormValue_top_zero {T : Finset (Fin n)} (x : R) : IsFormValue z ⊤ T 0 x := by
  refine ⟨C x, ⟨fun β hβ => ?_, fun β hβ i _ => ?_⟩, fun _ => Submodule.mem_top, by rw [eval_C]⟩
  · rw [coeff_C] at hβ
    split_ifs at hβ with h0
    · rw [← h0, map_zero]
    · exact absurd rfl hβ
  · rw [coeff_C] at hβ
    split_ifs at hβ with h0
    · rw [← h0]
      rfl
    · exact absurd rfl hβ

theorem isFormValue_of_mem_pow {T : Finset (Fin n)} (N : ℕ) :
    ∀ x, x ∈ (coordinateIdeal z T) ^ N → IsFormValue z ⊤ T N x := by
  induction N with
  | zero => intro x _; exact isFormValue_top_zero z x
  | succ N ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hfa := ih a ha
      change b ∈ Submodule.span R _ at hb
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi, rfl⟩ := hy
        rw [mul_comm]
        exact isFormValue_coordinate_mul (Finset.mem_coe.mp hi) hfa
      | zero => rw [mul_zero]; exact isFormValue_zero z
      | add y w _ _ hy hw => rw [mul_add]; exact isFormValue_add hy hw
      | smul c y _ hy => rw [smul_eq_mul, mul_left_comm]; exact isFormValue_mul c hy
    · intro x y hx hy
      exact isFormValue_add hx hy

theorem isFormValue_of_mem_mul_pow {J : Ideal R} {T : Finset (Fin n)} {N : ℕ} {x : R}
    (hx : x ∈ J * (coordinateIdeal z T) ^ N) : IsFormValue z J T N x := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    exact isFormValue_mul_of_mem ha (isFormValue_of_mem_pow z N b hb)
  · intro x y hx hy
    exact isFormValue_add hx hy

theorem prod_pow_mem_pow (I : Ideal R) (s : Finset (Fin n)) (e : Fin n → ℕ) :
    (∀ i ∈ s, z i ∈ I) → ∏ i ∈ s, z i ^ e i ∈ I ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s has ih =>
    intro h
    rw [Finset.prod_insert has, Finset.sum_insert has, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (h a (Finset.mem_insert_self a s)) _)
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_of_isFormValue {J : Ideal R} {T : Finset (Fin n)} {N : ℕ} {x : R} (hx : IsFormValue z J T N x) :
    x ∈ J * (coordinateIdeal z T) ^ N := by
  classical
  obtain ⟨F, hF, hFJ, rfl⟩ := hx
  rw [MvPolynomial.eval_eq]
  refine Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_mul (hFJ β) ?_
  have hβ0 : F.coeff β ≠ 0 := mem_support_iff.mp hβ
  have hoff := hF.2 β hβ0
  have hsuppT : β.support ⊆ T := by
    intro i hi
    by_contra hiT
    exact (Finsupp.mem_support_iff.mp hi) (hoff i hiT)
  have hprod : ∏ i ∈ β.support, z i ^ β i = ∏ i ∈ T, z i ^ β i := by
    refine Finset.prod_subset hsuppT ?_
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hdeg : ∑ i ∈ T, β i = N := by
    rw [← hF.1 β hβ0]
    change ∑ i ∈ T, β i = ∑ i ∈ β.support, β i
    symm
    refine Finset.sum_subset hsuppT ?_
    intro i _ hi
    exact Finsupp.notMem_support_iff.mp hi
  rw [hprod, ← hdeg]
  exact prod_pow_mem_pow z _ T β fun i hi => Ideal.subset_span ⟨i, hi, rfl⟩

theorem mem_pow_of_coordinate_mul_mem (T : Finset (Fin n)) (t : Fin n) (hP : (coordinateIdeal z T).IsPrime) (ht : z t ∉ coordinateIdeal z T)
    (hQ : ∀ N F, IsHomogeneousInVars T N F → eval z F = 0 → ∀ β, F.coeff β ∈ coordinateIdeal z T) :
    ∀ k x, z t * x ∈ (coordinateIdeal z T) ^ k → x ∈ (coordinateIdeal z T) ^ k := by
  intro k
  induction k with
  | zero => intro x _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ k ih =>
    intro x hx
    have hxk : x ∈ coordinateIdeal z T ^ k := ih x (Ideal.pow_le_pow_right (Nat.le_succ k) hx)
    obtain ⟨F, hF, -, hFx⟩ := isFormValue_of_mem_pow z k x hxk
    have hmul : z t * x ∈ coordinateIdeal z T * coordinateIdeal z T ^ k := by rwa [← pow_succ']
    obtain ⟨G, hG, hGP, hGx⟩ := isFormValue_of_mem_mul_pow z hmul
    have hH := isHomogeneousInVars_sub (isHomogeneousInVars_C_mul (z t) hF) hG
    have hev : eval z (C (z t) * F - G) = 0 := by
      rw [map_sub, map_mul, eval_C, hFx, hGx, sub_self]
    have hcoef := hQ k _ hH hev
    have hFP : ∀ β, F.coeff β ∈ coordinateIdeal z T := by
      intro β
      have h1 := hcoef β
      rw [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul] at h1
      have h2 : z t * F.coeff β ∈ coordinateIdeal z T := by
        have := (coordinateIdeal z T).add_mem h1 (hGP β)
        rwa [sub_add_cancel] at this
      exact (hP.mem_or_mem h2).resolve_left ht
    rw [pow_succ']
    exact mem_of_isFormValue z ⟨F, hF, hFP, hFx⟩

theorem coeff_eq_zero_of_forall_coeff_ne_zero {F : MvPolynomial (Fin n) R}
    (hzero : ∀ γ, F.coeff γ ≠ 0 → γ = 0) (hev : eval z F = 0) (β : Fin n →₀ ℕ) : F.coeff β = 0 := by
  classical
  by_contra hne
  have hβ := hzero β hne
  subst hβ
  apply hne
  rw [MvPolynomial.eval_eq, Finset.sum_eq_single 0] at hev
  · simpa using hev
  · intro γ hγ hγ0
    exact absurd (hzero γ (mem_support_iff.mp hγ)) hγ0
  · intro h0
    rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul]

theorem coeff_mem_of_eval_eq_zero_of_prime (hP : ∀ S : Finset (Fin n), (coordinateIdeal z S).IsPrime)
    (hz : ∀ (S : Finset (Fin n)) (j : Fin n), j ∉ S → z j ∉ coordinateIdeal z S) (T : Finset (Fin n)) :
    ∀ N F, IsHomogeneousInVars T N F → eval z F = 0 → ∀ β, F.coeff β ∈ coordinateIdeal z T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro N F hF hev β
    have hzero : ∀ γ, F.coeff γ ≠ 0 → γ = 0 := fun γ hγ =>
      Finsupp.ext fun i => hF.2 γ hγ i (Finset.notMem_empty i)
    rw [coeff_eq_zero_of_forall_coeff_ne_zero z hzero hev β]
    exact Submodule.zero_mem _
  | @insert t T htT ih =>
    have hPT : coordinateIdeal z T ≤ coordinateIdeal z (insert t T) := by
      refine Ideal.span_mono (Set.image_mono ?_)
      intro i hi
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hi))
    have hzt : z t ∈ coordinateIdeal z (insert t T) :=
      Ideal.subset_span ⟨t, Finset.mem_coe.mpr (Finset.mem_insert_self t T), rfl⟩
    have hmulT := mem_pow_of_coordinate_mul_mem z T t (hP T) (hz T t htT) ih
    intro N
    induction N with
    | zero =>
      intro F hF hev β
      have hzero : ∀ γ, F.coeff γ ≠ 0 → γ = 0 := fun γ hγ =>
        (Finsupp.degree_eq_zero_iff γ).mp (hF.1 γ hγ)
      rw [coeff_eq_zero_of_forall_coeff_ne_zero z hzero hev β]
      exact Submodule.zero_mem _
    | succ d ihd =>
      intro F hF hev β
      have hH : IsHomogeneousInVars (insert t T) d (F.divMonomial (Finsupp.single t 1)) := by
        refine ⟨fun γ hγ => ?_, fun γ hγ i hi => ?_⟩
        · rw [coeff_divMonomial] at hγ
          have h1 := hF.1 _ hγ
          rw [map_add, Finsupp.degree_single] at h1
          omega
        · rw [coeff_divMonomial] at hγ
          have h1 := hF.2 _ hγ i hi
          rw [Finsupp.add_apply] at h1
          omega
      have hG : IsHomogeneousInVars T (d + 1) (F.modMonomial (Finsupp.single t 1)) := by
        refine ⟨fun γ hγ => ?_, fun γ hγ i hi => ?_⟩
        · by_cases hle : Finsupp.single t 1 ≤ γ
          · rw [coeff_modMonomial_of_le _ hle] at hγ
            exact absurd rfl hγ
          · rw [coeff_modMonomial_of_not_le _ hle] at hγ
            exact hF.1 γ hγ
        · by_cases hle : Finsupp.single t 1 ≤ γ
          · rw [coeff_modMonomial_of_le _ hle] at hγ
            exact absurd rfl hγ
          · rw [coeff_modMonomial_of_not_le _ hle] at hγ
            by_cases hit : i = t
            · rw [hit]
              rw [Finsupp.single_le_iff] at hle
              omega
            · refine hF.2 γ hγ i ?_
              rw [Finset.mem_insert]
              rintro (h | h)
              · exact hit h
              · exact hi h
      have hsplit : eval z F = z t * eval z (F.divMonomial (Finsupp.single t 1)) +
          eval z (F.modMonomial (Finsupp.single t 1)) := by
        conv_lhs => rw [← divMonomial_add_modMonomial F (Finsupp.single t 1)]
        rw [map_add, map_mul, show (monomial (Finsupp.single t 1) (1 : R)) = X t from rfl, eval_X]
      have hev' : z t * eval z (F.divMonomial (Finsupp.single t 1)) +
          eval z (F.modMonomial (Finsupp.single t 1)) = 0 := by
        rw [← hsplit]
        exact hev
      have hGmem : eval z (F.modMonomial (Finsupp.single t 1)) ∈ coordinateIdeal z T ^ (d + 1) := by
        have := mem_of_isFormValue z (J := ⊤) ⟨_, hG, fun _ => Submodule.mem_top, rfl⟩
        rwa [Ideal.top_mul] at this
      have hHmem : eval z (F.divMonomial (Finsupp.single t 1)) ∈ coordinateIdeal z T ^ (d + 1) := by
        apply hmulT (d + 1)
        have h1 : z t * eval z (F.divMonomial (Finsupp.single t 1)) =
            -eval z (F.modMonomial (Finsupp.single t 1)) := by
          linear_combination hev'
        rw [h1]
        exact Submodule.neg_mem _ hGmem
      have hHcoef : ∀ γ, (F.divMonomial (Finsupp.single t 1)).coeff γ ∈ coordinateIdeal z (insert t T) := by
        have hmem : eval z (F.divMonomial (Finsupp.single t 1)) ∈
            coordinateIdeal z (insert t T) * coordinateIdeal z (insert t T) ^ d := by
          rw [← pow_succ']
          exact Ideal.pow_right_mono hPT (d + 1) hHmem
        obtain ⟨H', hH', hH'P, hH'ev⟩ := isFormValue_of_mem_mul_pow z hmem
        have hdiff := ihd _ (isHomogeneousInVars_sub hH hH') (by rw [map_sub, hH'ev, sub_self])
        intro γ
        have h1 := (coordinateIdeal z (insert t T)).add_mem (hdiff γ) (hH'P γ)
        rwa [AddMonoidAlgebra.coeff_sub_apply, sub_add_cancel] at h1
      have hGcoef : ∀ γ, (F.modMonomial (Finsupp.single t 1)).coeff γ ∈ coordinateIdeal z (insert t T) := by
        obtain ⟨K, hK, -, hKev⟩ := isFormValue_of_mem_pow z (d + 1) _ hHmem
        have hsum := ih (d + 1) _ (isHomogeneousInVars_add hG (isHomogeneousInVars_C_mul (z t) hK))
          (by rw [map_add, map_mul, eval_C, hKev]; linear_combination hev')
        intro γ
        have h1 := hPT (hsum γ)
        rw [MvPolynomial.coeff_add_apply, coeff_C_mul] at h1
        have h2 : z t * K.coeff γ ∈ coordinateIdeal z (insert t T) := Ideal.mul_mem_right _ _ hzt
        have h3 := (coordinateIdeal z (insert t T)).sub_mem h1 h2
        rwa [add_sub_cancel_right] at h3
      by_cases hle : Finsupp.single t 1 ≤ β
      · have h1 := hHcoef (β - Finsupp.single t 1)
        rwa [coeff_divMonomial, add_tsub_cancel_of_le hle] at h1
      · rw [← coeff_modMonomial_of_not_le F hle]
        exact hGcoef β

end

theorem coeff_mem_of_eval_eq_zero {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {z : Fin n → R}
    (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (T : Finset (Fin n)) (N : ℕ) (F : MvPolynomial (Fin n) R) (hF : F.IsHomogeneous N)
    (hT : ∀ β ∈ F.support, ∀ i ∉ T, β i = 0) (h : MvPolynomial.eval z F = 0) :
    ∀ β, F.coeff β ∈ Ideal.span (z '' (T : Set (Fin n))) := by
  have hhom : IsHomogeneousInVars T N F := by
    refine ⟨fun β hβ => ?_, fun β hβ i hi => hT β (mem_support_iff.mpr hβ) i hi⟩
    have h1 := hF hβ
    rw [Finsupp.degree_eq_weight_one]
    exact h1
  exact coeff_mem_of_eval_eq_zero_of_prime z
    (fun S => Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hspan hdim S)
    (fun S j hj => Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem
      hspan hdim S j hj) T N F hhom h

end Desingularization.WeakFactorization.CoordinateIdeals
