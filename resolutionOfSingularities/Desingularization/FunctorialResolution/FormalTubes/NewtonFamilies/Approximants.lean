import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.VanishingIdeals
import Desingularization.FunctorialResolution.FormalTubes.MatrixNewton.UniqueSolution
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

theorem derivation_mem_span_pow (E : EtaleCoordinateChart F A) (j : Fin E.numCoords) {n : ℕ} {x : A} (hx : x ∈ Ideal.span {E.parameter ^ n}) :
    E.derivation j x ∈ Ideal.span {E.parameter ^ n} := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Derivation.leibniz, Derivation.leibniz_pow, E.7 j]
  simp only [smul_eq_mul, mul_zero, smul_zero, zero_add, add_zero]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem det_sub_det_mem {n : ℕ} (I : Ideal A) (M N : Matrix (Fin n) (Fin n) A) (h : ∀ i j, M i j - N i j ∈ I) :
    M.det - N.det ∈ I := by
  refine Ideal.Quotient.eq.mp ?_
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.mpr (h i j)

theorem exists_next_approximant (E : EtaleCoordinateChart F A) (n : ℕ) (x : A) (hx : x ∈ E.vanishingIdeal n) :
    ∃ x' ∈ E.vanishingIdeal (n + 1), x - x' ∈ Ideal.span {E.parameter ^ n} := by
  obtain ⟨x', hx', s, hs, hsum⟩ := Submodule.mem_sup.mp (vanishingIdeal_le_sup_span_pow E (Nat.le_succ n) hx)
  refine ⟨x', hx', ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hs

open Classical in
noncomputable def nextApproximant (E : EtaleCoordinateChart F A) (n : ℕ) (x : A) : A :=
  if h : x ∈ E.vanishingIdeal n then Classical.choose (exists_next_approximant E n x h) else x

theorem nextApproximant_spec (E : EtaleCoordinateChart F A) {n : ℕ} {x : A} (h : x ∈ E.vanishingIdeal n) :
    nextApproximant E n x ∈ E.vanishingIdeal (n + 1) ∧ x - nextApproximant E n x ∈ Ideal.span {E.parameter ^ n} := by
  have hs := Classical.choose_spec (exists_next_approximant E n x h)
  simp only [nextApproximant, dif_pos h]
  exact hs

noncomputable def approximant (E : EtaleCoordinateChart F A) (N : ℕ) (g : Fin E.codim → A) : ℕ → Fin E.codim → A
  | 0 => g
  | m + 1 => fun i => nextApproximant E (N + m) (approximant E N g m i)

variable (E : EtaleCoordinateChart F A) {N : ℕ} {g : Fin E.codim → A}

theorem approximant_mem_preimageIdeal (hg : ∀ i, g i ∈ E.vanishingIdeal N) : ∀ m i, approximant E N g m i ∈ E.vanishingIdeal (N + m) := by
  intro m
  induction m with
  | zero => intro i; exact hg i
  | succ m ih => intro i; exact (nextApproximant_spec E (ih i)).1

theorem approximant_succ_sub_mem (hg : ∀ i, g i ∈ E.vanishingIdeal N) (m : ℕ) (i : Fin E.codim) :
    approximant E N g (m + 1) i - approximant E N g m i ∈ Ideal.span {E.parameter ^ (N + m)} := by
  have hs := (nextApproximant_spec E (approximant_mem_preimageIdeal E hg m i)).2
  show nextApproximant E (N + m) (approximant E N g m i) - approximant E N g m i ∈ _
  rw [← neg_sub]
  exact neg_mem hs

theorem approximants_cauchy (hg : ∀ i, g i ∈ E.vanishingIdeal N) (m : ℕ) (i : Fin E.codim) :
    ∀ m', m ≤ m' → approximant E N g m' i - approximant E N g m i ∈ Ideal.span {E.parameter ^ (N + m)} := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base => rw [sub_self]; exact zero_mem _
  | succ m' hmm' ih =>
    have hstep := approximant_succ_sub_mem E hg m' i
    have hle : Ideal.span {E.parameter ^ (N + m')} ≤ Ideal.span {E.parameter ^ (N + m)} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega))
    have := add_mem (hle hstep) ih
    rwa [sub_add_sub_cancel] at this

theorem approximant_sub_initial_mem (hg : ∀ i, g i ∈ E.vanishingIdeal N) (m : ℕ) (i : Fin E.codim) :
    approximant E N g m i - g i ∈ Ideal.span {E.parameter ^ N} := by
  have h := approximants_cauchy E hg 0 i m (Nat.zero_le m)
  rw [Nat.add_zero] at h
  exact h

theorem exists_limit_approximants (hg : ∀ i, g i ∈ E.vanishingIdeal N) {R : Type u} [CommRing R] [Algebra k R] (t : R) (hR : IsAdicCompleteNonZeroDivisor R t)
    (y' : A →ₐ[k] R) (hy' : y' E.parameter = t) (i : Fin E.codim) :
    ∃ L : R, ∀ m, y' (approximant E N g m i) - L ∈ Ideal.span {t ^ (N + m)} := by
  have hmap : ∀ {a : A} {n : ℕ}, a ∈ Ideal.span {E.parameter ^ n} → y' a ∈ Ideal.span {t ^ n} := by
    intro a n ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, map_pow, hy']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  haveI : IsPrecomplete (Ideal.span {t}) R := hR.2.toIsPrecomplete
  obtain ⟨L, hL⟩ := MatrixNewton.exists_limit_of_pow_dvd_sub (T := t) inferInstance
    (fun n => y' (approximant E N g n i)) (fun n => by
      have h1 := hmap (approximant_succ_sub_mem E hg n i)
      rw [map_sub] at h1
      exact dvd_trans (pow_dvd_pow t (Nat.le_add_left n N)) (Ideal.mem_span_singleton.mp h1))
  refine ⟨L, fun m => ?_⟩
  have h2 := hmap (approximants_cauchy E hg m i (N + m) (Nat.le_add_left m N))
  rw [map_sub] at h2
  have h3 : y' (approximant E N g (N + m) i) - L ∈ Ideal.span {t ^ (N + m)} :=
    Ideal.mem_span_singleton.mpr (hL (N + m))
  have := sub_mem h3 h2
  rwa [sub_sub_sub_cancel_left] at this

end

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

def extendByZero {S : Type*} [CommRing S] {c R : ℕ} (J : Fin c ↪ Fin R) (w : Fin c → S) : Fin R → S :=
  fun l => ∑ j, if J j = l then w j else 0

variable {S : Type*} [CommRing S] {c R : ℕ} (J : Fin c ↪ Fin R) (w : Fin c → S)

theorem extendByZero_apply_embedding (j : Fin c) : extendByZero J w (J j) = w j := by
  simp [extendByZero, J.injective.eq_iff]

theorem extendByZero_apply_of_not_mem {l : Fin R} (hl : l ∉ Set.range J) : extendByZero J w l = 0 := by
  unfold extendByZero
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  exact fun h => hl (Set.mem_range.mpr ⟨j, h⟩)

theorem sum_extendByZero_mul (f : Fin R → S) : ∑ l, extendByZero J w l * f l = ∑ j, w j * f (J j) := by
  simp only [extendByZero, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem extendByZero_mem (I : Ideal S) (hw : ∀ j, w j ∈ I) (l : Fin R) : extendByZero J w l ∈ I := by
  unfold extendByZero
  refine Ideal.sum_mem _ fun j _ => ?_
  split_ifs
  · exact hw j
  · exact zero_mem _

theorem span_extendByZero_le : Ideal.span (Set.range (extendByZero J w)) ≤ Ideal.span (Set.range w) := by
  rw [Ideal.span_le]
  rintro _ ⟨l, rfl⟩
  exact extendByZero_mem J w _ (fun j => Ideal.subset_span (Set.mem_range_self j)) l

theorem exists_taylor_shift (E : EtaleCoordinateChart F A) {R : Type u} [CommRing R] [Algebra k R] (y : A →ₐ[k] R)
    (hR : IsAdicCompleteNonZeroDivisor R (y E.parameter)) (J : Fin E.codim ↪ Fin E.numCoords) (w : Fin E.codim → R) (hw : ∀ j, w j ∈ Ideal.span {y E.parameter}) :
    ∃ y' : A →ₐ[k] R, y' E.parameter = y E.parameter ∧ (∀ j, y' (E.coord (J j)) = y (E.coord (J j)) + w j) ∧
      (∀ i, i ∉ Set.range J → y' (E.coord i) = y (E.coord i)) ∧ (∀ a, y' a - y a ∈ Ideal.span {y E.parameter}) ∧
      ∀ a n, y' a - y a - ∑ j, w j * y (E.derivation (J j) a) ∈
        Ideal.span (Set.range w) ^ 2 ⊔ Ideal.span {y E.parameter ^ n} := by
  have hz : ∀ l, extendByZero J w l ∈ Ideal.span {y E.parameter} := extendByZero_mem J w _ hw
  obtain ⟨y', ⟨h1, h2, h3⟩, -⟩ := exists_unique_taylor_lift k A E.parameter E.numCoords E.coord E.derivation E.6 E.7 E.8
    R y (extendByZero J w) hR hz
  refine ⟨y', h1, fun j => ?_, fun i hi => ?_, fun a => (h3 a).1, fun a n => ?_⟩
  · rw [h2, extendByZero_apply_embedding]
  · rw [h2, extendByZero_apply_of_not_mem J w hi, add_zero]
  · have h := (h3 a).2 n
    rw [sum_extendByZero_mul J w (fun l => y (E.derivation l a))] at h
    exact sup_le_sup_right (Ideal.pow_right_mono (span_extendByZero_le J w) 2) _ h

theorem sub_mem_span_pow_of_taylor (E : EtaleCoordinateChart F A) {R : Type u} [CommRing R] (t : R) (J : Fin E.codim ↪ Fin E.numCoords) (y y' : A → R)
    (w : Fin E.codim → R) (p : ℕ) (hw : ∀ j, w j ∈ Ideal.span {t ^ p})
    (h : ∀ a, y' a - y a - ∑ j, w j * y (E.derivation (J j) a) ∈ Ideal.span (Set.range w) ^ 2 ⊔ Ideal.span {t ^ p})
    (a : A) : y' a - y a ∈ Ideal.span {t ^ p} := by
  have hspan : Ideal.span (Set.range w) ≤ Ideal.span {t ^ p} := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hw j
  have hle : Ideal.span (Set.range w) ^ 2 ⊔ Ideal.span {t ^ p} ≤ Ideal.span {t ^ p} :=
    sup_le ((Ideal.pow_le_self two_ne_zero).trans hspan) le_rfl
  have hsum : ∑ j, w j * y (E.derivation (J j) a) ∈ Ideal.span {t ^ p} :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hw j)
  have := add_mem (hle (h a)) hsum
  rwa [sub_add_cancel] at this

theorem algHom_eq_of_coordinates_eq (E : EtaleCoordinateChart F A) {R : Type u} [CommRing R] [Algebra k R] (t : R)
    (hH : IsHausdorff (Ideal.span {t}) R) (y' y'' : A →ₐ[k] R) (h1 : y' E.parameter = t) (h1' : y'' E.parameter = t)
    (h2 : ∀ i, y' (E.coord i) = y'' (E.coord i)) (h3 : ∀ a, y' a - y'' a ∈ Ideal.span {t}) : y' = y'' := by
  have hdvd : ∀ a n, t ^ n ∣ y' a - y'' a := by
    intro a n
    let J : Ideal R := Ideal.span {t ^ n}
    have hI : Ideal.span {t} ^ n ≤ J := by rw [Ideal.span_singleton_pow]
    have heq := algHom_eq_of_formallyUnramified (k := k) (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)
      (Fin.cons t (fun i => y' (E.coord i))) (by haveI := E.etale_coordinates; infer_instance) J (Ideal.span {t}) n hI
      ((Ideal.Quotient.mkₐ k J).comp y') ((Ideal.Quotient.mkₐ k J).comp y'')
      (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [h1]
        · simp)
      (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [h1']
        · simp [h2])
      (fun x => by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_sub]
        exact Ideal.mem_map_of_mem _ (h3 x))
    have := congrArg (fun φ => φ a) heq
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp this)
  ext a
  exact sub_eq_zero.mp (MatrixNewton.eq_zero_of_forall_pow_dvd hH _ (hdvd a))

end

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
