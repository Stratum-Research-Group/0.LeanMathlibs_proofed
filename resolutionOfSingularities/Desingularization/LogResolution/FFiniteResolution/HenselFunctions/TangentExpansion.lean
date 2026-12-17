import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CoeffCompletion
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.RestrictedPowerSeriesExpansion

section

variable {n e : ℕ} (d : Fin e →₀ ℕ)

abbrev TruncatedUnknown (n : ℕ) := Fin n × (Finset.Iic d)

noncomputable def expansionMonomial (R : Type*) [CommRing R] (k : Fin n →₀ ℕ) : MvPolynomial (Fin e) (MvPolynomial (TruncatedUnknown d n) R) :=
  ∏ i, (∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (X (i, t))) ^ (k i)

theorem map_map_expansionMonomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin n →₀ ℕ) :
    map (map f) (expansionMonomial d R k) = expansionMonomial d S k := by
  simp [expansionMonomial, map_prod, map_pow, map_sum, map_monomial, map_X]

noncomputable def expansionIntCoeff (k : Fin n →₀ ℕ) (d' : Fin e →₀ ℕ) (m : TruncatedUnknown d n →₀ ℕ) : ℤ := ((expansionMonomial d ℤ k).coeff d').coeff m

theorem coeff_coeff_expansionMonomial {R : Type*} [CommRing R] (k : Fin n →₀ ℕ) (d' : Fin e →₀ ℕ) (m : TruncatedUnknown d n →₀ ℕ) :
    ((expansionMonomial d R k).coeff d').coeff m = (expansionIntCoeff d k d' m : R) := by
  rw [← map_map_expansionMonomial d (Int.castRingHom R), coeff_map, coeff_map]; rfl

noncomputable def argumentExponent (m : TruncatedUnknown d n →₀ ℕ) : Fin n →₀ ℕ := m.mapDomain Prod.fst

variable {κ : Type u} [Field κ]

noncomputable def expansionCoeffSeries (φ : MvPowerSeries (Fin n) κ) (d' : Fin e →₀ ℕ) : MvPowerSeries (TruncatedUnknown d n) κ :=
  fun m => φ (argumentExponent d m) * (expansionIntCoeff d (argumentExponent d m) d' m : κ)

theorem expansionCoeffSeries_zero (φ : MvPowerSeries (Fin n) κ) (d' : Fin e →₀ ℕ) :
    expansionCoeffSeries d φ d' 0 = if d' = 0 then φ 0 else 0 := by
  classical
  simp only [expansionCoeffSeries, expansionIntCoeff, argumentExponent, Finsupp.mapDomain_zero, expansionMonomial, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
    Finset.prod_const_one]
  rw [coeff_one]
  by_cases h : d' = 0
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem coeff_sum_monomial_X_eq_dite {V R : Type*} [CommRing R] (v : V) (b : Fin e →₀ ℕ) :
    coeff b (∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (X (v, t) : MvPolynomial (V × Finset.Iic d) R)) =
      if hb : b ∈ Finset.Iic d then X (v, ⟨b, hb⟩) else 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with hb
  · rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp
    · intro t _ ht
      rw [if_neg]
      intro h; apply ht; exact Subtype.ext h
    · simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]; intro h; exact hb (h ▸ t.2)

theorem expansionMonomial_single (i : Fin n) (R : Type*) [CommRing R] :
    expansionMonomial d R (Finsupp.single i 1) = ∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (X (i, t)) := by
  classical
  rw [expansionMonomial, Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem expansionCoeffSeries_single (φ : MvPowerSeries (Fin n) κ) (d' : Fin e →₀ ℕ) (i : Fin n) (t : Finset.Iic d) :
    expansionCoeffSeries d φ d' (Finsupp.single (i, t) 1) = if (t : Fin e →₀ ℕ) = d' then φ (Finsupp.single i 1) else 0 := by
  classical
  have hp : argumentExponent d (Finsupp.single (i, t) 1) = Finsupp.single i 1 := by simp [argumentExponent, Finsupp.mapDomain_single]
  simp only [expansionCoeffSeries, hp, expansionIntCoeff, expansionMonomial_single, coeff_sum_monomial_X_eq_dite]
  by_cases h : (t : Fin e →₀ ℕ) = d'
  · have hb : d' ∈ Finset.Iic d := h ▸ t.2
    rw [dif_pos hb, if_pos h, coeff_X']
    have : (⟨d', hb⟩ : Finset.Iic d) = t := Subtype.ext h.symm
    simp [this]
  · rw [if_neg h]
    split_ifs with hb
    · rw [coeff_X']
      have : (⟨d', hb⟩ : Finset.Iic d) ≠ t := fun h' => h (by rw [← h'])
      rw [if_neg]
      · simp
      · intro h2
        have h3 := congrArg (fun x => x (i, t)) h2
        simp [Finsupp.single_apply, this] at h3
    · simp

end

section

variable {n e : ℕ} (d : Fin e →₀ ℕ)

def IsWeightedHomogeneousCoeffs (w : TruncatedUnknown d n → ℕ) (P : MvPolynomial (Fin e) (MvPolynomial (TruncatedUnknown d n) ℤ)) (a : ℕ) : Prop :=
  ∀ d', IsWeightedHomogeneous w (P.coeff d') a

variable {d}

theorem isWeightedHomogeneousCoeffs_mul {w : TruncatedUnknown d n → ℕ} {P Q : MvPolynomial (Fin e) (MvPolynomial (TruncatedUnknown d n) ℤ)} {a b : ℕ}
    (hP : IsWeightedHomogeneousCoeffs d w P a) (hQ : IsWeightedHomogeneousCoeffs d w Q b) : IsWeightedHomogeneousCoeffs d w (P * Q) (a + b) := by
  intro d'
  rw [coeff_mul]
  exact IsWeightedHomogeneous.sum _ _ _ fun q _ => (hP q.1).mul (hQ q.2)

theorem isWeightedHomogeneousCoeffs_one (w : TruncatedUnknown d n → ℕ) : IsWeightedHomogeneousCoeffs d w 1 0 := by
  classical
  intro d'
  rw [coeff_one]
  split_ifs
  · exact isWeightedHomogeneous_one ℤ w
  · exact isWeightedHomogeneous_zero ℤ w 0

theorem isWeightedHomogeneousCoeffs_pow {w : TruncatedUnknown d n → ℕ} {P : MvPolynomial (Fin e) (MvPolynomial (TruncatedUnknown d n) ℤ)} {a : ℕ}
    (hP : IsWeightedHomogeneousCoeffs d w P a) (k : ℕ) : IsWeightedHomogeneousCoeffs d w (P ^ k) (k * a) := by
  induction k with
  | zero => simpa using isWeightedHomogeneousCoeffs_one w
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact isWeightedHomogeneousCoeffs_mul ih hP

theorem isWeightedHomogeneousCoeffs_prod {w : TruncatedUnknown d n → ℕ} {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin e) (MvPolynomial (TruncatedUnknown d n) ℤ))
    (a : ι → ℕ) (h : ∀ i ∈ s, IsWeightedHomogeneousCoeffs d w (P i) (a i)) : IsWeightedHomogeneousCoeffs d w (∏ i ∈ s, P i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeightedHomogeneousCoeffs_one w
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact isWeightedHomogeneousCoeffs_mul (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def argumentWeight (i : Fin n) : TruncatedUnknown d n → ℕ := fun x => if x.1 = i then 1 else 0

theorem isWeightedHomogeneousCoeffs_sum_monomial_X (i i' : Fin n) :
    IsWeightedHomogeneousCoeffs d (argumentWeight i) (∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (X (i', t) : MvPolynomial (TruncatedUnknown d n) ℤ))
      (if i' = i then 1 else 0) := by
  intro d'
  rw [coeff_sum_monomial_X_eq_dite]
  by_cases hb : d' ∈ Finset.Iic d
  · rw [dif_pos hb]
    have := isWeightedHomogeneous_X ℤ (argumentWeight i) (i', (⟨d', hb⟩ : Finset.Iic d))
    simpa [argumentWeight] using this
  · rw [dif_neg hb]; exact isWeightedHomogeneous_zero ℤ _ _

theorem isWeightedHomogeneousCoeffs_expansionMonomial (i : Fin n) (k : Fin n →₀ ℕ) : IsWeightedHomogeneousCoeffs d (argumentWeight i) (expansionMonomial d ℤ k) (k i) := by
  classical
  have h := isWeightedHomogeneousCoeffs_prod (w := argumentWeight (d := d) i) Finset.univ
    (fun i' => (∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (X (i', t) : MvPolynomial (TruncatedUnknown d n) ℤ)) ^ (k i'))
    (fun i' => k i' * (if i' = i then 1 else 0)) fun i' _ => isWeightedHomogeneousCoeffs_pow (isWeightedHomogeneousCoeffs_sum_monomial_X i i') _
  have hs : ∑ i' : Fin n, k i' * (if i' = i then 1 else 0) = k i := by simp
  rw [hs] at h
  exact h

theorem weight_argumentWeight (i : Fin n) (m : TruncatedUnknown d n →₀ ℕ) : Finsupp.weight (argumentWeight i) m = argumentExponent d m i := by
  classical
  rw [Finsupp.weight_apply, argumentExponent, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun x _ => ?_
  simp only [argumentWeight, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem argumentExponent_eq_of_expansionIntCoeff_ne_zero (k : Fin n →₀ ℕ) (d' : Fin e →₀ ℕ) (m : TruncatedUnknown d n →₀ ℕ) (h : expansionIntCoeff d k d' m ≠ 0) : argumentExponent d m = k := by
  ext i
  rw [← weight_argumentWeight]
  exact isWeightedHomogeneousCoeffs_expansionMonomial i k d' h

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion

variable {A : Type u} [CommRing A] {e : ℕ} (I₀ : Ideal A) (d : Fin e →₀ ℕ)

noncomputable def expansionHom {V : Type*} : MvPolynomial V (MvPolynomial (Fin e) A) →+*
    MvPolynomial (Fin e) (MvPolynomial (V × Finset.Iic d) A) :=
  eval₂Hom (map C) (fun v => ∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (X (v, t)))

theorem coeffCompletion_eval₂_eq_expansionHom {V : Type*} (Q : MvPolynomial V (MvPolynomial (Fin e) A))
    (x : V → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) :
    ∀ d' ∈ Finset.Iic d, coeffCompletion I₀ (eval₂ (algebraMap (MvPolynomial (Fin e) A) _) x Q) d' =
      eval₂ (algebraMap A (AdicCompletion I₀ A)) (fun w => coeffCompletion I₀ (x w.1) w.2) ((expansionHom d Q).coeff d') := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c =>
    intro d' _
    rw [eval₂_C, expansionHom, eval₂Hom_C, coeff_map, eval₂_C]
    exact coeffCompletion_of I₀ c d'
  | add p q hp hq =>
    intro d' hd'
    rw [eval₂_add, coeffCompletion_add, hp d' hd', hq d' hd', map_add, MvPolynomial.coeff_add_apply, eval₂_add]
  | mul_X p v hp =>
    intro d' hd'
    rw [eval₂_mul, eval₂_X, coeffCompletion_mul, map_mul, coeff_mul, eval₂_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q.1 ∈ Finset.Iic d := by
      rw [Finset.mem_Iic] at hd' ⊢
      exact le_trans (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq; rw [← hq]; exact le_self_add) hd'
    have hq2 : q.2 ∈ Finset.Iic d := by
      rw [Finset.mem_Iic] at hd' ⊢
      exact le_trans (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq; rw [← hq]; exact le_add_self) hd'
    rw [eval₂_mul, hp q.1 hq1]
    congr 1
    simp only [expansionHom, eval₂Hom_X']
    rw [coeff_sum_monomial_X_eq_dite d v q.2, dif_pos hq2, eval₂_X]

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion

variable {n e : ℕ} (d : Fin e →₀ ℕ)

theorem argumentExponent_apply (m : TruncatedUnknown d n →₀ ℕ) (i : Fin n) : argumentExponent d m i = ∑ t : Finset.Iic d, m (i, t) := by
  classical
  rw [← weight_argumentWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [argumentWeight]
  · intro b _ hb; simp [argumentWeight, hb]
  · simp

theorem le_argumentExponent (m : TruncatedUnknown d n →₀ ℕ) (w : TruncatedUnknown d n) : m w ≤ argumentExponent d m w.1 := by
  rw [argumentExponent_apply]
  exact Finset.single_le_sum (f := fun t => m (w.1, t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w.2)

noncomputable def truncatedUnknownEquivFin (n : ℕ) : TruncatedUnknown d n ≃ Fin (Fintype.card (TruncatedUnknown d n)) := Fintype.equivFin _

noncomputable def mapDomainTruncatedUnknown (m' : Fin (Fintype.card (TruncatedUnknown d n)) →₀ ℕ) : TruncatedUnknown d n →₀ ℕ := m'.equivMapDomain (truncatedUnknownEquivFin d n).symm

theorem mapDomainTruncatedUnknown_apply (m' : Fin (Fintype.card (TruncatedUnknown d n)) →₀ ℕ) (w : TruncatedUnknown d n) : mapDomainTruncatedUnknown d m' w = m' (truncatedUnknownEquivFin d n w) := by
  simp [mapDomainTruncatedUnknown, Finsupp.equivMapDomain_apply]

theorem mapDomainTruncatedUnknown_injective : Function.Injective (mapDomainTruncatedUnknown d (n := n)) := by
  intro a b h
  ext j
  have := congrArg (fun f => f ((truncatedUnknownEquivFin d n).symm j)) h
  simpa [mapDomainTruncatedUnknown_apply] using this

theorem argumentExponent_le_exponentDegree (m' : Fin (Fintype.card (TruncatedUnknown d n)) →₀ ℕ) (i : Fin n) : argumentExponent d (mapDomainTruncatedUnknown d m') i ≤ AdicCompleteSolution.exponentDegree m' := by
  rw [argumentExponent_apply, AdicCompleteSolution.exponentDegree]
  have h1 : ∑ t : Finset.Iic d, mapDomainTruncatedUnknown d m' (i, t) ≤ ∑ w : TruncatedUnknown d n, mapDomainTruncatedUnknown d m' w := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun i' => ∑ t : Finset.Iic d, mapDomainTruncatedUnknown d m' (i', t)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : ∑ w : TruncatedUnknown d n, mapDomainTruncatedUnknown d m' w = ∑ j, m' j := by
    simp only [mapDomainTruncatedUnknown_apply]
    exact Equiv.sum_comp (truncatedUnknownEquivFin d n) (fun j => m' j)
  omega

variable {κ : Type u} [Field κ]

noncomputable def expansionCoeffSeriesReindexed (φ : MvPowerSeries (Fin n) κ) (d' : Fin e →₀ ℕ) : MvPowerSeries (Fin (Fintype.card (TruncatedUnknown d n))) κ :=
  fun m' => expansionCoeffSeries d φ d' (mapDomainTruncatedUnknown d m')

variable {A : Type u} [CommRing A] [Algebra κ A] (I₀ : Ideal A)

noncomputable def completionCoordinates (x : Fin n → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) :
    Fin (Fintype.card (TruncatedUnknown d n)) → AdicCompletion I₀ A :=
  fun j => coeffCompletion I₀ (x ((truncatedUnknownEquivFin d n).symm j).1) ((truncatedUnknownEquivFin d n).symm j).2

theorem expansionHom_prod_X_pow (k : Fin n →₀ ℕ) : expansionHom (A := A) d (∏ i, X i ^ k i) = expansionMonomial d A k := by
  simp [expansionHom, expansionMonomial, map_prod, map_pow]

theorem monomialEval_completionCoordinates (x : Fin n → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (m' : Fin (Fintype.card (TruncatedUnknown d n)) →₀ ℕ) :
    AdicCompleteSolution.monomialEval (completionCoordinates d I₀ x) m' = ∏ w : TruncatedUnknown d n, coeffCompletion I₀ (x w.1) w.2 ^ (mapDomainTruncatedUnknown d m' w) := by
  rw [AdicCompleteSolution.monomialEval]
  simp only [mapDomainTruncatedUnknown_apply, completionCoordinates]
  exact (Equiv.prod_comp (truncatedUnknownEquivFin d n) (fun j => coeffCompletion I₀ (x ((truncatedUnknownEquivFin d n).symm j).1) ((truncatedUnknownEquivFin d n).symm j).2 ^ m' j)).symm.trans
    (by simp)

theorem eval₂_coeff_expansionMonomial (x : Fin n → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (N : ℕ) (k : Fin n →₀ ℕ) (hk : k ∈ Finset.Iic (AdicCompleteSolution.constFinsupp N)) (d' : Fin e →₀ ℕ) :
    eval₂ (algebraMap A (AdicCompletion I₀ A)) (fun w => coeffCompletion I₀ (x w.1) w.2) ((expansionMonomial d A k).coeff d') =
      ∑ m' ∈ Finset.Iic (AdicCompleteSolution.constFinsupp N), (expansionIntCoeff d k d' (mapDomainTruncatedUnknown d m') : AdicCompletion I₀ A) * AdicCompleteSolution.monomialEval (completionCoordinates d I₀ x) m' := by
  classical
  rw [eval₂_eq']
  simp only [coeff_coeff_expansionMonomial, map_intCast, monomialEval_completionCoordinates]
  refine Eq.trans ?_ (Finset.sum_map (Finset.Iic (AdicCompleteSolution.constFinsupp N)) ⟨mapDomainTruncatedUnknown d, mapDomainTruncatedUnknown_injective d⟩
    (fun m => (expansionIntCoeff d k d' m : AdicCompletion I₀ A) * ∏ w : TruncatedUnknown d n, coeffCompletion I₀ (x w.1) w.2 ^ m w))
  refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
  · rw [mem_support_iff, coeff_coeff_expansionMonomial] at hm
    have hz : expansionIntCoeff d k d' m ≠ 0 := fun h => hm (by simp [h])
    have hp := argumentExponent_eq_of_expansionIntCoeff_ne_zero k d' m hz
    rw [Finset.mem_map]
    refine ⟨m.equivMapDomain (truncatedUnknownEquivFin d n), ?_, ?_⟩
    · rw [AdicCompleteSolution.mem_Iic_constFinsupp_iff]
      intro j
      rw [Finsupp.equivMapDomain_apply]
      have h1 := le_argumentExponent d m ((truncatedUnknownEquivFin d n).symm j)
      rw [hp] at h1
      exact h1.trans ((AdicCompleteSolution.mem_Iic_constFinsupp_iff N k).1 hk _)
    · ext w; simp [mapDomainTruncatedUnknown_apply, Finsupp.equivMapDomain_apply]
  · rw [mem_support_iff, not_not, coeff_coeff_expansionMonomial] at hm
    have : (expansionIntCoeff d k d' m : AdicCompletion I₀ A) = algebraMap A _ (expansionIntCoeff d k d' m : A) := (map_intCast _ _).symm
    rw [this, hm, map_zero, zero_mul]

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion

variable {n e : ℕ} (d : Fin e →₀ ℕ) {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I₀ : Ideal A)

theorem expansionHom_C (c : MvPolynomial (Fin e) A) :
    expansionHom (V := Fin n) d (C c) = map (C : A →+* MvPolynomial (TruncatedUnknown d n) A) c := by
  simp [expansionHom]

theorem coeffCompletion_seriesEval_eq
    [IsPrecomplete ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
      (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))]
    [IsAdicComplete (I₀.map (algebraMap A (AdicCompletion I₀ A))) (AdicCompletion I₀ A)]
    (φ : MvPowerSeries (Fin n) κ)
    (x : Fin n → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (hx : ∀ i, x i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
    (d' : Fin e →₀ ℕ) (hd' : d' ∈ Finset.Iic d) :
    coeffCompletion I₀ (AdicCompleteSolution.seriesEval ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
      (fun k => algebraMap (MvPolynomial (Fin e) A) _ (algebraMap κ (MvPolynomial (Fin e) A) (φ k))) x) d' =
    AdicCompleteSolution.seriesEval (I₀.map (algebraMap A (AdicCompletion I₀ A)))
      (fun m' => algebraMap A (AdicCompletion I₀ A) (algebraMap κ A (expansionCoeffSeriesReindexed d φ d' m'))) (completionCoordinates d I₀ x) := by
  classical
  have hxF : ∀ j, completionCoordinates d I₀ x j ∈ I₀.map (algebraMap A (AdicCompletion I₀ A)) :=
    fun j => coeffCompletion_mem_map I₀ I₀ _ (hx _) _
  apply AdicCompleteSolution.eq_of_forall_sub_mem_pow (I₀.map (algebraMap A (AdicCompletion I₀ A)))
  intro N
  set c := fun k : Fin n →₀ ℕ => algebraMap (MvPolynomial (Fin e) A)
    (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (algebraMap κ (MvPolynomial (Fin e) A) (φ k)) with hc
  set cψ := fun m' => algebraMap A (AdicCompletion I₀ A) (algebraMap κ A (expansionCoeffSeriesReindexed d φ d' m')) with hcψ
  set T := ∑ m' ∈ Finset.Iic (AdicCompleteSolution.constFinsupp N),
    (if argumentExponent d (mapDomainTruncatedUnknown d m') ∈ Finset.Iic (AdicCompleteSolution.constFinsupp N) then cψ m' * AdicCompleteSolution.monomialEval (completionCoordinates d I₀ x) m' else 0) with hT
  have h1 := coeffCompletion_boxPartialSum_sub_seriesEval_mem_pow I₀ c x hx N d'
  have h2 := AdicCompleteSolution.boxPartialSum_sub_seriesEval_mem_pow (I₀.map (algebraMap A (AdicCompletion I₀ A))) cψ (completionCoordinates d I₀ x) hxF N
  have hA : coeffCompletion I₀ (AdicCompleteSolution.boxPartialSum c x N) d' = T := by
    have hq : AdicCompleteSolution.boxPartialSum c x N = eval₂ (algebraMap (MvPolynomial (Fin e) A) _) x
        (∑ k ∈ Finset.Iic (AdicCompleteSolution.constFinsupp N), C (algebraMap κ (MvPolynomial (Fin e) A) (φ k)) * ∏ i, X i ^ k i) := by
      simp [AdicCompleteSolution.boxPartialSum, AdicCompleteSolution.monomialEval, hc]
    rw [hq, coeffCompletion_eval₂_eq_expansionHom I₀ d _ x d' hd', map_sum, coeff_sum, eval₂_sum]
    simp only [map_mul, expansionHom_prod_X_pow, expansionHom_C, MvPolynomial.algebraMap_apply, map_C, coeff_C_mul, eval₂_mul, eval₂_C]
    rw [Finset.sum_congr rfl fun k hk => by rw [eval₂_coeff_expansionMonomial d I₀ x N k hk d', Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hp
    · rw [Finset.sum_eq_single_of_mem (argumentExponent d (mapDomainTruncatedUnknown d m')) hp]
      · simp only [hcψ, expansionCoeffSeriesReindexed, expansionCoeffSeries, map_mul, map_intCast]
        ring
      · intro k _ hk
        have : expansionIntCoeff d k d' (mapDomainTruncatedUnknown d m') = 0 := by
          by_contra h; exact hk (argumentExponent_eq_of_expansionIntCoeff_ne_zero k d' _ h).symm
        simp [this]
    · refine Finset.sum_eq_zero fun k hk => ?_
      have : expansionIntCoeff d k d' (mapDomainTruncatedUnknown d m') = 0 := by
        by_contra h; exact hp ((argumentExponent_eq_of_expansionIntCoeff_ne_zero k d' _ h) ▸ hk)
      simp [this]
  have hB : AdicCompleteSolution.boxPartialSum cψ (completionCoordinates d I₀ x) N - T ∈ (I₀.map (algebraMap A (AdicCompletion I₀ A))) ^ N := by
    rw [AdicCompleteSolution.boxPartialSum, hT, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun m' _ => ?_
    split_ifs with hp
    · simp
    · rw [sub_zero]
      apply Ideal.mul_mem_left
      obtain ⟨i, hi⟩ : ∃ i, N < argumentExponent d (mapDomainTruncatedUnknown d m') i := by
        by_contra h; simp only [not_exists, not_lt] at h; exact hp ((AdicCompleteSolution.mem_Iic_constFinsupp_iff N _).2 h)
      exact Ideal.pow_le_pow_right (by have := argumentExponent_le_exponentDegree d m' i; omega)
        (AdicCompleteSolution.monomialEval_mem_pow_exponentDegree (I₀.map (algebraMap A (AdicCompletion I₀ A))) _ hxF m')
  have e : coeffCompletion I₀ (AdicCompleteSolution.seriesEval ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) c x) d' - AdicCompleteSolution.seriesEval (I₀.map (algebraMap A (AdicCompletion I₀ A))) cψ (completionCoordinates d I₀ x) =
      -(coeffCompletion I₀ (AdicCompleteSolution.boxPartialSum c x N) d' - coeffCompletion I₀ (AdicCompleteSolution.seriesEval ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map
      (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) c x) d')
      + (coeffCompletion I₀ (AdicCompleteSolution.boxPartialSum c x N) d' - T) - (AdicCompleteSolution.boxPartialSum cψ (completionCoordinates d I₀ x) N - T)
      + (AdicCompleteSolution.boxPartialSum cψ (completionCoordinates d I₀ x) N - AdicCompleteSolution.seriesEval (I₀.map (algebraMap A (AdicCompletion I₀ A))) cψ (completionCoordinates d I₀ x)) := by ring
  rw [e, hA, sub_self, add_zero]
  rw [hA] at h1
  exact add_mem (sub_mem (neg_mem h1) hB) h2

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {e : ℕ} (d : Fin e →₀ ℕ) {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I₀ : Ideal A)
  (P : HenselianFunctions.ImplicitPresentation κ (I₀.map (C : A →+* MvPolynomial (Fin e) A)))

abbrev TruncatedUnknownIndex := Fin P.m × Finset.Iic d
abbrev TruncatedSeriesIndex := Fin P.r × Finset.Iic d

noncomputable abbrev truncatedArity : TruncatedSeriesIndex d I₀ P → ℕ := fun q => Fintype.card (TruncatedUnknown d (P.n q.1))

noncomputable def truncatedArg : ∀ q : TruncatedSeriesIndex d I₀ P, Fin (truncatedArity d I₀ P q) → TruncatedUnknownIndex d I₀ P := fun q j =>
  (P.arg q.1 ((truncatedUnknownEquivFin d (P.n q.1)).symm j).1, ((truncatedUnknownEquivFin d (P.n q.1)).symm j).2)

noncomputable def truncatedSeries : ∀ q : TruncatedSeriesIndex d I₀ P, MvPowerSeries (Fin (truncatedArity d I₀ P q)) κ := fun q => expansionCoeffSeriesReindexed d (P.φ q.1) q.2

noncomputable def truncatedSystemEquation (Q : MvPolynomial (Fin P.m ⊕ Fin P.r) (MvPolynomial (Fin e) A)) (d' : Fin e →₀ ℕ) :
    MvPolynomial (TruncatedUnknownIndex d I₀ P ⊕ TruncatedSeriesIndex d I₀ P) A :=
  rename (Equiv.sumProdDistrib (Fin P.m) (Fin P.r) (Finset.Iic d)) ((expansionHom d Q).coeff d')

variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem extendToCompletion_coeffCompletion_eval₂ (hfg : I₀.FG) (Y : Fin P.m → AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))
    (hY : ∀ a, Y a - (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (P.y₀ a) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)).map (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
    (π : A →+* F) (hπ : IsAdmissible I₀ π) (Q : MvPolynomial (Fin P.m ⊕ Fin P.r) (MvPolynomial (Fin e) A))
    (d' : Fin e →₀ ℕ) (hd' : d' ∈ Finset.Iic d) :
    ExtensionToCompletion.extendToCompletion I₀ π hπ hfg (coeffCompletion I₀ (eval₂ (algebraMap (MvPolynomial (Fin e) A) _) (completionValues I₀ hfg P Y) Q) d') =
      eval₂ π (valuesWithPlaceholders (truncatedArity d I₀ P) (truncatedArg d I₀ P) (truncatedSeries d I₀ P) π
        (fun q => ExtensionToCompletion.extendToCompletion I₀ π hπ hfg (coeffCompletion I₀ (Y q.1) q.2))) (truncatedSystemEquation d I₀ P Q d') := by
  classical
  have : IsAdicComplete ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)))) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) :=
    AdicCompletion.isAdicComplete_self _ (hfg.map _)
  have : IsAdicComplete (I₀.map (algebraMap A (AdicCompletion I₀ A))) (AdicCompletion I₀ A) :=
    AdicCompletion.isAdicComplete_self _ hfg
  set π' := ExtensionToCompletion.extendToCompletion I₀ π hπ hfg
  have hext := ExtensionToCompletion.isCompletionExtension_extendToCompletion I₀ π hπ hfg
  obtain ⟨θ, h0, h1, hb⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ (hfg.map _) π' hext.2
  have hcomp : π'.comp (algebraMap A (AdicCompletion I₀ A)) = π := hext.1
  rw [coeffCompletion_eval₂_eq_expansionHom I₀ d Q _ d' hd', eval₂_comp_left, hcomp, truncatedSystemEquation, eval₂_rename]
  congr 1
  funext w
  obtain ⟨v | l, t⟩ := w
  · rfl
  · have hyJ : ∀ i, Y (P.arg l i) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)).map (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) := fun i => by
      have h1 := hY (P.arg l i)
      have h2 := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))) (P.harg l i)
      have := add_mem h1 h2
      rwa [sub_add_cancel] at this
    show π' (coeffCompletion I₀ (AdicCompleteSolution.seriesEval ((I₀.map (C : A →+* MvPolynomial (Fin e) A)).map (algebraMap (MvPolynomial (Fin e) A) (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A))))
      (fun k => algebraMap (MvPolynomial (Fin e) A) _ (algebraMap κ (MvPolynomial (Fin e) A) (P.φ l k))) (fun i => Y (P.arg l i))) t) = _
    have := coeffCompletion_seriesEval_eq d I₀ (P.φ l) (fun i => Y (P.arg l i)) hyJ t t.2
    rw [this, AdicCompleteSolution.map_seriesEval_eq_tsum _ _ (completionCoordinates d I₀ fun i => Y (P.arg l i)) (fun j => coeffCompletion_mem_map I₀ I₀ _ (hyJ _) _) π' θ h0 h1 hb]
    simp only [Function.comp_apply, Equiv.sumProdDistrib_apply_right, valuesWithPlaceholders, Sum.elim_inr]
    refine tsum_congr fun m => ?_
    congr 1
    · exact RingHom.congr_fun hcomp _

end

section

variable {e : ℕ} (d : Fin e →₀ ℕ) {A : Type u} [CommRing A]

theorem coeff_eval₂_eq_eval₂_coeff_expansionHom {V : Type*} {B : Type*} [CommRing B] [Algebra A B] (Q : MvPolynomial V (MvPolynomial (Fin e) A))
    (x : V → MvPolynomial (Fin e) B) :
    ∀ d' ∈ Finset.Iic d, (eval₂ (map (algebraMap A B)) x Q).coeff d' =
      eval₂ (algebraMap A B) (fun w => (x w.1).coeff w.2) ((expansionHom d Q).coeff d') := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c =>
    intro d' _
    rw [eval₂_C, expansionHom, eval₂Hom_C, coeff_map, coeff_map, eval₂_C]
  | add p q hp hq =>
    intro d' hd'
    rw [eval₂_add, MvPolynomial.coeff_add_apply, hp d' hd', hq d' hd', map_add, MvPolynomial.coeff_add_apply, eval₂_add]
  | mul_X p v hp =>
    intro d' hd'
    rw [eval₂_mul, eval₂_X, coeff_mul, map_mul, coeff_mul, eval₂_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : q.1 ∈ Finset.Iic d := by
      rw [Finset.mem_Iic] at hd' ⊢
      exact le_trans (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq; rw [← hq]; exact le_self_add) hd'
    have hq2 : q.2 ∈ Finset.Iic d := by
      rw [Finset.mem_Iic] at hd' ⊢
      exact le_trans (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq; rw [← hq]; exact le_add_self) hd'
    rw [eval₂_mul, hp q.1 hq1]
    congr 1
    simp only [expansionHom, eval₂Hom_X']
    rw [coeff_sum_monomial_X_eq_dite d v q.2, dif_pos hq2, eval₂_X]

theorem coeff_aeval_eq_aeval_coeff_expansionHom {V : Type*} (Q : MvPolynomial V (MvPolynomial (Fin e) A)) (x : V → MvPolynomial (Fin e) A)
    (d' : Fin e →₀ ℕ) (hd' : d' ∈ Finset.Iic d) :
    (aeval x Q).coeff d' = aeval (fun w => (x w.1).coeff w.2) ((expansionHom d Q).coeff d') := by
  have h := coeff_eval₂_eq_eval₂_coeff_expansionHom d (B := A) Q x d' hd'
  have hm : (map (RingHom.id A) : MvPolynomial (Fin e) A →+* MvPolynomial (Fin e) A) = RingHom.id _ :=
    RingHom.ext map_id
  rw [Algebra.algebraMap_self, hm] at h
  rw [aeval_def, aeval_def, Algebra.algebraMap_self, Algebra.algebraMap_self]
  exact h

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {e : ℕ} (d : Fin e →₀ ℕ) {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I₀ : Ideal A)
  (P : HenselianFunctions.ImplicitPresentation κ (I₀.map (C : A →+* MvPolynomial (Fin e) A)))

noncomputable def truncatedResiduePoint : TruncatedUnknownIndex d I₀ P ⊕ TruncatedSeriesIndex d I₀ P → A :=
  Sum.elim (fun q => (P.y₀ q.1).coeff q.2) fun q => algebraMap κ A (truncatedSeries d I₀ P q 0)

theorem truncatedResiduePoint_comp_sumProdDistrib : truncatedResiduePoint d I₀ P ∘ (Equiv.sumProdDistrib (Fin P.m) (Fin P.r) (Finset.Iic d)) =
    fun w => ((Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0)) w.1).coeff w.2 := by
  classical
  funext w
  obtain ⟨a | l, t⟩ := w
  · rfl
  · simp only [Function.comp_apply, Equiv.sumProdDistrib_apply_right, truncatedResiduePoint, Sum.elim_inr, truncatedSeries, expansionCoeffSeriesReindexed]
    simp only [mapDomainTruncatedUnknown, Finsupp.equivMapDomain_zero]
    rw [expansionCoeffSeries_zero, MvPolynomial.algebraMap_apply, coeff_C]
    by_cases ht : (t : Fin e →₀ ℕ) = 0
    · rw [if_pos ht, if_pos ht.symm]
    · rw [if_neg ht, if_neg (Ne.symm ht), map_zero]

theorem aeval_truncatedResiduePoint_truncatedSystemEquation (Q : MvPolynomial (Fin P.m ⊕ Fin P.r) (MvPolynomial (Fin e) A)) (d' : Fin e →₀ ℕ)
    (hd' : d' ∈ Finset.Iic d) :
    aeval (truncatedResiduePoint d I₀ P) (truncatedSystemEquation d I₀ P Q d') =
      (aeval (Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0)) Q).coeff d' := by
  rw [truncatedSystemEquation, aeval_rename, truncatedResiduePoint_comp_sumProdDistrib, coeff_aeval_eq_aeval_coeff_expansionHom d Q _ d' hd']

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {e : ℕ} (d : Fin e →₀ ℕ) {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I₀ : Ideal A)
  (P : HenselianFunctions.ImplicitPresentation κ (I₀.map (C : A →+* MvPolynomial (Fin e) A)))

noncomputable def dualNumberPolynomialHom : DualNumber (MvPolynomial (Fin e) A) →+* MvPolynomial (Fin e) (DualNumber A) where
  toFun z := MvPolynomial.map (algebraMap A (DualNumber A)) z.fst + C DualNumber.eps * MvPolynomial.map (algebraMap A (DualNumber A)) z.snd
  map_one' := by simp
  map_mul' z w := by
    have hε : (C DualNumber.eps * C DualNumber.eps : MvPolynomial (Fin e) (DualNumber A)) = 0 := by
      rw [← C_mul, DualNumber.eps_mul_eps, C_0]
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, map_mul,
      map_add]
    linear_combination (-(MvPolynomial.map (algebraMap A (DualNumber A)) z.snd * MvPolynomial.map (algebraMap A (DualNumber A)) w.snd)) * hε
  map_zero' := by simp
  map_add' z w := by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]; ring

theorem dualNumberPolynomialHom_comp_algebraMap : (dualNumberPolynomialHom (e := e) (A := A)).comp (algebraMap (MvPolynomial (Fin e) A) (DualNumber (MvPolynomial (Fin e) A))) =
    MvPolynomial.map (algebraMap A (DualNumber A)) := by
  refine RingHom.ext fun p => ?_
  show MvPolynomial.map (algebraMap A (DualNumber A)) (TrivSqZeroExt.inl p : DualNumber (MvPolynomial (Fin e) A)).fst +
    C DualNumber.eps * MvPolynomial.map (algebraMap A (DualNumber A)) (TrivSqZeroExt.inl p : DualNumber (MvPolynomial (Fin e) A)).snd = _
  simp

theorem coeff_dualNumberPolynomialHom (z : DualNumber (MvPolynomial (Fin e) A)) (t : Fin e →₀ ℕ) :
    (dualNumberPolynomialHom z).coeff t = TrivSqZeroExt.inl (z.fst.coeff t) + TrivSqZeroExt.inr (z.snd.coeff t) := by
  show (MvPolynomial.map (algebraMap A (DualNumber A)) z.fst + C DualNumber.eps * MvPolynomial.map (algebraMap A (DualNumber A)) z.snd).coeff t = _
  rw [MvPolynomial.coeff_add_apply, coeff_C_mul, coeff_map, coeff_map, TrivSqZeroExt.algebraMap_eq_inl]
  congr 1
  rw [DualNumber.eps, TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul, one_mul]

noncomputable def tangentExpansion (v : TruncatedUnknownIndex d I₀ P → A) : Fin P.m ⊕ Fin P.r → MvPolynomial (Fin e) A :=
  Sum.elim (fun a => ∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (v (a, t)))
    (fun l => ∑ i, algebraMap κ (MvPolynomial (Fin e) A) (P.φ l (Finsupp.single i 1)) *
      ∑ t : Finset.Iic d, monomial (t : Fin e →₀ ℕ) (v (P.arg l i, t)))

theorem coeff_sum_monomial_of_mem (g : Finset.Iic d → A) (t : Finset.Iic d) :
    coeff (t : Fin e →₀ ℕ) (∑ t' : Finset.Iic d, monomial (t' : Fin e →₀ ℕ) (g t')) = g t := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht; rw [if_neg]; intro h; exact ht (Subtype.ext h)
  · simp

noncomputable def truncatedLinearPart (v : TruncatedUnknownIndex d I₀ P → A) : TruncatedSeriesIndex d I₀ P → A := fun q =>
  ∑ i, algebraMap κ A (truncatedSeries d I₀ P q (Finsupp.single i 1)) * v (truncatedArg d I₀ P q i)

theorem coeff_tangentExpansion_eq_sum_elim (v : TruncatedUnknownIndex d I₀ P → A) (w : (Fin P.m ⊕ Fin P.r) × Finset.Iic d) :
    (tangentExpansion d I₀ P v w.1).coeff w.2 = Sum.elim v (truncatedLinearPart d I₀ P v) (Equiv.sumProdDistrib _ _ _ w) := by
  classical
  obtain ⟨a | l, t⟩ := w
  · simp only [tangentExpansion, Sum.elim_inl, Equiv.sumProdDistrib_apply_left]
    exact coeff_sum_monomial_of_mem d _ t
  · simp only [tangentExpansion, Sum.elim_inr, Equiv.sumProdDistrib_apply_right, truncatedLinearPart, truncatedSeries, expansionCoeffSeriesReindexed, truncatedArg]
    rw [coeff_sum]
    simp only [MvPolynomial.algebraMap_apply, coeff_C_mul, coeff_sum_monomial_of_mem]
    have hs : ∀ j : Fin (truncatedArity d I₀ P (l, t)), mapDomainTruncatedUnknown d (Finsupp.single j 1) = Finsupp.single ((truncatedUnknownEquivFin d (P.n l)).symm j) 1 := by
      intro j; simp [mapDomainTruncatedUnknown, Finsupp.equivMapDomain_single]
    simp only [hs]
    rw [← Equiv.sum_comp (truncatedUnknownEquivFin d (P.n l)).symm.symm]
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single t]
    · rw [expansionCoeffSeries_single, if_pos rfl]
    · intro t' _ ht
      rw [expansionCoeffSeries_single, if_neg (fun h => ht (Subtype.ext h)), map_zero, zero_mul]
    · simp

theorem differentialAt_truncatedSystemEquation (v : TruncatedUnknownIndex d I₀ P → A) (j : Fin P.m) (d' : Fin e →₀ ℕ) (hd' : d' ∈ Finset.Iic d) :
    differentialAt (Sum.elim (fun q => (P.y₀ q.1).coeff q.2) fun l => algebraMap κ A (truncatedSeries d I₀ P l 0)) (truncatedSystemEquation d I₀ P (P.G j) d')
      (Sum.elim v (truncatedLinearPart d I₀ P v)) =
    (differentialAt (Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0)) (P.G j) (tangentExpansion d I₀ P v)).coeff d' := by
  classical
  have h1 := eval₂_inl_add_inr_eq_differentialAt (Sum.elim (fun q : TruncatedUnknownIndex d I₀ P => (P.y₀ q.1).coeff q.2) fun l : TruncatedSeriesIndex d I₀ P => algebraMap κ A (truncatedSeries d I₀ P l 0))
    (Sum.elim v (truncatedLinearPart d I₀ P v)) (truncatedSystemEquation d I₀ P (P.G j) d')
  have h2 := eval₂_inl_add_inr_eq_differentialAt (Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0)) (tangentExpansion d I₀ P v) (P.G j)
  have h3 := congrArg (dualNumberPolynomialHom (e := e) (A := A)) h2
  rw [eval₂_comp_left, dualNumberPolynomialHom_comp_algebraMap] at h3
  have h4 := congrArg (fun p => p.coeff d') h3
  rw [coeff_eval₂_eq_eval₂_coeff_expansionHom d (B := DualNumber A) (P.G j) _ d' hd', coeff_dualNumberPolynomialHom] at h4
  rw [truncatedSystemEquation, eval₂_rename] at h1
  have h5 : ((fun x => (TrivSqZeroExt.inl ((Sum.elim (fun q : TruncatedUnknownIndex d I₀ P => (P.y₀ q.1).coeff q.2) fun l : TruncatedSeriesIndex d I₀ P => algebraMap κ A (truncatedSeries d I₀ P l 0)) x) +
      TrivSqZeroExt.inr (Sum.elim v (truncatedLinearPart d I₀ P v) x) : DualNumber A)) ∘
        (Equiv.sumProdDistrib (Fin P.m) (Fin P.r) (Finset.Iic d))) =
      fun w => (((dualNumberPolynomialHom (e := e) (A := A)) ∘ (fun x => (TrivSqZeroExt.inl ((Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0)) x) +
        TrivSqZeroExt.inr (tangentExpansion d I₀ P v x) : DualNumber (MvPolynomial (Fin e) A)))) w.1).coeff w.2 := by
    funext w
    simp only [Function.comp_apply, coeff_dualNumberPolynomialHom, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [coeff_tangentExpansion_eq_sum_elim]
    congr 2
    exact (congrFun (truncatedResiduePoint_comp_sumProdDistrib d I₀ P) w)
  rw [h5, h4] at h1
  have h6 := congrArg TrivSqZeroExt.snd h1
  rw [truncatedSystemEquation]
  simpa using h6.symm

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {e : ℕ} (d : Fin e →₀ ℕ) {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I₀ : Ideal A)
  (P : HenselianFunctions.ImplicitPresentation κ (I₀.map (C : A →+* MvPolynomial (Fin e) A)))

noncomputable def tangentDirectionDegreeZero (w : Fin P.m → A) : Fin P.m ⊕ Fin P.r → A :=
  Sum.elim w fun l => ∑ i, algebraMap κ A (P.φ l (Finsupp.single i 1)) * w (P.arg l i)

theorem coeff_sum_monomial_of_not_mem (g : Finset.Iic d → A) (q : Fin e →₀ ℕ) (hq : q ∉ Finset.Iic d) :
    coeff q (∑ t' : Finset.Iic d, monomial (t' : Fin e →₀ ℕ) (g t')) = 0 := by
  classical
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [coeff_monomial, if_neg]; intro h; exact hq (h ▸ t.2)

theorem coeff_tangentExpansion_of_mem (v : TruncatedUnknownIndex d I₀ P → A) (x : Fin P.m ⊕ Fin P.r) (q : Finset.Iic d) :
    (tangentExpansion d I₀ P v x).coeff q = tangentDirectionDegreeZero I₀ P (fun a => v (a, q)) x := by
  rcases x with a | l
  · exact coeff_sum_monomial_of_mem d _ q
  · simp only [tangentExpansion, tangentDirectionDegreeZero, Sum.elim_inr]
    rw [coeff_sum]
    simp only [MvPolynomial.algebraMap_apply, coeff_C_mul, coeff_sum_monomial_of_mem]

theorem coeff_tangentExpansion_of_not_mem (v : TruncatedUnknownIndex d I₀ P → A) (x : Fin P.m ⊕ Fin P.r) (q : Fin e →₀ ℕ) (hq : q ∉ Finset.Iic d) :
    (tangentExpansion d I₀ P v x).coeff q = 0 := by
  rcases x with a | l
  · exact coeff_sum_monomial_of_not_mem d _ q hq
  · simp only [tangentExpansion, Sum.elim_inr]
    rw [coeff_sum]
    simp only [MvPolynomial.algebraMap_apply, coeff_C_mul, coeff_sum_monomial_of_not_mem d _ q hq, mul_zero,
      Finset.sum_const_zero]

theorem sum_lt_sum_of_le_of_ne {q k : Fin e →₀ ℕ} (hle : q ≤ k) (hne : q ≠ k) : ∑ i, q i < ∑ i, k i := by
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ k i := by
    by_contra h; simp only [not_exists, not_not] at h; exact hne (Finsupp.ext h)
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hi⟩

theorem exists_tangent_truncatedSystemEquation_sub_mem_ideal (t : TruncatedUnknownIndex d I₀ P → A) : ∃ v : TruncatedUnknownIndex d I₀ P → A, ∀ j,
    differentialAt (Sum.elim (fun q => (P.y₀ q.1).coeff q.2) fun l => algebraMap κ A (truncatedSeries d I₀ P l 0)) (truncatedSystemEquation d I₀ P (P.G j.1) j.2)
      (Sum.elim v fun l => ∑ i, algebraMap κ A (truncatedSeries d I₀ P l (Finsupp.single i 1)) * v (truncatedArg d I₀ P l i)) - t j ∈ I₀ := by
  classical
  set x₀ : Fin P.m ⊕ Fin P.r → MvPolynomial (Fin e) A := Sum.elim P.y₀ fun l => algebraMap κ (MvPolynomial (Fin e) A) (P.φ l 0)
  set L : (Finset.Iic d → Fin P.m → A) → Finset.Iic d → Fin P.m → A := fun vv k j =>
    (differentialAt x₀ (P.G j) (tangentExpansion d I₀ P (fun q => vv q.2 q.1))).coeff k
  set D : (Fin P.m → A) → Fin P.m → A := fun w j =>
    ∑ x, (aeval x₀ (pderiv x (P.G j))).coeff 0 * tangentDirectionDegreeZero I₀ P w x
  have hexp : ∀ vv k j, L vv k j = ∑ x, ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal (k : Fin e →₀ ℕ),
      (aeval x₀ (pderiv x (P.G j))).coeff pq.1 * (tangentExpansion d I₀ P (fun q => vv q.2 q.1) x).coeff pq.2 := by
    intro vv k j
    simp only [L, differentialAt, coeff_sum, coeff_mul]
  have hsplit : ∀ vv k j, L vv k j - D (vv k) j = ∑ x, ∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (k : Fin e →₀ ℕ)).erase (0, k),
      (aeval x₀ (pderiv x (P.G j))).coeff pq.1 * (tangentExpansion d I₀ P (fun q => vv q.2 q.1) x).coeff pq.2 := by
    intro vv k j
    rw [hexp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmem : ((0 : Fin e →₀ ℕ), (k : Fin e →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal (k : Fin e →₀ ℕ) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
    rw [← Finset.add_sum_erase _ _ hmem]
    have : (tangentExpansion d I₀ P (fun q => vv q.2 q.1) x).coeff (k : Fin e →₀ ℕ) = tangentDirectionDegreeZero I₀ P (vv k) x := coeff_tangentExpansion_of_mem d I₀ P _ x k
    simp only [this]
    ring
  have hL : ∀ (v v' : Finset.Iic d → Fin P.m → A) (k : Finset.Iic d),
      (∀ k' : Finset.Iic d, (∑ i, (k' : Fin e →₀ ℕ) i) < (∑ i, (k : Fin e →₀ ℕ) i) → v k' = v' k') →
      ∀ j, L v k j - D (v k) j = L v' k j - D (v' k) j := by
    intro v v' k hv j
    rw [hsplit, hsplit]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun pq hpq => ?_
    obtain ⟨hne, hpq⟩ := Finset.mem_erase.1 hpq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
    congr 1
    by_cases hq : pq.2 ∈ Finset.Iic d
    · rw [coeff_tangentExpansion_of_mem d I₀ P _ x ⟨pq.2, hq⟩, coeff_tangentExpansion_of_mem d I₀ P _ x ⟨pq.2, hq⟩]
      have hle : pq.2 ≤ (k : Fin e →₀ ℕ) := by rw [← hpq]; exact le_add_self
      have hne2 : pq.2 ≠ (k : Fin e →₀ ℕ) := by
        intro h; apply hne
        have h1 : pq.1 = 0 := by
          have : pq.1 + pq.2 = 0 + pq.2 := by rw [hpq, h, zero_add]
          exact add_right_cancel this
        exact Prod.ext h1 h
      have := hv ⟨pq.2, hq⟩ (sum_lt_sum_of_le_of_ne hle hne2)
      show tangentDirectionDegreeZero I₀ P (v ⟨pq.2, hq⟩) x = tangentDirectionDegreeZero I₀ P (v' ⟨pq.2, hq⟩) x
      rw [this]
    · rw [coeff_tangentExpansion_of_not_mem d I₀ P _ x _ hq, coeff_tangentExpansion_of_not_mem d I₀ P _ x _ hq]
  have hD : ∀ t : Fin P.m → A, ∃ w, ∀ j, D w j - t j ∈ I₀ := by
    intro t
    obtain ⟨u, hu⟩ := P.hJ
    set Mat := Matrix.of fun (j a : Fin P.m) =>
      aeval x₀ (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval x₀ (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ (MvPolynomial (Fin e) A) (P.φ l (Finsupp.single i 1)) else 0
    have h0 : constantCoeff u * ((constantCoeff : MvPolynomial (Fin e) A →+* A).mapMatrix Mat).det - 1 ∈ I₀ := by
      have := mem_map_C_iff.1 hu 0
      rw [← RingHom.map_det]
      have e2 : constantCoeff u * constantCoeff Mat.det - 1 = constantCoeff (u * Mat.det - 1) := by
        rw [map_sub, map_mul, map_one]
      rw [e2]
      exact this
    obtain ⟨w, hw⟩ := exists_mulVec_sub_mem_of_isUnit_det_mod I₀ _ ⟨_, h0⟩ t
    refine ⟨w, fun j => ?_⟩
    convert hw j using 2
    simp only [D, tangentDirectionDegreeZero, Matrix.mulVec, dotProduct, Mat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      map_add, map_sum, map_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_mul, Finset.sum_add_distrib,
      MvPolynomial.algebraMap_apply, apply_ite constantCoeff, constantCoeff_C, map_zero]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← mul_assoc]
    rfl
  obtain ⟨vv, hvv⟩ := CoeffCompletion.exists_triangular_sub_mem_of_diagonal I₀ (fun k : Finset.Iic d => ∑ i, (k : Fin e →₀ ℕ) i) L D hD hL
    (fun k j => t (j, k))
  refine ⟨fun q => vv q.2 q.1, fun j => ?_⟩
  have h := hvv j.2 j.1
  simp only [L] at h
  rw [← differentialAt_truncatedSystemEquation d I₀ P _ j.1 j.2 j.2.2] at h
  exact h

end

section

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CoeffCompletion Desingularization.LogResolution.ThickLocalUniformization.GenericMatrixDifferential

variable {e : ℕ} (d : Fin e →₀ ℕ) {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] (I₀ : Ideal A)
  (P : HenselianFunctions.ImplicitPresentation κ (I₀.map (C : A →+* MvPolynomial (Fin e) A)))

theorem exists_tangent_truncatedSystemEquation_sub_mem (t : TruncatedUnknownIndex d I₀ P → A) : ∃ v : TruncatedUnknownIndex d I₀ P → A, ∀ j,
    differentialAt (Sum.elim (fun q => (P.y₀ q.1).coeff q.2) fun l => algebraMap κ A (truncatedSeries d I₀ P l 0)) (truncatedSystemEquation d I₀ P (P.G j.1) j.2)
      (Sum.elim v fun l => ∑ i, algebraMap κ A (truncatedSeries d I₀ P l (Finsupp.single i 1)) * v (truncatedArg d I₀ P l i)) - t j ∈ I₀ :=
  exists_tangent_truncatedSystemEquation_sub_mem_ideal d I₀ P t

end

theorem hasRestrictedPowerSeriesExpansion (κ : Type u) [Field κ] : HenselianFunctions.HasRestrictedPowerSeriesExpansion κ := by
  classical
  intro A _ _ I F _ _ _ e f b₀ hf
  obtain ⟨I₀, hfg₀, P, z, Y, hI, hres, hY, hGY, -, hc⟩ := CoeffCompletion.exists_tateExpansion_eq_extendToCompletion (κ := κ) (F := F) A I e f b₀ hf
  have hadm : ∀ π : A →+* F, IsAdmissible I π → IsAdmissible I₀ π := fun π h => ⟨h.1, fun a ha => h.2 a (hI ha)⟩
  let c : (A →+* F) → (Fin e →₀ ℕ) → F := fun π d => if h : IsAdmissible I₀ π then ExtensionToCompletion.extendToCompletion I₀ π h hfg₀
    (CoeffCompletion.coeffCompletion I₀ (eval₂ (algebraMap (MvPolynomial (Fin e) A) _) (CoeffCompletion.completionValues I₀ hfg₀ P Y) z) d) else 0
  refine ⟨c, fun d => ?_, fun π hπ => ?_⟩
  · have hd : d ∈ Finset.Iic d := Finset.mem_Iic.2 le_rfl
    obtain ⟨y, hyQ, hy⟩ := TateExpansion.exists_solution_withResidue_of_differentialAt_surjective (κ := κ) (F := F) I (truncatedArity d I₀ P) (truncatedArg d I₀ P) (truncatedSeries d I₀ P)
      (fun q => truncatedSystemEquation d I₀ P (P.G q.1) q.2) (fun q => (P.y₀ q.1).coeff q.2)
      (fun q j => hI (mem_map_C_iff.1 (P.harg _ _) _))
      (fun q => by
        have := aeval_truncatedResiduePoint_truncatedSystemEquation d I₀ P (P.G q.1) q.2 q.2.2
        rw [show (Sum.elim (fun q => (P.y₀ q.1).coeff q.2) fun l => algebraMap κ A (truncatedSeries d I₀ P l 0)) = truncatedResiduePoint d I₀ P from rfl,
          this]
        exact hI (mem_map_C_iff.1 (P.hG q.1) _))
      (fun t => by
        obtain ⟨v, hv⟩ := exists_tangent_truncatedSystemEquation_sub_mem d I₀ P t
        exact ⟨v, fun j => hI (hv j)⟩)
    have hz := hyQ (truncatedSystemEquation d I₀ P z d)
    refine HenselianFunctions.RingOperations.isPresentedFunctionWithResidue_congr (HenselianFunctions.RingOperations.isPresentedFunctionWithResidue_of_sub_mem hz ?_) (fun π hπ => ?_)
    · rw [show (Sum.elim (fun q => (P.y₀ q.1).coeff q.2) fun l => algebraMap κ A (truncatedSeries d I₀ P l 0)) = truncatedResiduePoint d I₀ P from rfl,
        aeval_truncatedResiduePoint_truncatedSystemEquation d I₀ P z d hd, ← AddMonoidAlgebra.coeff_sub_apply]
      exact mem_map_C_iff.1 hres d
    · simp only [c, dif_pos (hadm π hπ)]
      obtain ⟨-, -, huniq⟩ := hy π hπ
      have hyeq : (fun q : TruncatedUnknownIndex d I₀ P => ExtensionToCompletion.extendToCompletion I₀ π (hadm π hπ) hfg₀ (CoeffCompletion.coeffCompletion I₀ (Y q.1) q.2)) = y π := by
        refine huniq _ (fun q => ?_) (fun q => ?_)
        · rw [← extendToCompletion_coeffCompletion_eval₂ d I₀ P hfg₀ Y hY π (hadm π hπ) (P.G q.1) q.2 q.2.2, hGY q.1, CoeffCompletion.coeffCompletion_zero,
            map_zero]
        · rw [← CoeffCompletion.extendToCompletion_algebraMap I₀ hfg₀ π (hadm π hπ), ← map_sub]
          have h1 : (algebraMap A (AdicCompletion I₀ A)) ((P.y₀ q.1).coeff q.2) =
              CoeffCompletion.coeffCompletion I₀ (algebraMap (MvPolynomial (Fin e) A)
                (AdicCompletion (I₀.map (C : A →+* MvPolynomial (Fin e) A)) (MvPolynomial (Fin e) A)) (P.y₀ q.1))
                (q.2 : Fin e →₀ ℕ) :=
            (CoeffCompletion.coeffCompletion_of I₀ (P.y₀ q.1) q.2).symm
          rw [h1, ← CoeffCompletion.coeffCompletion_sub]
          exact CoeffCompletion.norm_extendToCompletion_coeffCompletion_lt_one I₀ hfg₀ π (hadm π hπ) _ (hY q.1) q.2
      rw [extendToCompletion_coeffCompletion_eval₂ d I₀ P hfg₀ Y hY π (hadm π hπ) z d hd, hyeq]
  · simp only [c, dif_pos (hadm π hπ)]
    exact hc π (hadm π hπ) hπ

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.RestrictedPowerSeriesExpansion
