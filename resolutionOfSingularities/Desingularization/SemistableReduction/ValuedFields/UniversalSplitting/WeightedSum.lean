import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.PrimitiveCriterion
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section

lemma digits_injective (D : ℕ) (hD : 0 < D) : ∀ (m : ℕ) (x y : Fin m → ℕ), (∀ k, x k < D) → (∀ k, y k < D) →
    ∑ k : Fin m, D ^ (k : ℕ) * x k = ∑ k : Fin m, D ^ (k : ℕ) * y k → x = y := by
  intro m
  induction m with
  | zero => intro x y _ _ _; funext k; exact k.elim0
  | succ m ih =>
    intro x y hx hy h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at h
    have hx' : ∑ k : Fin m, D ^ (k : ℕ) * D * x k.succ = D * ∑ k : Fin m, D ^ (k : ℕ) * x k.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have hy' : ∑ k : Fin m, D ^ (k : ℕ) * D * y k.succ = D * ∑ k : Fin m, D ^ (k : ℕ) * y k.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hx', hy'] at h
    have h0 : x 0 = y 0 := by
      have e1 := congrArg (· % D) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] at e1
      exact e1
    have h1 : ∑ k : Fin m, D ^ (k : ℕ) * x k.succ = ∑ k : Fin m, D ^ (k : ℕ) * y k.succ := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
    have := ih (fun k => x k.succ) (fun k => y k.succ) (fun k => hx _) (fun k => hy _) h1
    funext k
    refine Fin.cases h0 (fun k => ?_) k
    exact congrFun this k

variable {σ : Type} [Fintype σ]

def weightedSum (w : σ → ℕ) (I : σ →₀ ℕ) : ℕ := ∑ s, w s * I s

lemma exists_weight (T : Finset (σ →₀ ℕ)) : ∃ w : σ → ℕ, Set.InjOn (weightedSum w) T := by
  classical
  set D := 1 + ∑ I ∈ T, ∑ s, I s
  have hD : 0 < D := by omega
  have hlt : ∀ I ∈ T, ∀ s, I s < D := by
    intro I hI s
    have h1 : I s ≤ ∑ s', I s' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have h2 : ∑ s', I s' ≤ ∑ J ∈ T, ∑ s', J s' :=
      Finset.single_le_sum (f := fun J => ∑ s', J s') (fun _ _ => Nat.zero_le _) hI
    omega
  set e := Fintype.equivFin σ
  refine ⟨fun s => D ^ (e s : ℕ), fun I hI J hJ h => ?_⟩
  have key : ∀ K : σ →₀ ℕ, weightedSum (fun s => D ^ (e s : ℕ)) K =
      ∑ k : Fin (Fintype.card σ), D ^ (k : ℕ) * K (e.symm k) := by
    intro K
    simp only [weightedSum]
    rw [← Equiv.sum_comp e (fun k : Fin (Fintype.card σ) => D ^ (k : ℕ) * K (e.symm k))]
    simp only [Equiv.symm_apply_apply]
  rw [key, key] at h
  have := digits_injective D hD _ (fun k => I (e.symm k)) (fun k => J (e.symm k))
    (fun k => hlt I hI _) (fun k => hlt J hJ _) h
  ext s
  have := congrFun this (e s)
  simpa using this

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma restrictedSeries_sum {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    restriction (∑ i ∈ s, f i) = ∑ i ∈ s, restriction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self a s)) (norm_sum_le_one s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma weight_monotone {σ : Type} [Fintype σ] (a u : Q) (w : σ → ℕ) (I : σ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun s => a * u ^ w s) I = a ^ I.degree * u ^ weightedSum w I := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul, weightedSum,
    Finsupp.degree_eq_sum]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
