import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorExpansionAtLevel
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {n : ℕ} {τ : Type} {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

theorem eq_of_eq_on_generators {M : Type*} (Ψ : M → MvPowerSeries (Fin n) R)
    (hgen : ∀ (N : ℕ) (m : Fin n), ∃ (r : ℕ) (h : Fin r → M) (a : Fin r → R),
      ∀ I : Fin n →₀ ℕ, (∀ m', I m' < p ^ N) → coeff I (∑ s, a s • Ψ (h s)) = coeff I (X m))
    {A B : Fin n → MvPowerSeries τ R} (hA : ∀ m, constantCoeff (A m) = 0)
    (hB : ∀ m, constantCoeff (B m) = 0) (hAB : ∀ h, subst A (Ψ h) = subst B (Ψ h)) : A = B := by
  have hA1 : ∀ i, order 1 (A i) := fun i => order_eq_one_iff.2 (hA i)
  have hB1 : ∀ i, order 1 (B i) := fun i => order_eq_one_iff.2 (hB i)
  have hsA := hasSubst_of_order_pos hA1
  have hsB := hasSubst_of_order_pos hB1
  funext m
  ext J
  obtain ⟨r, h, a, hI⟩ := hgen (J.degree + 1) m
  set F := ∑ s, a s • Ψ (h s) with hFdef
  have hF : subst A F = subst B F := by
    rw [hFdef, ← coe_substAlgHom hsA, ← coe_substAlgHom hsB, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, coe_substAlgHom, coe_substAlgHom, hAB]
  have hD : order (p ^ (J.degree + 1)) (X m - F) := by
    intro J' hJ'
    rw [map_sub, hI J' (fun m' => lt_of_le_of_lt (Finsupp.le_degree m' J') hJ'), sub_self]
  have e : A m - B m = subst A (X m - F) - subst B (X m - F) := by
    rw [subst_sub hsA, subst_sub hsB, hF, subst_X hsA, subst_X hsB]; ring
  have h2 := (order_subst hA1 _ hD).sub (order_subst hB1 _ hD)
  have hJ : J.degree < p ^ (J.degree + 1) :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.out.one_lt)
  rw [← sub_eq_zero, ← map_sub, e]
  exact h2 J hJ

end

section
variable {P : Type u} [NormedField P]

lemma constantCoeff_jacobian {j : ℕ} (τ : Fin j → series j P) : constantCoeff (jacobian τ) = Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart τ := by
  unfold jacobian Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]
  simp

lemma det_sumEmpty {n : ℕ} {τ' : Type} (f : Fin n ⊕ Fin 0 → MvPowerSeries τ' P)
    (c : Fin n ⊕ Fin 0 → τ') :
    (Matrix.of fun l m => coeff (Finsupp.single (c m) 1) (f l)).det =
      (Matrix.of fun l m : Fin n => coeff (Finsupp.single (c (Sum.inl m)) 1) (f (Sum.inl l))).det := by
  rw [← Matrix.det_reindex_self (Equiv.sumEmpty (Fin n) (Fin 0))]
  congr 1

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerAction
