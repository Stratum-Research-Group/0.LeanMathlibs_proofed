import Desingularization.SemistableReduction.InitialFrames.BoundedRootDecomposition
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RootDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

section
variable {n : ℕ} {τ : Type} {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

theorem eq_of_subst_eq {M : Type*} (Ψ : M → MvPowerSeries (Fin n) R)
    (hgen : ∀ (N : ℕ) (m : Fin n), ∃ (r : ℕ) (h : Fin r → M) (a : Fin r → R),
      ∀ I : Fin n →₀ ℕ, (∀ m', I m' < p ^ N) → coeff I (∑ s, a s • Ψ (h s)) = coeff I (X m))
    {A B : Fin n → MvPowerSeries τ R} (hA : ∀ m, constantCoeff (A m) = 0)
    (hB : ∀ m, constantCoeff (B m) = 0) (hAB : ∀ h, subst A (Ψ h) = subst B (Ψ h)) : A = B := by
  have hA1 : ∀ i, IsOrderAtLeast 1 (A i) := fun i => isOrderAtLeast_one_iff.2 (hA i)
  have hB1 : ∀ i, IsOrderAtLeast 1 (B i) := fun i => isOrderAtLeast_one_iff.2 (hB i)
  have hsA := hasSubst_of_isOrderAtLeast_one hA1
  have hsB := hasSubst_of_isOrderAtLeast_one hB1
  funext m
  ext J
  obtain ⟨r, h, a, hI⟩ := hgen (J.degree + 1) m
  set F := ∑ s, a s • Ψ (h s) with hFdef
  have hF : subst A F = subst B F := by
    rw [hFdef, ← coe_substAlgHom hsA, ← coe_substAlgHom hsB, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, coe_substAlgHom, coe_substAlgHom, hAB]
  have hD : IsOrderAtLeast (p ^ (J.degree + 1)) (X m - F) := by
    intro J' hJ'
    rw [map_sub, hI J' (fun m' => lt_of_le_of_lt (Finsupp.le_degree m' J') hJ'), sub_self]
  have e : A m - B m = subst A (X m - F) - subst B (X m - F) := by
    rw [subst_sub hsA, subst_sub hsB, hF, subst_X hsA, subst_X hsB]; ring
  have h2 := (isOrderAtLeast_subst hA1 _ hD).sub (isOrderAtLeast_subst hB1 _ hD)
  have hJ : J.degree < p ^ (J.degree + 1) :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.out.one_lt)
  rw [← sub_eq_zero, ← map_sub, e]
  exact h2 J hJ

end

section
variable {P : Type u} [NormedField P]

lemma constantCoeff_jacobian_eq_jacobianAtOrigin {j : ℕ} (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin τ := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma det_coeff_single_sum_fin_zero {n : ℕ} {τ' : Type} (f : Fin n ⊕ Fin 0 → MvPowerSeries τ' P)
    (c : Fin n ⊕ Fin 0 → τ') :
    (Matrix.of fun l m => coeff (Finsupp.single (c m) 1) (f l)).det =
      (Matrix.of fun l m : Fin n => coeff (Finsupp.single (c (Sum.inl m)) 1) (f (Sum.inl l))).det := by
  rw [← Matrix.det_reindex_self (Equiv.sumEmpty (Fin n) (Fin 0))]
  congr 1

end

end Desingularization.SemistableReduction.AffinoidFrames.RootDecomposition
