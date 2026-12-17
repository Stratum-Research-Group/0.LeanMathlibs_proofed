import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single (m : Fin r → ℤ) (a : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (AddMonoidAlgebra.single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m := by
  intro x hx
  have hx' : (AddMonoidAlgebra.single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff x ≠ 0 := Finsupp.mem_support_iff.mp hx
  by_contra hne
  exact hx' (by simp [AddMonoidAlgebra.coeff_single, Ne.symm (show x ≠ m from hne)])

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero {m : Fin r → ℤ} {a : K} (ha : a ≠ 0) : (AddMonoidAlgebra.single m a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff m) h
  simpa [AddMonoidAlgebra.coeff_single] using this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.weight_apply_eq_zero_of_notMem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Dset : Finset (Fin r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hw : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0)
    {D : Fin r} (hD : D ∉ Dset) : ∀ f ∈ R, ∀ m ∈ (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, m D = 0 := by
  intro f hf m hm
  exact hw _ (hR f hf m) m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single m _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero (Finsupp.mem_support_iff.mp hm)) D hD

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.degreeZeroPart_zeroPart (D : Fin r) (T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D T) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart
  rw [inf_assoc, inf_eq_right.mpr (show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D from iInf_le (fun D' => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D') D)]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.hasFullConstantField_mono {R T : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField R) (hRT : R ≤ T) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField T := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, he⟩ := hF x
  have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart T := inf_le_inf_right _ hRT
  exact ⟨a, hle ha, b, hle hb, hb0, he⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.prod_ite_pow_neg_weight (Dset : Finset (Fin r)) (τ : Fin r → K) (w : Fin r → ℤ) (hw : ∀ D ∉ Dset, w D = 0) :
    (∏ D : Fin r, (fun D => if D ∈ Dset then τ D else 1) D ^ (-(w D))) = ∏ D : Fin r, τ D ^ (-(w D)) := by
  refine Finset.prod_congr rfl fun D _ => ?_
  by_cases hD : D ∈ Dset
  · simp only [if_pos hD]
  · simp only [if_neg hD, hw D hD, neg_zero, zpow_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.adjoin_eq_traceBlowupChart (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (m : ℕ) (c : Fin (m + 1) → K)
    (n : Fin (m + 1) → Fin r → ℤ)
    (hgen : ∀ i, ∃ h : AddMonoidAlgebra.single (n i) (c i) ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R)
    (hspan : ∀ x : R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R →
      ∃ a : Fin (m + 1) → R, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single (n i) (c i)) :
    Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
        Set.range (fun i => AddMonoidAlgebra.single (n i) (c i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (n 0))) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R (c 0) (n 0) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hy)
    · exact Algebra.subset_adjoin (Or.inr ⟨⟨_, (hgen i).fst⟩, (hgen i).snd, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hy)
    · obtain ⟨a, ha⟩ := hspan x hx
      show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (n 0) ∈ _
      rw [ha, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [mul_assoc]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (a i).2))
        (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
