import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squareNorm_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
    {τ : Fin r → K} {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG)
    {c : K} {m : Fin r → ℤ} (hc : c ≠ 0) (hm : AddMonoidAlgebra.single m c ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m ∈ R := by
  classical
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmw : ∀ D ∉ Dset, m D = 0 := fun D hD => hw _ hm m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single m c) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hc) D hD
  have hτ' : ∀ D', (fun D => if D ∈ Dset then τ D else 1) D' ≠ 0 := by
    intro D'
    by_cases hD' : D' ∈ Dset
    · simp only [if_pos hD']; exact (hu D' hD').1
    · simp only [if_neg hD']; exact one_ne_zero
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked hτ' R (· ∈ Dset) (fun D hD => by
    simp only [if_pos hD]; exact ⟨(hu D hD).2.1, (hu D hD).2.2.1⟩) m hmw
  have he : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => if D ∈ Dset then τ D else 1) m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.prod_ite_pow_neg_weight Dset τ m hmw]
  rw [he] at ht
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
  exact R.mul_mem (R.pow_mem hm 2) ht

end

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_normalizedBlowup_of_mem {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ X) : x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mul_inv_mem_normalizedBlowup {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ G) : x * g⁻¹ ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, ← Ring.inverse_eq_inv]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := ⟨x * Ring.inverse g, Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) :
    N.constants ≤ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_normalizedBlowup_of_mem hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.div_mem_child_chart (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ)
    {x : FractionRing A} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F) : x * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1)⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mul_inv_mem_normalizedBlowup (X := (N.constants : Set (FractionRing A))) (G := {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F}) hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem {C : Subalgebra A (FractionRing A)} {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    {x : FractionRing A} (hx : AddMonoidAlgebra.single 0 x ∈ S) : x ∈ C := by
  have h : AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) :=
    ⟨hx, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants x⟩
  rw [hC] at h
  obtain ⟨y, hy, hxy⟩ := h
  have := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) hxy
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at this
  exact this ▸ hy

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart {C : Subalgebra A (FractionRing A)} {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    {x : FractionRing A} (hx : x ∈ C) : AddMonoidAlgebra.single 0 x ∈ S := by
  have h : AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
    rw [hC]; exact ⟨x, hx, rfl⟩
  exact h.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem_chart {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)}
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set _))
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1 ∈ N.constants := by
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hC ?_
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squareNorm_mem hI hf.1 hf.2.fst

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_eq_single_zero (x : FractionRing A) :
    algebraMap (FractionRing A) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) x = AddMonoidAlgebra.single 0 x := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero {C : Subalgebra A (FractionRing A)} {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hC : ∀ x ∈ C, AddMonoidAlgebra.single 0 x ∈ S) : C →+* S :=
  ((algebraMap (FractionRing A) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)).comp (C.val : C →+* FractionRing A)).codRestrict S
    (fun x => hC x.1 x.2)

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero_apply {C : Subalgebra A (FractionRing A)} {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (hC : ∀ x ∈ C, AddMonoidAlgebra.single 0 x ∈ S) (x : C) :
    ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hC x : S) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = AddMonoidAlgebra.single 0 (x : FractionRing A) := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hC : ∀ x ∈ N.constants, AddMonoidAlgebra.single 0 x ∈ N.chart) (J : Ideal N.chart) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N J = J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hC) := by
  apply le_antisymm
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction, Ideal.span_le]
    rintro x ⟨h, hx⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    exact hx
  · intro x hx
    exact Ideal.subset_span ⟨hC x.1 x.2, hx⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
