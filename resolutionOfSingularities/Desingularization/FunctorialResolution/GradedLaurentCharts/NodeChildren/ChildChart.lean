import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IntegralClosureFormula
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalOfIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceChartFormula
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq (h8 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u})
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)} (hD : D ∈ Dset)
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators) (hFK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField N.chart)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set _))
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) := by
  set f := F.getD l (1, 0) with hfdef
  have hfF : f ∈ F := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl
  let c : Fin (F.length + 1) → FractionRing A := Fin.cons f.1 (fun i => (F.get i).1)
  let n : Fin (F.length + 1) → Fin r → ℤ := Fin.cons f.2 (fun i => (F.get i).2)
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hF.2.1 f hfF).1
    · exact (hF.2.1 _ (List.get_mem F j)).1
  have hgen : ∀ i, ∃ h : AddMonoidAlgebra.single (n i) (c i) ∈ N.chart, (⟨_, h⟩ : N.chart) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D N.chart := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hF.2.1 f hfF).2
    · exact (hF.2.1 _ (List.get_mem F j)).2
  have hspan : ∀ x : N.chart, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D N.chart →
      ∃ a : Fin (F.length + 1) → N.chart, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * AddMonoidAlgebra.single (n i) (c i) := by
    intro x hx
    obtain ⟨a, ha⟩ := hF.2.2.1 x hx
    refine ⟨Fin.cons 0 a, ?_⟩
    rw [Fin.sum_univ_succ, ha]
    simp [c, n]
  have H := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroOfTraceChartFormula_of_normalizedBlowup _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZero_integralClosure_blowup_eq_masked _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosure_eq_self_of_iteratedInversion h8 k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI
    hFK F.length c n hc hgen hspan
  have hg := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_ne_zero hI hF hl
  have HT := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.image_normalizedBlowup_eq_degreeZeroPart k A r hkA N.constants {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) hg
  show (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart f.1 f.2)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
    (fun x => AddMonoidAlgebra.single 0 x) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N.constants : Set (FractionRing A)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F}
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) : Set (FractionRing A))
  rw [HT]
  have hc0 : c 0 = f.1 := rfl
  have hn0 : n 0 = f.2 := rfl
  rw [hc0, hn0] at H
  rw [H]
  congr 4
  rw [Set.image_union, ← hC]
  congr 1
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl, ← hfdef]
  have key : ∀ (a : FractionRing A) (m : Fin r → ℤ),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients a m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (f.1 ^ 2 * ∏ D' : Fin r, N.weightTwoCoefficients D' ^ (-f.2 D')) 0 =
        AddMonoidAlgebra.single 0 ((a ^ 2 * ∏ D' : Fin r, N.weightTwoCoefficients D' ^ (-(m D'))) *
          (f.1 ^ 2 * ∏ D' : Fin r, N.weightTwoCoefficients D' ^ (-f.2 D'))⁻¹) := by
    intro a m
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
    rw [single_mul_single, neg_zero, add_zero]
  ext y
  simp only [Set.mem_range, Set.mem_image, key]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c, n, Fin.cons_zero]
      exact ⟨_, ⟨_, List.mem_map.2 ⟨f, hfF, rfl⟩, rfl⟩, rfl⟩
    · simp only [c, n, Fin.cons_succ]
      exact ⟨_, ⟨_, List.mem_map.2 ⟨F.get j, List.get_mem F j, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨j.succ, by simp only [c, n, Fin.cons_succ]⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
