import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IntegralClosureFormula
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreChartNormality
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreStepCharts
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.le_integralClosureInLaurent (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : S ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent S := fun x hx =>
  show IsIntegral S (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ⟨x, hx⟩) from isIntegral_algebraMap

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreBlowupChart_eq_adjoin (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ) {m : ℕ} (c : Fin (m + 1) → K)
    (n : Fin (m + 1) → Fin r → ℤ)
    (hcent : ∀ i, ∃ h : single (n i) (c i) ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b)
    (hspan : ∀ x : R, x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b → ∃ a : Fin (m + 1) → R,
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (n i) (c i)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart R ρ b (c 0) (n 0) = Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪
      Set.range (fun i => single (n i) (c i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (n 0))) := by
  refine le_antisymm (Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_))
    (Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, hax⟩ := hspan x hx
    show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (c 0) (n 0) ∈ _
    rw [hax, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (a i).2)) (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨h1, h2⟩ := hcent i
    exact Algebra.subset_adjoin (Or.inr ⟨⟨_, h1⟩, h2, rfl⟩)

end

private theorem centreBlowupChart_step_of_cases : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupChartStep.{u} := by
  intro k _ A _ _ _ r hkA Sj IW pw CI Dom cidx b N hDom hb hN L hL l hl
  have hI := hN.2.2.1
  have hC := hN.2.1
  set f := L.getD l (1, 0) with hfdef
  have hfL : f ∈ L := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt L (1, 0) hl
  have hτ : ∀ D, N.coordinateScales D ≠ 0 := fun D => (hI.2.2.2.2.2.2.2.2.1 D).1
  have hg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L).getD l 1 ≠ 0 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl, ← hfdef]
    exact mul_ne_zero (pow_ne_zero _ (hL.2.1 f hfL).1)
      (Finset.prod_ne_zero_iff.2 fun D _ => zpow_ne_zero _ (hτ D))
  refine ⟨hDom _ _ _ hg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem _ _ hl) hN.1, ?_⟩
  let c : Fin (L.length + 1) → FractionRing A := Fin.cons f.1 (fun i => (L.get i).1)
  let n : Fin (L.length + 1) → Fin r → ℤ := Fin.cons f.2 (fun i => (L.get i).2)
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hL.2.1 f hfL).1
    · exact (hL.2.1 _ (List.get_mem L j)).1
  have hcent : ∀ i, ∃ h : single (n i) (c i) ∈ N.chart, (⟨_, h⟩ : N.chart) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre N.chart N.residual b := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hL.2.1 f hfL).2
    · exact (hL.2.1 _ (List.get_mem L j)).2
  have hspan : ∀ x : N.chart, x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre N.chart N.residual b →
      ∃ a : Fin (L.length + 1) → N.chart, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * single (n i) (c i) := by
    intro x hx
    obtain ⟨a, ha⟩ := hL.2.2.1 x hx
    refine ⟨Fin.cons 0 a, ?_⟩
    rw [Fin.sum_univ_succ, ha]
    simp [c, n]
  have hAdj := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.centreBlowupChart_eq_adjoin N.chart N.residual b c n hcent hspan
  have HQ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZero_integralClosure_blowup_eq_masked k (FractionRing A) r N.chart N.coordinateScales hI.2.2.1.1 hτ
    (fun D => Or.inl ⟨(hI.2.2.2.2.2.2.2.2.1 D).2.1, (hI.2.2.2.2.2.2.2.2.1 D).2.2.1⟩) L.length c n hc
    (fun i => (hcent i).fst)
  have hc0 : c 0 = f.1 := rfl
  have hn0 : n 0 = f.2 := rfl
  rw [hc0, hn0] at hAdj HQ
  have hnorm : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2) ≤ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 := by
    haveI := hI.1
    exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart_normal k (FractionRing A) r N.chart N.residual N.exceptionalGenerators b hb hI.2.2.1 hI.2.2.2.1 f.1 f.2 (hL.2.1 f hfL).1
      (hL.2.1 f hfL).2.fst (hL.2.1 f hfL).2.snd hI.2.1
  have hEq : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2) :=
    le_antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.le_integralClosureInLaurent _) hnorm
  have HT := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.image_normalizedBlowup_eq_degreeZeroPart k A r hkA N.baseSubalgebra {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L).getD l 1) hg
  show (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
    (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N.baseSubalgebra : Set (FractionRing A)) {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L}
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L).getD l 1) : Set (FractionRing A))
  rw [HT, hEq, hAdj, HQ]
  congr 4
  rw [Set.image_union, ← hC]
  congr 1
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl, ← hfdef]
  have key : ∀ (a : FractionRing A) (m : Fin r → ℤ),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.coordinateScales a m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (f.1 ^ 2 * ∏ D' : Fin r, N.coordinateScales D' ^ (-f.2 D')) 0 =
        single 0 ((a ^ 2 * ∏ D' : Fin r, N.coordinateScales D' ^ (-(m D'))) *
          (f.1 ^ 2 * ∏ D' : Fin r, N.coordinateScales D' ^ (-f.2 D'))⁻¹) := by
    intro a m
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
    rw [single_mul_single, neg_zero, add_zero]
  ext y
  simp only [Set.mem_range, Set.mem_image, key]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c, n, Fin.cons_zero]
      exact ⟨_, ⟨_, List.mem_map.2 ⟨f, hfL, rfl⟩, rfl⟩, rfl⟩
    · simp only [c, n, Fin.cons_succ]
      exact ⟨_, ⟨_, List.mem_map.2 ⟨L.get j, List.get_mem L j, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨j.succ, by simp only [c, n, Fin.cons_succ]⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChart_step : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupChartStep.{u} := centreBlowupChart_step_of_cases

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreStepCharts
