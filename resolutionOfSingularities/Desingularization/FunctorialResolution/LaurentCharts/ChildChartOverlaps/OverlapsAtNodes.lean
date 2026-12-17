import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDivisorIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapRatios
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.CentreStepCharts
import Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.CentersAcrossOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.DegreeZeroLocalization
import Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.OverlapSides
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.OverlapsAtNodes
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.snoc_eq_dite {X : Type u} {s : ℕ} (e : Fin s → X) (x : X) (i : ℕ) (h : i < s + 1) :
    Fin.snoc (α := fun _ => X) e x ⟨i, h⟩ = if hi : i < s then e ⟨i, hi⟩ else x := by
  by_cases hi : i < s
  · rw [dif_pos hi]
    exact Fin.snoc_castSucc (α := fun _ => X) (p := e) (x := x) (i := ⟨i, hi⟩)
  · rw [dif_neg hi]
    have : i = s := by omega
    subst this
    exact Fin.snoc_last (α := fun _ => X) (p := e) (x := x)

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.columnGenerators_eq {s : ℕ} (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (i : ℕ) (h : i < s + 1) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets e ρ ⟨i, h⟩ = {if hi : i < s then e ⟨i, hi⟩ else ρ} := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets; rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.snoc_eq_dite]

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.uniformizer_offDegreeZero {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {b : ℕ} {N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r}
    (hN : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N) (hN' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N')
    {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} (hRU : N.chart ≤ U) (hR'U : N'.chart ≤ U)
    (hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) ''
      (Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra) : Set (FractionRing A))) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse N.piCoefficient N.piExponent ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted U N'.piCoefficient N'.piExponent := by
  refine hN.2.2.2.1.elim fun hp hpQ => hN'.2.2.2.1.elim fun hp' hpQ' => ?_
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_pow_eq_mul_of_same_vanishing (⟨_, hp⟩ : N.baseSubalgebra) hpQ (⟨_, hp'⟩ : N'.baseSubalgebra) hpQ').elim fun n hn => hn.elim fun t ht => ?_
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.uniformizer_invariant hN.2.2.1 hN'.2.2.1 hRU hR'U hT0 ht.1 n ht.2

end

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.overlap_same_uniformizer {N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r} (hO : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N.toInversionNode N'.toInversionNode) :
    N.depth = N'.depth ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) {N.residual} =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) {N'.residual} := by
  have hs : N.depth + 1 = N'.depth + 1 := hO.2.2.2.1
  have hs' : N.depth = N'.depth := by omega
  refine ⟨hs', ?_⟩
  have h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N.exceptionalGenerators N.residual ⟨N.depth, Nat.lt_succ_self _⟩) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N'.exceptionalGenerators N'.residual ⟨N.depth, (by omega : N.depth < N'.depth + 1)⟩) :=
    hO.2.2.2.2.1 N.depth _ _
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.columnGenerators_eq, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.columnGenerators_eq, dif_neg (lt_irrefl _), dif_neg (by omega)] at h0
  exact h0

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.child_overlap (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {b : ℕ} {N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r} (hb : 2 ≤ b)
    (hN : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N) (hN' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N')
    (hO : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N.toInversionNode N'.toInversionNode) {L L' : List (FractionRing A × (Fin r → ℤ))}
    (hL : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L) (hL' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N'.chart N'.residual b N'.coordinateScales L')
    (hgens : Submodule.span (Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} =
        Submodule.span (Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'})
    {l l' : ℕ} (hl : l < L.length) (hl' : l' < L'.length) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).toInversionNode (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N' b L' l').toInversionNode := by
  have hI := hN.2.2.1
  have hI' := hN'.2.2.1
  have hsρ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.overlap_same_uniformizer hO
  obtain ⟨⟨c, m, hc, hm, hT⟩, ⟨c', m', hc', hm', hT'⟩, hT0, -, hzG, -, -⟩ := hO
  set U := Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart) with hUdef
  set S := Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra) with hSdef
  have hm0 : single m c ∈ N.chart := hm
  have hm0' : single m' c' ∈ N'.chart := hm'
  have hTa : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m := hT
  have hTb : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m' := hT'
  have hT0a : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (S : Set (FractionRing A)) := hT0
  have hT0b : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) ''
      (Algebra.adjoin A ((N'.baseSubalgebra : Set (FractionRing A)) ∪ N.baseSubalgebra) : Set (FractionRing A)) := by
    rw [Set.union_comm]; exact hT0a
  have hs' : N.depth = N'.depth := hsρ.1
  have hsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {N.residual} = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U {N'.residual} := hsρ.2
  have hRU : N.chart ≤ U := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hR'U : N'.chart ≤ U := fun _ hx => Algebra.subset_adjoin (Or.inr hx)
  have hρ : N.residual ∈ N.chart := hI.2.2.1.2.2.1
  have hρ' : N'.residual ∈ N'.chart := hI'.2.2.1.2.2.1
  set f := L.getD l (1, 0) with hfdef
  set f' := L'.getD l' (1, 0) with hf'def
  have hfL : f ∈ L := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt L (1, 0) hl
  have hfL' : f' ∈ L' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt L' (1, 0) hl'
  have hf := hL.2.1 f hfL
  have hf' := hL'.2.1 f' hfL'
  have hC1 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) ''
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N.baseSubalgebra : Set (FractionRing A)) {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L).getD l 1) : Set (FractionRing A)) :=
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChart_step k A r hkA Sj IW pw CI (fun _ => True) cidx b N (fun _ _ _ _ _ _ => trivial) hb
      ⟨trivial, hN.2.1, hN.2.2.1, hN.2.2.2⟩ L hL l hl).2
  have hC1' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) ''
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N'.baseSubalgebra : Set (FractionRing A)) {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L').getD l' 1) :
        Set (FractionRing A)) :=
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChart_step k A r hkA Sj IW pw CI (fun _ => True) cidx b N' (fun _ _ _ _ _ _ => trivial) hb
      ⟨trivial, hN'.2.1, hN'.2.2.1, hN'.2.2.2⟩ L' hL' l' hl').2
  set C1 := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N.baseSubalgebra : Set (FractionRing A)) {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L).getD l 1) with hC1def
  set C1' := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N'.baseSubalgebra : Set (FractionRing A)) {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L').getD l' 1) with hC1'def
  set T := Algebra.adjoin A ((C1 : Set (FractionRing A)) ∪ C1') with hTdef
  have hCC1 : N.baseSubalgebra ≤ C1 := fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_normalizedBlowup_of_mem hx
  have hCC1' : N'.baseSubalgebra ≤ C1' := fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_normalizedBlowup_of_mem hx
  have hC1T : C1 ≤ T := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hC1'T : C1' ≤ T := fun _ hx => Algebra.subset_adjoin (Or.inr hx)
  have hST : S ≤ T := Algebra.adjoin_mono (Set.union_subset_union hCC1 hCC1')
  have hd : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L).getD l 1 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N.coordinateScales f.1 f.2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl
  have hd' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L').getD l' 1 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N'.coordinateScales f'.1 f'.2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl'
  have hfS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N.coordinateScales f.1 f.2 ∈ Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'} := by
    rw [← hgens]
    exact Submodule.subset_span (show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N.coordinateScales f.1 f.2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L from
      List.mem_map_of_mem (f := fun p : FractionRing A × (Fin r → ℤ) => p.1 ^ 2 * ∏ D : Fin r, N.coordinateScales D ^ (-(p.2 D))) hfL)
  have hf'S : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N'.coordinateScales f'.1 f'.2 ∈ Submodule.span S {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} := by
    rw [hgens]
    exact Submodule.subset_span (show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N'.coordinateScales f'.1 f'.2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L' from
      List.mem_map_of_mem (f := fun p : FractionRing A × (Fin r → ℤ) => p.1 ^ 2 * ∏ D : Fin r, N'.coordinateScales D ^ (-(p.2 D))) hfL')
  have hGT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N.coordinateScales f.1 f.2 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N'.coordinateScales f'.1 f'.2)⁻¹ ∈ T := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mul_inv_mem_of_mem_span hST (fun g hg => ?_) hfS
    rw [← hd']; exact hC1'T (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mul_inv_mem_normalizedBlowup hg)
  have hGT' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N'.coordinateScales f'.1 f'.2 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N.coordinateScales f.1 f.2)⁻¹ ∈ T := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.mul_inv_mem_of_mem_span hST (fun g hg => ?_) hf'S
    rw [← hd]; exact hC1T (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mul_inv_mem_normalizedBlowup hg)
  obtain ⟨cQ, wQ, hcQ, hQ, hU1, hqT, gq1⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.overlap_side hI hI' hc hm0 hc' hm0' rfl hTa hTb hsp hT0a hST hf hf' hGT
  obtain ⟨cQ', wQ', hcQ', hQ', hU1', -, gq2⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.overlap_side hI' hI hc' hm0' hc hm0 (by rw [hUdef, Set.union_comm]) hTb hTa
    hsp.symm hT0a hST hf' hf hGT'
  have hU1b : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2)
      = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2) cQ' wQ' := by
    rw [Set.union_comm]; exact hU1'
  have gq2' : single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ∈
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2) := by
    rw [Set.union_comm]; exact gq2
  have hR1U1 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 ≤
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2) :=
    fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hR1'U1 : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2 ≤
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2) :=
    fun _ hx => Algebra.subset_adjoin (Or.inr hx)
  have hUU1 : U ≤
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2) :=
    Algebra.adjoin_mono (Set.union_subset_union (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.le_gradedChart _ _ _ _ _) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.le_gradedChart _ _ _ _ _))
  have hτ : ∀ D, N.coordinateScales D ≠ 0 := fun D => (hI.2.2.2.2.2.2.2.2.1 D).1
  have htp1 : ∀ w, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.coordinateScales w ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 := fun w => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.le_gradedChart _ _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.tauMonomial_mem_of_columnInvariant hI w)
  have hqY : (single 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient N.coordinateScales cQ wQ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_normQuotient]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hQ 2) (htp1 wQ)
  have hV := hU1.trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.homogeneousLocalization_eq_degree_zero hτ htp1 hcQ hQ)
  have W0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => single 0 x) '' (T : Set (FractionRing A)) := by
    ext x
    constructor
    · intro hx
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.degreeZero_localization hC1 hC1T (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.normQuotient_ne_zero hτ hcQ wQ) hqY hqT hV hx
    · rintro ⟨y, hy, rfl⟩
      refine Algebra.mem_inf.2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_zero_mem_of_mem_adjoin (fun x hx => hR1U1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC1 hx))
        (fun x hx => hR1'U1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC1' hx)) hy, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
  have hG := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse f.1 f.2 hf.1
  have hG' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_mul_monomialInverse f'.1 f'.2 hf'.1
  have BD : ∀ (i : ℕ) (h : i < N.depth + 1 + 1) (h' : i < N'.depth + 1 + 1),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets (Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) N.exceptionalGenerators (single f.2 f.1)) (N.residual * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ^ b) ⟨i, h⟩) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets (Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) N'.exceptionalGenerators (single f'.2 f'.1)) (N'.residual * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ^ b)
          ⟨i, h'⟩) := by
    intro i h h'
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.columnGenerators_eq, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.columnGenerators_eq]
    by_cases hi : i < N.depth + 1
    · have hi' : i < N'.depth + 1 := by omega
      rw [dif_pos hi, dif_pos hi', _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.snoc_eq_dite, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.snoc_eq_dite]
      by_cases hi2 : i < N.depth
      · have hi2' : i < N'.depth := by omega
        rw [dif_pos hi2, dif_pos hi2']
        have h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N.exceptionalGenerators N.residual ⟨i, hi⟩) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N'.exceptionalGenerators N'.residual ⟨i, hi'⟩) := hzG i hi hi'
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.columnGenerators_eq, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.columnGenerators_eq, dif_pos hi2, dif_pos hi2'] at h0
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_eq_of_le hUU1 (hRU (hI.2.2.1.2.2.2.2.1 _).1) (hR'U (hI'.2.2.1.2.2.2.2.1 _).1) h0
      · have hi2' : ¬ i < N'.depth := by omega
        rw [dif_neg hi2, dif_neg hi2']
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_eq_of_mul gq2' gq1
          (by linear_combination (-(single f.2 f.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) * hG')
          (by linear_combination (-(single f'.2 f'.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) * hG)
    · have hi' : ¬ i < N'.depth + 1 := by omega
      rw [dif_neg hi, dif_neg hi']
      refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.exists_mul_of_idealSpan_eq (hRU hρ) (hR'U hρ') hsp).elim fun a ha => ?_
      refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.exists_mul_of_idealSpan_eq (hR'U hρ') (hRU hρ) hsp.symm).elim fun a' ha' => ?_
      have Eb : (single f'.2 f'.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ b * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ^ b = 1 := by
        rw [← mul_pow, hG', one_pow]
      have Eb' : (single f.2 f.1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ b * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ^ b = 1 := by
        rw [← mul_pow, hG, one_pow]
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.idealSpan_eq_of_mul (a := a * (single f'.2 f'.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2) ^ b)
        (a' := a' * (single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2) ^ b)
        (Subalgebra.mul_mem _ (hUU1 ha.1) (Subalgebra.pow_mem _ gq1 _))
        (Subalgebra.mul_mem _ (hUU1 ha'.1) (Subalgebra.pow_mem _ gq2' _)) ?_ ?_
      · linear_combination (-(a * N'.residual * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ^ b)) * Eb + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ^ b * ha.2
      · linear_combination (-(a' * N.residual * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ^ b)) * Eb' + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ^ b * ha'.2
  have hπ1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse N.piCoefficient N.piExponent ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2)) N'.piCoefficient N'.piExponent :=
    Algebra.adjoin_mono (Set.union_subset_union hUU1 subset_rfl) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.uniformizer_offDegreeZero hN hN' hRU hR'U hT0a)
  have hπ2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse N'.piCoefficient N'.piExponent ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2)) N.piCoefficient N.piExponent :=
    Algebra.adjoin_mono (Set.union_subset_union hUU1 subset_rfl) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.uniformizer_offDegreeZero hN' hN hR'U hRU hT0b)
  have HD : ∀ D : Fin r,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2))
        ((fun x : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ''
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2) N.piCoefficient N.piExponent : Set (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2))) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b f.1 f.2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2))
        ((fun x : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2 => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ''
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2) N'.piCoefficient N'.piExponent : Set (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N'.chart N'.residual b f'.1 f'.2))) := fun D =>
    le_antisymm ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.coordinateIdeal_span_le hR1U1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mono hR1U1 hπ1) D).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.coordinateIdeal_localization_le hcQ' hQ' hU1b N'.piCoefficient N'.piExponent D))
      ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.coordinateIdeal_span_le hR1'U1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mono hR1'U1 hπ2) D).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.coordinateIdeal_localization_le hcQ hQ hU1 N.piCoefficient N.piExponent D))
  exact ⟨⟨cQ, wQ, hcQ, hQ, hU1⟩, ⟨cQ', wQ', hcQ', hQ', hU1b⟩, W0, (by show N.depth + 1 + 1 = N'.depth + 1 + 1; omega), BD,
    fun _ => rfl, HD⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.childChart_overlap_of_nodes : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupOverlapStep.{u} := by
  intro k _ A _ _ _ r hkA Sj IW pw CI Dom cidx b N N' hb hN hN' hO L L' hL hL'
  have hsρ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.overlap_same_uniformizer hO
  have hgens : Submodule.span (Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} =
      Submodule.span (Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'} := by
    refine hO.1.elim fun c hc1 => hc1.elim fun m hm1 => hO.2.1.elim fun c' hc1' => hc1'.elim fun m' hm1' => ?_
    have hCS : N.baseSubalgebra ≤ Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra) := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
    have hC'S : N'.baseSubalgebra ≤ Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra) :=
      fun _ hx => Algebra.subset_adjoin (Or.inr hx)
    exact le_antisymm
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.generators_le hN.2.2.1 hN'.2.2.1 hN'.2.1 hC'S hm1.1 hm1.2.1 hm1'.1 hm1'.2.1 hm1.2.2 hm1'.2.2 hsρ.2 hO.2.2.1 hL hL')
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.generators_le hN'.2.2.1 hN.2.2.1 hN.2.1 hCS hm1'.1 hm1'.2.1 hm1.1 hm1.2.1 hm1'.2.2 hm1.2.2 hsρ.2.symm hO.2.2.1 hL' hL)
  exact ⟨hgens, fun l hl l' hl' => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.child_overlap hkA hb hN hN' hO hL hL' hgens hl hl'⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChildChartOverlaps.OverlapsAtNodes
