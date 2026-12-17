import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildContractionMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapChartSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDegreeZeroSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapDivisorIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapPiInverse
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapTauData
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapChildren
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exceptional_child_castSucc (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ)
    (i : Fin N.numGeneratorSets) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).generatorSets (Fin.castSucc i) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) (F.getD l (1, 0)).1
          (F.getD l (1, 0)).2 (N.generatorSets i)) := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode, Fin.snoc_castSucc]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exceptional_child_last (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).generatorSets (Fin.last N.numGeneratorSets) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
        {single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1} := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode, Fin.snoc_last]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.nodeOverlap_child
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {Dset : Finset (Fin r)}
    {N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} (hD : D ∈ Dset) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N)
    (hN' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N') (hO : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N N')
    {F F' : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) (hF' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N'.chart N'.weightTwoCoefficients D F')
    {l l' : ℕ} (hl : l < F.length) (hl' : l' < F'.length) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l') := by
  have hI := hN.2.2.1
  have hI' := hN'.2.2.1
  obtain ⟨⟨c, m, hc, hm, hT⟩, ⟨c', m', hc', hm', hT'⟩, hT0, hs, hzG, hdG, -⟩ := hO
  have hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m' := hT.symm.trans hT'
  have hT0a : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) ''
      (Algebra.adjoin A ((N.constants : Set (FractionRing A)) ∪ N'.constants) : Set (FractionRing A)) := by
    show ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) :
      Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _
    rw [← hT]; exact hT0
  have hT0b : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m') : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) ''
      (Algebra.adjoin A ((N'.constants : Set (FractionRing A)) ∪ N.constants) : Set (FractionRing A)) := by
    show ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' m'})) :
      Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _
    rw [← hT', hT0, Set.union_comm (N.constants : Set (FractionRing A))]
  have hf1 := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  have hf1' := hF'.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F' (1, 0) hl')
  set f := F.getD l (1, 0) with hfdef
  set f' := F'.getD l' (1, 0) with hf'def
  have S1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.overlap_side_conditions hI hI' hN.2.1 hN'.2.1 hc hm hc' hm' hTT hT0a (D := D) hf1.1 hf1.2.choose hf1'.1
    hf1'.2.choose hf1.2.choose_spec hf1'.2.choose_spec
  have S2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.overlap_side_conditions hI' hI hN'.2.1 hN.2.1 hc' hm' hc hm hTT.symm hT0b (D := D) hf1'.1 hf1'.2.choose hf1.1
    hf1.2.choose hf1'.2.choose_spec hf1.2.choose_spec
  set X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart f.1 f.2 with hXdef
  set X' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N'.chart f'.1 f'.2 with hX'def
  refine S1.elim fun Qv hQ1 => S2.elim fun Qv' hQ2 => ?_
  set U := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X') with hUdef
  set V := Algebra.adjoin k ((X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ X') with hVdef
  have hU2 : U = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X') Qv' 0 := by rw [hUdef, Set.union_comm]; exact hQ2.2.2.1
  have hV2 : V = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted X' Qv' 0 := by rw [hVdef, Set.union_comm]; exact hQ2.2.2.2.1
  have hff2 : single f'.2 f'.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f.1 f.2 ∈ V := by rw [hVdef, Set.union_comm]; exact hQ2.2.2.2.2.2
  have hff1 : single f.2 f.1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse f'.1 f'.2 ∈ V := hQ1.2.2.2.2.2
  have hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X U V Qv := ⟨hQ1.1, hQ1.2.1, hQ1.2.2.2.1, hQ1.2.2.1⟩
  have hS' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D X' U V Qv' := ⟨hQ2.1, hQ2.2.1, hV2, hU2⟩
  have hXV : X ≤ V := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hX'V : X' ≤ V := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hRX : N.chart ≤ X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.le_traceBlowupChart D N.chart f.1 f.2
  have hR'X' : N'.chart ≤ X' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.le_traceBlowupChart D N'.chart f'.1 f'.2
  have hTV : Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart) ≤ V :=
    Algebra.adjoin_mono (Set.union_subset_union hRX hR'X')
  have hTcV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m ≤ V := by have := hT ▸ hTV; exact this
  have hT'cV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m' ≤ V := by have := hT' ▸ hTV; exact this
  have hRT : N.chart ≤ Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hR'T : N'.chart ≤ Algebra.adjoin k ((N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ N'.chart) :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hfX : single f.2 f.1 ∈ X := hRX hf1.2.choose
  have hf'X' : single f'.2 f'.1 ∈ X' := hR'X' hf1'.2.choose
  have hcπ : N.piCoefficient ≠ 0 := hI.2.2.2.2.2.2.2.1
  have hcπ' : N'.piCoefficient ≠ 0 := hI'.2.2.2.2.2.2.2.1
  have hπ : single N.piExponent N.piCoefficient ∈ N.chart := hI.2.2.2.2.2.2.2.2.1
  have hπ' : single N'.piExponent N'.piCoefficient ∈ N'.chart := hI'.2.2.2.2.2.2.2.2.1
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu' := hI'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpi : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse N.piCoefficient N.piExponent ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m) N'.piCoefficient N'.piExponent := by
    refine hN.2.2.2.2.2.1.elim fun p hp => hN'.2.2.2.2.2.1.elim fun p' hp' => ?_
    refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_pow_eq_mul_of_same_vanishing p hp.2 p' hp'.2).elim fun n hn => hn.elim fun t ht => ?_
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.overlap_pi_clause hI hI' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (hTT ▸ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted : N'.chart ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m')) hT0a hp.1 hp'.1 ht.1 n ht.2
  have hpi' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse N'.piCoefficient N'.piExponent ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N'.chart c' m') N.piCoefficient N.piExponent := by
    refine hN.2.2.2.2.2.1.elim fun p hp => hN'.2.2.2.2.2.1.elim fun p' hp' => ?_
    refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exists_pow_eq_mul_of_same_vanishing p' hp'.2 p hp.2).elim fun n hn => hn.elim fun t ht => ?_
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.overlap_pi_clause hI' hI _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted (hTT.symm ▸ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.le_monomialInverted : N.chart ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart c m)) hT0b hp'.1 hp.1 ht.1 n ht.2
  have hoff1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X (N.piCoefficient * f.1) (N.piExponent + f.2) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V (N'.piCoefficient * f'.1) (N'.piExponent + f'.2) :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mul_le hXV hTcV hpi (hX'V hf'X') (hX'V (hR'X' hπ')) hf1'.1 hcπ' hff2
  have hoff2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted X' (N'.piCoefficient * f'.1) (N'.piExponent + f'.2) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted V (N.piCoefficient * f.1) (N.piExponent + f.2) :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_mul_le hX'V hT'cV hpi' (hXV hfX) (hXV (hRX hπ)) hf1.1 hcπ hff1
  have hπfX : single (N.piExponent + f.2) (N.piCoefficient * f.1) ∈ X := by
    rw [← single_mul_single]; exact X.mul_mem (hRX hπ) hfX
  have hπ'f'X' : single (N'.piExponent + f'.2) (N'.piCoefficient * f'.1) ∈ X' := by
    rw [← single_mul_single]; exact X'.mul_mem (hR'X' hπ') hf'X'
  have hVU : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D V ≤ U := fun x hx => by
    have hx2 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D V x).1 hx
    rw [hS.zeroPart_eq]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.mem_monomialInverted_zeroPart hS.ne_zero hS.single_mem (hS.ambient_eq ▸ hx2.1) hx2.2
  have hoffZ1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_zeroPart_le (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightTwoUnit_of_mem hD hu hRX) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightTwoUnit_of_mem hD hu' fun x hx => hX'V (hR'X' hx))
    (mul_ne_zero hcπ hf1.1) hπfX (mul_ne_zero hcπ' hf1'.1) (hX'V hπ'f'X') hoff1 hVU
  have hoffZ2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.piInverted_zeroPart_le (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightTwoUnit_of_mem hD hu' hR'X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightTwoUnit_of_mem hD hu fun x hx => hXV (hRX hx))
    (mul_ne_zero hcπ' hf1'.1) hπ'f'X' (mul_ne_zero hcπ hf1.1) (hXV hπfX) hoff2 hVU
  have hcc := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hkA hD hI hN.2.2.2.1 hN.2.1 hF hl
  have hcc' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hkA hD hI' hN'.2.2.2.1 hN'.2.1 hF' hl'
  refine ⟨⟨Qv, 0, hQ1.1, hQ1.2.1, hQ1.2.2.1⟩, ⟨Qv', 0, hQ2.1, hQ2.2.1, hU2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart U : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (Algebra.adjoin A
      (((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) ∪ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').constants) : Set (FractionRing A))
    ext x
    constructor
    · intro hx
      have hx2 := Algebra.mem_inf.1 hx
      have H := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.exists_eq_mul_of_mem_monomialInverted hS.ne_zero hQ1.2.1 (hS.zeroPart_eq ▸ hx2.1) hx2.2
      refine H.elim fun z hz => hz.2.elim fun M hM => ?_
      have hz1 : z ∈ (fun x => single 0 x) '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) := by
        rw [← hcc]; exact hz.1
      refine hz1.elim fun z0 hz0 => hQ1.2.2.2.2.1.elim fun x' hx' => hx'.2.elim fun s0 hs0 => ?_
      refine ⟨z0 * (x' * s0) ^ M, ?_, ?_⟩
      · refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hz0.1))
          (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ ?_ ?_) _)
        · exact Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hcc' hx'.1))
        · exact Algebra.adjoin_mono (Set.union_subset_union (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N' D F' l')) hs0.1
      · show single 0 (z0 * (x' * s0) ^ M) = x
        rw [hM, ← hz0.2, ← hs0.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.single_zero_mul, zpow_neg, zpow_natCast, inv_pow]
    · rintro ⟨y, hy, rfl⟩
      refine Algebra.mem_inf.2 ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.single_zero_mem_of_mem_adjoin (fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hcc hx)))
        (fun x hx => Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hcc' hx))) hy
  · show N.numGeneratorSets + 1 = N'.numGeneratorSets + 1
    rw [hs]
  · intro i h h'
    by_cases hi : i < N.numGeneratorSets
    · have hi' : i < N'.numGeneratorSets := hs ▸ hi
      have e1 : (⟨i, h⟩ : Fin (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).numGeneratorSets) = Fin.castSucc (⟨i, hi⟩ : Fin N.numGeneratorSets) := rfl
      have e2 : (⟨i, h'⟩ : Fin (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').numGeneratorSets) = Fin.castSucc (⟨i, hi'⟩ : Fin N'.numGeneratorSets) := rfl
      rw [e1, e2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exceptional_child_castSucc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exceptional_child_castSucc]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.idealOfSet_eq_of_mutual_mem
        (fun y hy hy1 => hS'.mem_idealOfSet_contraction_strictTransformSet hXV hfX hf'X' hf1.1 hff2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_idealOfSet_eq hTV hRT (hI.2.2.2.2.2.1 _) (hzG i hi hi'))
          (fun w hw => hR'X' (hI'.2.2.2.2.2.1 _ hw)) hy hy1)
        (fun y hy hy1 => hS.mem_idealOfSet_contraction_strictTransformSet hX'V hf'X' hfX hf1'.1 hff1
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_idealOfSet_eq hTV hR'T (hI'.2.2.2.2.2.1 _) (hzG i hi hi').symm)
          (fun w hw => hRX (hI.2.2.2.2.2.1 _ hw)) hy hy1)
    · have hiN : i = N.numGeneratorSets := by have : i < N.numGeneratorSets + 1 := h; omega
      have hiN' : i = N'.numGeneratorSets := by have : i < N'.numGeneratorSets + 1 := h'; omega
      have e1 : (⟨i, h⟩ : Fin (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).numGeneratorSets) = Fin.last N.numGeneratorSets := Fin.ext hiN
      have e2 : (⟨i, h'⟩ : Fin (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').numGeneratorSets) = Fin.last N'.numGeneratorSets := Fin.ext hiN'
      rw [e1, e2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exceptional_child_last, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.exceptional_child_last]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.idealOfSet_eq_of_mutual_mem (fun y hy hy1 => hS'.mem_idealOfSet_contraction_singleton hXV hf'X' hf1'.1 hff1 hy hy1)
        (fun y hy hy1 => hS.mem_idealOfSet_contraction_singleton hX'V hfX hf1.1 hff2 hy hy1)
  · intro D'
    by_cases hD' : D' = D
    · subst hD'
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_self, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_self]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.idealOfSet_eq_of_mutual_mem (fun y hy hy1 => hS'.mem_span_divisorContraction hXV hoff1 hy hy1) (fun y hy hy1 => hS.mem_span_divisorContraction hX'V hoff2 hy hy1)
    · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_of_ne _ _ _ _ hD', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_of_ne _ _ _ _ hD']
      have hG : N.divisorGenerators D' ⊆ N.chart := fun w hw => by
        by_cases hm : D' ∈ Dset
        · rw [hN.2.2.2.2.1 D' hm w hw]; exact N.chart.zero_mem
        · exact hI.2.2.2.2.2.2.1 D' hm hw
      have hG' : N'.divisorGenerators D' ⊆ N'.chart := fun w hw => by
        by_cases hm : D' ∈ Dset
        · rw [hN'.2.2.2.2.1 D' hm w hw]; exact N'.chart.zero_mem
        · exact hI'.2.2.2.2.2.2.1 D' hm hw
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.idealOfSet_eq_of_mutual_mem
        (fun y hy hy1 => hS'.mem_idealOfSet_contraction_strictTransformSet hXV hfX hf'X' hf1.1 hff2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_idealOfSet_eq hTV hRT hG (hdG D'))
          (fun w hw => hR'X' (hG' hw)) hy hy1)
        (fun y hy hy1 => hS.mem_idealOfSet_contraction_strictTransformSet hX'V hf'X' hfX hf1'.1 hff1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_idealOfSet_eq hTV hR'T hG' (hdG D').symm)
          (fun w hw => hRX (hG hw)) hy hy1)
  · intro D'
    exact le_antisymm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.divisorIdeal_span_le hS'.ne_zero hQ2.2.1 hU2 hS.zeroPart_le hoffZ1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.divisorIdeal_span_le hS.ne_zero hQ1.2.1 hS.zeroPart_eq hS'.zeroPart_le hoffZ2)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapChildren
