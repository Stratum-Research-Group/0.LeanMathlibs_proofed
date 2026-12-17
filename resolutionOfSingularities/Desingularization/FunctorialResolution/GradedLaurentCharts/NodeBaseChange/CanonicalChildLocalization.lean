import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.OverlapWeights
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildLocalization
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_localization_agrees {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
    {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (φ₁ φ₂ : FractionRing A →+* FractionRing A') (B : Set (FractionRing A'))
    {Dset : Finset (Fin r)} {D : Fin r} (hD : D ∈ Dset) (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators) (hI' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N'.chart N'.generatorSets N'.piCoefficient N'.piExponent N'.weightTwoCoefficients Dset N'.divisorGenerators)
    {F F' : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) (hF' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N'.chart N'.weightTwoCoefficients D F')
    {l l' : ℕ} (hl : l < F.length) (hl' : l' < F'.length)
    (hSet : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ChildOverlapSetup φ₁ φ₂ B D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N'.chart (F'.getD l' (1, 0)).1 (F'.getD l' (1, 0)).2) (F.getD l (1, 0)).1 (F'.getD l' (1, 0)).1
      (F.getD l (1, 0)).2 (F'.getD l' (1, 0)).2 (Algebra.adjoin k (φ₁ '' (N.constants : Set (FractionRing A)) ∪ B))
      (Algebra.adjoin k (φ₂ '' (N'.constants : Set (FractionRing A)) ∪ B)))
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (hFK : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField N.chart) (hFK' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField N'.chart)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A)))
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (N'.constants : Set (FractionRing A))) :
    (∃ (c : (FractionRing A')) (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ∧
    Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').chart) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
    (∃ (c : (FractionRing A')) (m : Fin r → ℤ), c ≠ 0 ∧ AddMonoidAlgebra.single m c ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').chart ∧
    Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').chart) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m})) ∧
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').chart)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) =
    (fun x => AddMonoidAlgebra.single 0 x) ''
      (Algebra.adjoin k ((φ₁ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A))) ∪ φ₂ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').constants : Set (FractionRing A)) ∪ B) : Set (FractionRing A')) := by
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  have hf' := hF'.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F' (1, 0) hl')
  have H := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI _ _ hf.1 hf.2.fst hf.2.snd
  have H' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant k (FractionRing A) r N'.chart N'.numGeneratorSets N'.generatorSets N'.piCoefficient N'.piExponent N'.weightTwoCoefficients Dset N'.divisorGenerators D hD hI' _ _ hf'.1
    hf'.2.fst hf'.2.snd
  have hbc1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_zeroPart H.1.1 D
  have hbc2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').chart =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N'.chart (F'.getD l' (1, 0)).1 (F'.getD l' (1, 0)).2)) :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_zeroPart H'.1.1 D
  have Z1 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2))) :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) = (fun x => single 0 x) ''
        (Algebra.adjoin k (φ₁ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) ∪ B) : Set (FractionRing A')) := by
    rw [← hbc1]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.degreeZeroPart_baseChange (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded H.1.1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hkA hD hI hFK hC hF hl)
  have Z2 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N'.chart (F'.getD l' (1, 0)).1 (F'.getD l' (1, 0)).2))) :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) = (fun x => single 0 x) ''
        (Algebra.adjoin k (φ₂ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').constants : Set (FractionRing A)) ∪ B) : Set (FractionRing A')) := by
    rw [← hbc2]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.degreeZeroPart_baseChange (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded H'.1.1) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant hkA hD hI' hFK' hC' hF' hl')
  obtain ⟨Qv, Qv', hS1, hS2, -, -, ⟨x', hx', s, hs, hQ⟩, -⟩ := hSet
  rw [hbc1, hbc2]
  refine ⟨⟨Qv, 0, hS1.ne_zero, hS1.single_mem_zeroPart, hS1.zeroPart_eq⟩, ⟨Qv', 0, hS2.ne_zero, hS2.single_mem_zeroPart, hS2.zeroPart_eq⟩, ?_⟩
  set T := Algebra.adjoin k (φ₁ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) ∪
    φ₂ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').constants : Set (FractionRing A)) ∪ B) with hT
  have hT1 : Algebra.adjoin k (φ₁ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) ∪ B) ≤ T :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_left)
  have hT2 : Algebra.adjoin k (φ₂ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').constants : Set (FractionRing A)) ∪ B) ≤ T :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ Set.subset_union_right)
  have hCb : Algebra.adjoin k ((Algebra.adjoin k (φ₁ '' (N.constants : Set (FractionRing A)) ∪ B) : Set (FractionRing A')) ∪
      Algebra.adjoin k (φ₂ '' (N'.constants : Set (FractionRing A)) ∪ B)) ≤ T := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · refine le_trans (Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono ?_))) hT1
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l
    · refine le_trans (Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono ?_))) hT2
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N' D F' l'
  ext y
  constructor
  · intro hy
    have hyU : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)))
        Qv 0 := hS1.zeroPart_eq ▸ hy.1
    obtain ⟨z, hz, M, rfl⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.exists_eq_mul_of_mem_monomialInverted hS1.ne_zero hS1.single_mem_zeroPart hyU hy.2
    have hz' : z ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1
        (F.getD l (1, 0)).2))) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) := hz
    rw [Z1] at hz'
    obtain ⟨z₀, hz₀, rfl⟩ := hz'
    have hx₀ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_constants_of_single_mem Z2 hx'
    refine ⟨z₀ * (x' * s) ^ M, T.mul_mem (hT1 hz₀) (T.pow_mem (T.mul_mem (hT2 hx₀) (hCb hs)) M), ?_⟩
    show (single 0 (z₀ * (x' * s) ^ M) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) = single 0 z₀ * single 0 (Qv ^ (-(M : ℤ)))
    rw [zpow_neg, zpow_natCast, ← inv_pow, hQ, single_mul_single, add_zero]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
    have hy2 : y ∈ Algebra.adjoin k
        ((Algebra.adjoin k (φ₁ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) ∪ B) : Set (FractionRing A')) ∪
          Algebra.adjoin k (φ₂ '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N' D F' l').constants : Set (FractionRing A)) ∪ B)) := by
      refine (Algebra.adjoin_le ?_) hy
      refine Set.union_subset (Set.union_subset ?_ ?_) ?_
      · exact fun x hx => Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
      · exact fun x hx => Algebra.subset_adjoin (Or.inr (Algebra.subset_adjoin (Or.inl hx)))
      · exact fun x hx => Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hx)))
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_of_mem_adjoin (fun x hx => Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_of_mem_constants Z1 hx)))
      (fun x hx => Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_of_mem_constants Z2 hx))) hy2

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildLocalization
