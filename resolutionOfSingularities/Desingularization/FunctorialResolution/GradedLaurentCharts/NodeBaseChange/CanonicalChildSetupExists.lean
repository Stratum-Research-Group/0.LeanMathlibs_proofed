import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetupExists
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_setup_exists {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
    {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (φ₁ φ₂ : FractionRing A →+* FractionRing A') (B : Set (FractionRing A'))
    {Dset : Finset (Fin r)} {D : Fin r} (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators) (hI' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N'.chart N'.generatorSets N'.piCoefficient N'.piExponent N'.weightTwoCoefficients Dset N'.divisorGenerators)
    {F F' : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) (hF' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N'.chart N'.weightTwoCoefficients D F')
    {l l' : ℕ} (hl : l < F.length) (hl' : l' < F'.length)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A)))
    (hC' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' (N'.constants : Set (FractionRing A)))
    (hCan : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N N') :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ChildOverlapSetup φ₁ φ₂ B D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N'.chart (F'.getD l' (1, 0)).1 (F'.getD l' (1, 0)).2) (F.getD l (1, 0)).1 (F'.getD l' (1, 0)).1
      (F.getD l (1, 0)).2 (F'.getD l' (1, 0)).2 (Algebra.adjoin k (φ₁ '' (N.constants : Set (FractionRing A)) ∪ B))
      (Algebra.adjoin k (φ₂ '' (N'.constants : Set (FractionRing A)) ∪ B)) := by
  obtain ⟨⟨c, m, hc, hm, hO1⟩, ⟨c', m', hc', hm', hO2⟩, hsep, -, -, -, -, ⟨ψ, hψ, hfl⟩, ⟨ψ', hψ', hfl'⟩⟩ := hCan
  have hfF := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl
  have hfF' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F' (1, 0) hl'
  obtain ⟨ha₁, hf₁R, hf₁T⟩ := hF.2.1 _ hfF
  obtain ⟨ha₂, hf₂R, hf₂T⟩ := hF'.2.1 _ hfF'
  generalize F.getD l (1, 0) = p at ha₁ hf₁R hf₁T ⊢
  generalize F'.getD l' (1, 0) = p' at ha₂ hf₂R hf₂T ⊢
  obtain ⟨a₁, μ⟩ := p
  obtain ⟨a₂, μ'⟩ := p'
  dsimp only at ha₁ hf₁R hf₁T ha₂ hf₂R hf₂T ⊢
  have hR := hI.1
  have hRn := hI.2.1
  have hR' := hI'.1
  have hRn' := hI'.2.1
  have hψΨ : ∀ x : N.chart, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
    fun x => (hψ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap φ₁ _)
  have hψΨ' : ∀ x : N'.chart, ((ψ' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := fun x => (hψ' x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_eq_coefficientMap φ₂ _)
  have hfg := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.oddIdeal_baseChange_fg hR hRn D ψ hψΨ
  have hfg' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.oddIdeal_baseChange_fg hR' hRn' D ψ' hψΨ'
  have hTT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart) c m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) c' m' := by
    show Algebra.adjoin k _ = Algebra.adjoin k _
    rw [← hO1, ← hO2]
  have hT0 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart) c m) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) =
      (fun x => single 0 x) '' (Algebra.adjoin k ((Algebra.adjoin k (φ₁ '' (N.constants : Set (FractionRing A)) ∪ B) :
        Set (FractionRing A')) ∪ Algebra.adjoin k (φ₂ '' (N'.constants : Set (FractionRing A)) ∪ B)) : Set (FractionRing A')) := by
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart) c m =
        Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) := hO1.symm
    rw [e, hsep, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.adjoin_union_image_eq]
  have hT0' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) c' m') : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) =
      (fun x => single 0 x) '' (Algebra.adjoin k ((Algebra.adjoin k (φ₂ '' (N'.constants : Set (FractionRing A)) ∪ B) :
        Set (FractionRing A')) ∪ Algebra.adjoin k (φ₁ '' (N.constants : Set (FractionRing A)) ∪ B)) : Set (FractionRing A')) := by
    rw [← hTT, hT0, Set.union_comm]
  have hCb := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.degreeZeroPart_baseChange (φ := φ₁) (B := B) hR hC
  have hCb' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.degreeZeroPart_baseChange (φ := φ₂) (B := B) hR' hC'
  have hu := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.weightTwoUnits_baseChange (φ := φ₁) (B := B) hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.weightTwoUnits_baseChange (φ := φ₂) (B := B) hI'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw : ∀ {b : FractionRing A'} {w : Fin r → ℤ}, b ≠ 0 → single w b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart → ∀ D ∉ Dset, w D = 0 :=
    fun hb h => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.weight_support_baseChange hR hI.2.2.2.2.2.2.2.2.2.2.1 hb h
  have hw' : ∀ {b : FractionRing A'} {w : Fin r → ℤ}, b ≠ 0 → single w b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart → ∀ D ∉ Dset, w D = 0 :=
    fun hb h => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.weight_support_baseChange hR' hI'.2.2.2.2.2.2.2.2.2.2.1 hb h
  have hf₁ : (single μ (φ₁ a₁) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart := by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hf₁R
  have hf₂ : (single μ' (φ₂ a₂) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart := by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hf₂R
  have ha₁' : φ₁ a₁ ≠ 0 := (map_ne_zero φ₁).2 ha₁
  have ha₂' : φ₂ a₂ ≠ 0 := (map_ne_zero φ₂).2 ha₂
  have hft := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.traceIdeal_transfer (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.isGradedSubalgebra_baseChange hR) hfg hc hm hc' hm' hTT
  have hft' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.traceIdeal_transfer (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.isGradedSubalgebra_baseChange hR') hfg' hc' hm' hc hm hTT.symm
  obtain ⟨M, y, hy, hye⟩ := hft (ψ' ⟨_, hf₂R⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_traceIdeal N'.chart D φ₂ B hR' ψ' hψΨ' _ hf₂T)
  obtain ⟨M', y', hy', hye'⟩ := hft' (ψ ⟨_, hf₁R⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_traceIdeal N.chart D φ₁ B hR ψ hψΨ _ hf₁T)
  have he := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_traceBlowupChart (μ := μ) (a := φ₁ a₁) hy (by rw [← hye, hψΨ', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single])
  have he' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.single_mem_traceBlowupChart (μ := μ') (a := φ₂ a₂) hy' (by rw [← hye', hψΨ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single])
  obtain ⟨Qv, hQne, hQX, hU, hV, ⟨x', hx', s, hs, hQi⟩, hff⟩ :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constant_side_conditions hu hu' hw hw' hCb hCb' hc hm hc' hm' hTT hT0 ha₁' hf₁ ha₂' hf₂ hft he he'
  obtain ⟨Qv', hQne', hQX', hU', hV', ⟨x₂, hx₂, s₂, hs₂, hQi'⟩, hff'⟩ :=
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.constant_side_conditions hu' hu hw' hw hCb' hCb hc' hm' hc hm hTT.symm hT0' ha₂' hf₂ ha₁' hf₁ hft' he' he
  have htc : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart) (φ₁ a₁) μ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart a₁ μ) :=
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_traceBlowupChart hR hRn D a₁ μ ψ hψ hfl).symm
  have htc' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) (φ₂ a₂) μ' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N'.chart a₂ μ') :=
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_traceBlowupChart hR' hRn' D a₂ μ' ψ' hψ' hfl').symm
  rw [htc] at hQX hx₂
  rw [htc'] at hQX' hx'
  rw [htc, htc'] at hU hV hff hU' hV' hff'
  rw [Set.union_comm] at hU' hV' hff' hs₂
  exact ⟨Qv, Qv', ⟨hQne, hQX, hV, hU⟩, ⟨hQne', hQX', hV', hU'⟩, hff, hff', ⟨x', hx', s, hs, hQi⟩,
    ⟨x₂, hx₂, s₂, hs₂, hQi'⟩⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetupExists
