import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildOffZeroClause
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.conditions_child_awayFromPi (h8 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u})
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {Dset : Finset (Fin r)}
    {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} (hD : D ∈ Dset) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N)
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length)
    (hmono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom) (hDom' : Dom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants)
    (hP : ∀ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent →
      ∀ (Q' : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q'.IsPrime],
        (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q' ↔ Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q') ∧
        ∀ y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, (y : FractionRing A) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1 → y ∈ Q' →
          Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q') :
    ∀ D' : Fin r, ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q.IsPrime],
      ¬ Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q →
      (CI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants (cidx D') ≤ Q ↔
        (if D' ∈ Dset.erase D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l)
            (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piCoefficient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piExponent)
          else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D'))) ≤ Q) := by
  intro D' Q' hQ' hSj
  have hDomN := hN.1
  have hC := hN.2.1
  have hI := hN.2.2.1
  have hFK := hN.2.2.2.1
  have hπex := hN.2.2.2.2.2.1
  have hoff := hN.2.2.2.2.2.2.1
  refine hπex.elim fun π₀ hπ => ?_
  have hπ₀ := hπ.1
  have hπQ := hπ.2
  have hle := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l
  have hPQ := hP π₀ hπ₀ Q'
  have hπ' : Subalgebra.inclusion hle π₀ ∉ Q' := fun h => hSj (hPQ.1.2 h)
  have hgC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1 ∈ N.constants := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem_chart hI hC hF hl
  let g' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := ⟨_, hle hgC⟩
  have hgQ : g' ∉ Q' := fun h => hπ' (hPQ.2 g' rfl h)
  haveI hQp : (Q'.comap (Subalgebra.inclusion hle)).IsPrime := Ideal.comap_isPrime _ _
  have hπQ' : π₀ ∉ Q'.comap (Subalgebra.inclusion hle) := hπ'
  have hSjQ : ¬ Sj.map (algebraMap A N.constants) ≤ Q'.comap (Subalgebra.inclusion hle) :=
    fun h => hπQ' ((hπQ _).1 h)
  have hm : CI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants (cidx D') ≤ Q' ↔ CI N.constants (cidx D') ≤ Q'.comap (Subalgebra.inclusion hle) := by
    rw [hmono N.constants _ hDomN hDom' hle (cidx D') Q', Ideal.map_le_iff_le_comap]
  rw [hm, hoff D' _ hSjQ]
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  have hC' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq h8 hkA hD hI hFK hC hF hl
  have hI' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.iteratedInversionInvariant_child h8 hD hI hF hl
  have H := h8 k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI _ _ hf.1 hf.2.fst hf.2.snd
  have hCX : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set _) := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.degreeZeroPart_zeroPart D]; exact hC'
  let pX : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := Subalgebra.inclusion hle π₀ * g'
  have hpX : AddMonoidAlgebra.single 0 (pX : FractionRing A) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients (N.piCoefficient * (F.getD l (1, 0)).1) (N.piExponent + (F.getD l (1, 0)).2) := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_child_eq hI hπ₀ hF hl]; rfl
  have hpXQ : pX ∉ Q' := fun h => (hQ'.mem_or_mem h).elim hπ' hgQ
  have hp' : AddMonoidAlgebra.single 0 ((pX ^ 2 : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) : FractionRing A) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piCoefficient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piExponent := by
    show _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients ((N.piCoefficient * (F.getD l (1, 0)).1) ^ 2 * N.weightTwoCoefficients D ^ (-((N.piExponent + (F.getD l (1, 0)).2) D)))
      (2 • (N.piExponent + (F.getD l (1, 0)).2) - ((N.piExponent + (F.getD l (1, 0)).2) D) • (2 • Pi.single D 1))
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_quotient, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_child_eq hI hπ₀ hF hl]; rfl
  have hp'Q : pX ^ 2 ∉ Q' := fun h => hpXQ (hQ'.mem_of_pow_mem 2 h)
  have hpar : ∀ E (hE : E ∈ Dset), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal E N.chart N.piCoefficient N.piExponent) ≤ Q'.comap (Subalgebra.inclusion hle) ↔
      (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.inv_weightTwo_mem_chart hC hI hE⟩ : N.constants) ∈ Q'.comap (Subalgebra.inclusion hle) := by
    intro E hE
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap N (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx)]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.comap_divisorIdeal_eq hC hI hE hπ₀ _ hπQ' _ rfl
  by_cases hDD : D' = D
  · rw [hDD, if_pos hD, if_neg (fun h => (Finset.mem_erase.1 h).1 rfl), hpar D hD,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.mem_contraction_child_divisor_self (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC' hx) (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hCX hx),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.comap_divisorIdeal_eq hCX H.1 hD hpX Q' hpXQ ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.inv_weightTwo_mem_chart hCX H.1 hD⟩ rfl]
    exact Iff.rfl
  · by_cases hD'S : D' ∈ Dset
    · have hE : D' ∈ Dset.erase D := Finset.mem_erase.2 ⟨hDD, hD'S⟩
      rw [if_pos hD'S, if_pos hE, hpar D' hD'S, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap _ (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC' hx),
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.comap_divisorIdeal_eq hC' hI' hE hp' Q' hp'Q ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.inv_weightTwo_mem_chart hC' hI' hE⟩ rfl]
      exact Iff.rfl
    · rw [if_neg hD'S, if_neg (fun h => hD'S (Finset.mem_of_mem_erase h)),
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap N (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx),
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.mem_contraction_child_divisor_of_ne hDD (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC' hx) (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hCX hx)]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.contraction_le_iff_of_ne hI hC hF hl H.1.1 hCX hD'S Q' g' rfl hgQ

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildOffZeroClause
