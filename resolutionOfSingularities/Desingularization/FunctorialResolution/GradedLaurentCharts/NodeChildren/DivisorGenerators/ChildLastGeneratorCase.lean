import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildContractionMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildGoodTerms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiAvoidsMinimalPrimes
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildLastGeneratorCase
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.single_zero_mul_pow (a b : FractionRing A) (n : ℕ) :
    (AddMonoidAlgebra.single 0 (a * b ^ n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      AddMonoidAlgebra.single 0 a * (AddMonoidAlgebra.single 0 b) ^ n := by
  rw [single_pow, smul_zero, single_mul_single, add_zero]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.conditions_child_new_divisor (h8 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u})
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {Dset : Finset (Fin r)} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}
    {D : Fin r} (hD : D ∈ Dset) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) {F : List (FractionRing A × (Fin r → ℤ))}
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length)
    (hP : ∀ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent →
      ∀ (Q' : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q'.IsPrime],
        (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q' ↔ Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q')) :
    ∀ Q ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D))).minimalPrimes,
      ¬ Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q := by
  intro Q hQ hSj
  have hQp : Q.IsPrime := hQ.1.1
  have hC := hN.2.1
  have hI := hN.2.2.1
  have hFK := hN.2.2.2.1
  have hπ := hN.2.2.2.2.2.1
  refine hπ.elim fun π₀ hπ₀ => ?_
  have hfF := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl
  have hf := hF.2.1 _ hfF
  have H := h8 k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI _ _ hf.1 hf.2.fst hf.2.snd
  have hXI := H.1
  have hcX := hXI.2.2.2.2.2.2.2.1
  have hπX := hXI.2.2.2.2.2.2.2.2.1
  have huX := (hXI.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD).2.2.2
  have hRX : N.chart ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hCc := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq h8 hkA hD hI hFK hC hF hl
  have hC' : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart :=
    fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hCc hx
  have hgC := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem_chart hI hC hF hl
  have hg0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_ne_zero hI hF hl
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hcπ := hI.2.2.2.2.2.2.2.1
  have hπR := hI.2.2.2.2.2.2.2.2.1
  have hmπ : ∀ D ∉ Dset, N.piExponent D = 0 := fun D' hD' => hw _ hπR N.piExponent (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single _ _)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hcπ) D' hD'
  have hmf : ∀ D ∉ Dset, (F.getD l (1, 0)).2 D = 0 := fun D' hD' => hw _ hf.2.fst _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single _ _)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hf.1) D' hD'
  have hneg : ∀ {m : Fin r → ℤ}, (∀ D ∉ Dset, m D = 0) → ∀ D ∉ Dset, (-m) D = 0 :=
    fun hm D' hD' => by simp [hm D' hD']
  have hor : ∀ {m : Fin r → ℤ}, (∀ D ∉ Dset, m D = 0) → ∀ D', N.weightTwoCoefficients D' ≠ 0 ∨ m D' = 0 := by
    intro m hm D'
    by_cases hD' : D' ∈ Dset
    · exact Or.inl (hu D' hD').1
    · exact Or.inr (hm D' hD')
  set X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 with hXdef
  let T : X := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients N.piExponent * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2,
    X.mul_mem (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu hmπ)) (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu hmf))⟩
  let T' : X := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-N.piExponent) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-(F.getD l (1, 0)).2),
    X.mul_mem (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu (hneg hmπ))) (hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu (hneg hmf)))⟩
  have hTT : T * T' = 1 := Subtype.ext (by
    show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients N.piExponent * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-N.piExponent) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-(F.getD l (1, 0)).2)) = 1
    calc _ = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients N.piExponent * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-N.piExponent)) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-(F.getD l (1, 0)).2)) := by ring
      _ = 1 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mul_neg (hor hmπ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mul_neg (hor hmf), mul_one])
  let g' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l hgC⟩
  let ι := Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l)
  have hsat : ∀ (y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) (n : ℕ),
      y * (ι π₀ * g') ^ n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D)) →
      y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D)) := by
    intro y n hy
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_self, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_contraction_divisorContraction_iff _ _ _ _ hC'] at hy ⊢
    have hw0 : AddMonoidAlgebra.single 0 (y : FractionRing A) * (T : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ n ∈ X :=
      X.mul_mem (hC' y.1 y.2).1 (X.pow_mem T.2 n)
    have e : (⟨AddMonoidAlgebra.single 0 ((y * (ι π₀ * g') ^ n : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) : FractionRing A),
        (hC' _ (y * (ι π₀ * g') ^ n).2).1⟩ : X) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπX ^ (2 * n) * ⟨_, hw0⟩ := by
      refine Subtype.ext ?_
      show (AddMonoidAlgebra.single 0 ((y * (ι π₀ * g') ^ n : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) : FractionRing A) :
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπX ^ (2 * n) * ⟨_, hw0⟩ : X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)
      have e1 : ((y * (ι π₀ * g') ^ n : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) : FractionRing A) =
          (y : FractionRing A) * ((π₀ : FractionRing A) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) ^ n := by
        simp [g', ι]
      have e2 : (AddMonoidAlgebra.single 0 ((π₀ : FractionRing A) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) :
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = (AddMonoidAlgebra.single (N.piExponent + (F.getD l (1, 0)).2)
            (N.piCoefficient * (F.getD l (1, 0)).1)) ^ 2 * (T : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) := by
        have h1 : (AddMonoidAlgebra.single 0 (π₀ : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
            (AddMonoidAlgebra.single N.piExponent N.piCoefficient) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients N.piExponent := by
          rw [hπ₀.1]; unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm; rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
        have h2 : (AddMonoidAlgebra.single 0 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
            (AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 := by
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
        have h3 : (AddMonoidAlgebra.single (N.piExponent + (F.getD l (1, 0)).2) (N.piCoefficient * (F.getD l (1, 0)).1) :
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = AddMonoidAlgebra.single N.piExponent N.piCoefficient *
              AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1 := by rw [single_mul_single]
        have h4 : (AddMonoidAlgebra.single 0 ((π₀ : FractionRing A) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) :
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = AddMonoidAlgebra.single 0 (π₀ : FractionRing A) *
              AddMonoidAlgebra.single 0 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) := by rw [single_mul_single, add_zero]
        rw [h4, h1, h2, h3]
        show _ = _ * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients N.piExponent * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2)
        ring
      rw [e1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.single_zero_mul_pow, e2]
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement]
      ring
    rw [e] at hy
    have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_of_pow_mul_mem hcX hπX huX (2 * n) _ hy
    have e3 : (⟨AddMonoidAlgebra.single 0 (y : FractionRing A), (hC' y.1 y.2).1⟩ : X) = ⟨_, hw0⟩ * T' ^ n := by
      refine Subtype.ext ?_
      show (AddMonoidAlgebra.single 0 (y : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
        ((⟨_, hw0⟩ * T' ^ n : X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      rw [mul_assoc, ← mul_pow]
      have := congrArg Subtype.val hTT
      simp only [Subalgebra.coe_mul, OneMemClass.coe_one] at this
      rw [this, one_pow, mul_one]
    rw [e3]
    exact Ideal.mul_mem_right _ _ h1
  have hx : ι π₀ * g' ∈ Q := Q.mul_mem_right _ ((hP π₀ hπ₀.1 Q).1 hSj)
  obtain ⟨y, hy, m, hm⟩ := Ideal.iUnion_minimalPrimes.subset (Set.mem_biUnion hQ hx)
  rw [mul_pow, mul_comm] at hm
  exact hy ⟨m, hsat _ m hm⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildLastGeneratorCase
