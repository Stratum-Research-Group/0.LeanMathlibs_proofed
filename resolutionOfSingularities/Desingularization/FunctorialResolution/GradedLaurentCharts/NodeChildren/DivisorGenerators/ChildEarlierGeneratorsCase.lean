import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildContractionMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildGoodTerms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildLastGeneratorCase
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildLowerPrime
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildEarlierGeneratorsCase
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.conditions_child_old_divisor (h8 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u})
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {Dset : Finset (Fin r)} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}
    {D : Fin r} (hD : D ∈ Dset) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) {F : List (FractionRing A × (Fin r → ℤ))}
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length)
    (hP : ∀ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent →
      ∀ (Q' : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q'.IsPrime],
        (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q' ↔ Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q'))
    {D' : Fin r} (hD' : D' ∉ Dset) :
    ∀ Q ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D'))).minimalPrimes,
      ¬ Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q := by
  intro Q hQ hSj
  have hQp : Q.IsPrime := hQ.1.1
  have hDD : D' ≠ D := fun h => hD' (h ▸ hD)
  have hC := hN.2.1
  have hI := hN.2.2.1
  have hFK := hN.2.2.2.1
  have hπ := hN.2.2.2.2.2.1
  have hdone := hN.2.2.2.2.2.2.2.1
  refine hπ.elim fun π₀ hπ₀ => ?_
  have hfF := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl
  have hf := hF.2.1 _ hfF
  have H := h8 k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI _ _ hf.1 hf.2.fst hf.2.snd
  have hXI := H.1
  have hRX : N.chart ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hCc := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.degreeZeroPart_child_eq h8 hkA hD hI hFK hC hF hl
  have hCX : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      (fun x => AddMonoidAlgebra.single 0 x) '' ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants : Set (FractionRing A)) := by
    rw [← hCc]; exact congrArg _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.degreeZeroPart_zeroPart D _).symm
  have hC' : ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, AddMonoidAlgebra.single 0 x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart :=
    fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hCc hx
  have hCR : ∀ x ∈ N.constants, AddMonoidAlgebra.single 0 x ∈ N.chart := fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hC hx
  have hgC := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem_chart hI hC hF hl
  have hg0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_ne_zero hI hF hl
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hmf : ∀ D ∉ Dset, (F.getD l (1, 0)).2 D = 0 := fun D' hD' => hw _ hf.2.fst _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single _ _)
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hf.1) D' hD'
  have hmf' : ∀ D ∉ Dset, (-(F.getD l (1, 0)).2) D = 0 := fun E hE => by rw [Pi.neg_apply, hmf E hE, neg_zero]
  have hτf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-(F.getD l (1, 0)).2) = 1 := by
    refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mul_neg fun D' => ?_
    by_cases h : D' ∈ Dset
    · exact Or.inl (hu D' h).1
    · exact Or.inr (hmf D' h)
  set X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 with hXdef
  have hgX : AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1 ∈ X := hRX hf.2.fst
  have htp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 ∈ X := hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu hmf)
  have htp' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-(F.getD l (1, 0)).2) ∈ X := hRX (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.tauTwist_mem hu hmf')
  have hsg : (AddMonoidAlgebra.single 0 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      (AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD _ _ hl, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
  set S := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 (N.divisorGenerators D') with hSdef
  set J' := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D')) with hJ'def
  have hJ : ∀ y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, y ∈ J' ↔ (AddMonoidAlgebra.single 0 (y : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ r) ∈ S := by
    intro y
    rw [hJ'def, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.divisor_child_of_ne _ _ _ _ hDD, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_contraction_contraction_iff _ _ _ _ hC']
    exact ⟨fun h => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_strictTransformSet_of_mem_idealOfSet hgX h, fun h => Ideal.subset_span h⟩
  let g' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l hgC⟩
  let ι := Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l)
  have hsatg : ∀ (y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) (n : ℕ), y * g' ^ n ∈ J' → y ∈ J' := by
    intro y n hy
    rw [hJ] at hy ⊢
    obtain ⟨-, M, z, hz, he⟩ := hy
    refine ⟨(hC' y.1 y.2).1, M + 2 * n, (⟨_, X.pow_mem htp' n⟩ : X) • z, Submodule.smul_mem _ _ hz, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, ← he]
    have e1 : ((y * g' ^ n : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) : FractionRing A) = (y : FractionRing A) * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) ^ n := by
      simp [g']
    rw [e1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.single_zero_mul_pow, hsg]
    calc _ = AddMonoidAlgebra.single 0 (y : FractionRing A) *
          (AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1) ^ (M + 2 * n) *
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (F.getD l (1, 0)).2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist N.weightTwoCoefficients (-(F.getD l (1, 0)).2)) ^ n := by rw [hτf, one_pow, mul_one]
      _ = _ := by ring
  have hgQ : g' ∉ Q := by
    intro hgq
    obtain ⟨y, hy, m, hm⟩ := Ideal.iUnion_minimalPrimes.subset (Set.mem_biUnion hQ hgq)
    rw [mul_pow, mul_comm] at hm
    exact hy ⟨m, hsatg _ m hm⟩
  have hQc : (Q.comap ι).IsPrime := Ideal.IsPrime.comap ι
  set Jp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction N (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet N.chart (N.divisorGenerators D')) with hJpdef
  have hJp : Jp ≤ Q.comap ι := by
    intro x hx
    rw [hJpdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap N hCR, Ideal.mem_comap] at hx
    rw [Ideal.mem_comap]
    apply hQ.1.2
    rw [hJ]
    refine ⟨hRX (hCR x.1 x.2), 0, _, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_span_of_mem_idealOfSet hRX hx, ?_⟩
    rw [pow_zero, mul_one]; rfl
  obtain ⟨Q₀, hQ₀, hQ₀le⟩ := Ideal.exists_minimalPrimes_le hJp
  have hQ₀p : Q₀.IsPrime := hQ₀.1.1
  have hπ₀Q₀ : π₀ ∉ Q₀ := fun h => hdone D' hD' Q₀ hQ₀ ((hπ₀.2 Q₀).2 h)
  have hic := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.isIntegrallyClosed_chart hI hFK hC
  have hG : {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F} ⊆ (N.constants : Set (FractionRing A)) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have hp' := hF.2.1 p hp
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hC (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squareNorm_mem hI hp'.1 hp'.2.fst)
  have hloc : ∀ y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, ∃ t : N.constants, t ∉ Q.comap ι ∧ ∃ w : N.constants,
      (t : FractionRing A) * (y : FractionRing A) = w := by
    intro y
    obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.exists_pow_mul_mem_of_mem_normalizedBlowup hic hG hgC hg0 y.2
    refine ⟨⟨_, hgC⟩ ^ M, fun ht => hgQ (hQp.mem_of_pow_mem M ?_), ⟨_, hM⟩, by simp⟩
    rw [Ideal.mem_comap, map_pow] at ht
    exact ht
  have hP0p := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime_isPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) Q hloc hQ₀le
  have hP0le := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime_le (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) Q hloc hQ₀le
  have hJP : J' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) Q Q₀ hloc := by
    intro y hy
    rw [hJ] at hy
    obtain ⟨-, M, z, hz, he⟩ := hy
    have hz' : (AddMonoidAlgebra.single 0 ((y : FractionRing A) * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) ^ M) :
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ Submodule.span X {w | w ∈ N.divisorGenerators D' ∧ w ∈ X} := by
      have h1 := Submodule.smul_mem _ (⟨_, X.mul_mem (X.pow_mem hgX M) (X.pow_mem htp M)⟩ : X) hz
      rw [Subalgebra.smul_def, smul_eq_mul, ← he] at h1
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.single_zero_mul_pow, hsg]
      convert h1 using 1
      ring
    have hcl := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.exists_square_decomposition hRX hXI.1 hI.1 hu hw (hI.2.2.2.2.2.2.1 D' hD') (hI.2.2.2.2.1 D' hD') hz'
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single 0 _)
    have key : ∀ t ∈ AddSubmonoid.closure {t | _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.IsSquareDecomposable X N.chart (N.divisorGenerators D') t},
        ∃ h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r t ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants,
          (⟨_, h⟩ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.extendedPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) Q Q₀ hloc := by
      intro t ht
      induction ht using AddSubmonoid.closure_induction with
      | mem t ht =>
        obtain ⟨htX, ht0, α, β, hαX, hα0, hβR, hβ0, hβI, hsq⟩ := ht
        have htC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r t ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants :=
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCX (by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.eq_single_augmentation ht0]; exact htX)
        have hαC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r α ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants :=
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCX (by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.eq_single_augmentation hα0]; exact hαX)
        have hβC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r β ∈ N.constants := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hC (by rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.eq_single_augmentation hβ0]; exact hβR)
        have hβJ : (⟨_, hβC⟩ : N.constants) ∈ Jp := by
          rw [hJpdef, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartContraction_eq_comap N hCR, Ideal.mem_comap]
          have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero hCR ⟨_, hβC⟩ = ⟨β, hβR⟩ := Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.eq_single_augmentation hβ0).symm
          rw [e]; exact hβI
        have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_extendedPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) Q hloc (hQ₀.1.2 hβJ)
        refine ⟨htC, hP0p.mem_of_pow_mem 2 ?_⟩
        have e2 : (⟨_, htC⟩ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ^ 2 = ⟨_, hαC⟩ * ι ⟨_, hβC⟩ := by
          apply Subtype.ext
          simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul]
          rw [← map_pow, hsq, map_mul]; rfl
        rw [e2]; exact Ideal.mul_mem_left _ _ h1
      | zero =>
        have h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r 0 ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := by
          rw [map_zero]; exact zero_mem _
        refine ⟨h0, ?_⟩
        have e : (⟨_, h0⟩ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) = 0 := Subtype.ext (map_zero _)
        rw [e]; exact zero_mem _
      | add a b _ _ ha hb =>
        obtain ⟨ha1, ha2⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        have hab : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r (a + b) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := by
          rw [map_add]; exact add_mem ha1 hb1
        refine ⟨hab, ?_⟩
        have e : (⟨_, hab⟩ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) = ⟨_, ha1⟩ + ⟨_, hb1⟩ := Subtype.ext (map_add _ _ _)
        rw [e]; exact add_mem ha2 hb2
    obtain ⟨h1, h2⟩ := key _ hcl
    have e : (⟨_, h1⟩ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) = y * g' ^ M := by
      apply Subtype.ext
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single, Subalgebra.coe_mul, SubmonoidClass.coe_pow]; rfl
    rw [e] at h2
    rcases hP0p.mem_or_mem h2 with h | h
    · exact h
    · exact absurd (hP0le (hP0p.mem_of_pow_mem M h)) hgQ
  have hle := hQ.2 ⟨hP0p, hJP⟩ hP0le
  exact hπ₀Q₀ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.mem_of_mem_extendedPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) Q hloc hQ₀le (hle ((hP π₀ hπ₀.1 Q).1 hSj)))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.conditions_child_nearPi (h8 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u})
    (hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {Dset : Finset (Fin r)} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}
    {D : Fin r} (hD : D ∈ Dset) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) {F : List (FractionRing A × (Fin r → ℤ))}
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length)
    (hP : ∀ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent →
      ∀ (Q' : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q'.IsPrime],
        (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q' ↔ Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q') ∧
        ∀ y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, (y : FractionRing A) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1 → y ∈ Q' →
          Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q') :
    ∀ D' ∉ Dset.erase D, ∀ Q ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.constantContraction (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D'))).minimalPrimes,
      ¬ Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q := by
  intro D' hD'
  by_cases h : D' = D
  · rw [h]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.conditions_child_new_divisor h8 hkA hD hN hF hl (fun π₀ h Q' _ => (hP π₀ h Q').1)
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.conditions_child_old_divisor h8 hkA hD hN hF hl (fun π₀ h Q' _ => (hP π₀ h Q').1)
      (fun hm => hD' (Finset.mem_erase.2 ⟨h, hm⟩))

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildEarlierGeneratorsCase
