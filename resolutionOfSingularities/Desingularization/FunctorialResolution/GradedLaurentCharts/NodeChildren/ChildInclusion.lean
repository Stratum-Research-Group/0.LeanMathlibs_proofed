import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealCosupport
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildInclusion
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_eq_inclusion_comp {C C' : Subalgebra A (FractionRing A)} (h : C ≤ C') :
    algebraMap A C' = (Subalgebra.inclusion h : C →+* C').comp (algebraMap A C) :=
  RingHom.ext fun _ => Subtype.ext rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion {C C' : Subalgebra A (FractionRing A)} (h : C ≤ C') (J : Ideal A) (Q' : Ideal C') :
    J.map (algebraMap A C') ≤ Q' ↔ J.map (algebraMap A C) ≤ Q'.comap (Subalgebra.inclusion h : C →+* C') := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_eq_inclusion_comp h, ← Ideal.map_map, Ideal.map_le_iff_le_comap]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.comap_comap_inclusion {C C' : Subalgebra A (FractionRing A)} (h : C ≤ C') (Q' : Ideal C') :
    (Q'.comap (Subalgebra.inclusion h : C →+* C')).comap (algebraMap A C) = Q'.comap (algebraMap A C') := by
  rw [Ideal.comap_comap, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_eq_inclusion_comp h]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.augmentation_mul_inv_mem_child {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r}
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set _))
    (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r}
    (hz : z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients p.1 p.2) '' {p | p ∈ F})) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r z * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1)⁻¹ ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.div_mem_child_chart N D F l (List.mem_map.2 ⟨p, hp, rfl⟩)
  | zero => rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx =>
    have ha : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := a.2
    rw [hC] at ha
    obtain ⟨c, hc, hca⟩ := ha
    have hca' : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = AddMonoidAlgebra.single 0 c := hca.symm
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hca', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single, mul_assoc]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l hc) hx

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squareNorm_pow {τ : Fin r → FractionRing A} {c π₀ : FractionRing A} {m : Fin r → ℤ}
    (h : AddMonoidAlgebra.single 0 π₀ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m) (M : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c ^ M) (M • m) = AddMonoidAlgebra.single 0 (π₀ ^ M) := by
  have h' := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) h
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm at h' ⊢
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at h'
  rw [h', mul_pow, ← pow_mul, ← Finset.prod_pow]
  congr 2
  · ring
  · refine Finset.prod_congr rfl fun D _ => ?_
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    simp only [Pi.smul_apply, nsmul_eq_mul]
    ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.pi_condition_child {Sj : Ideal A} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)} (hD : D ∈ Dset)
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set _))
    (hπ : ∃ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent ∧
      ∀ (Q : Ideal N.constants) [Q.IsPrime], (Sj.map (algebraMap A N.constants) ≤ Q ↔ π₀ ∈ Q))
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length) :
    ∀ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent →
      ∀ (Q' : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q'.IsPrime],
        (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q' ↔ Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q') ∧
        ∀ y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, (y : FractionRing A) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1 → y ∈ Q' →
          Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ ∈ Q' := by
  intro π₀ hπ₀ Q' hQ'
  obtain ⟨π₁, hπ₁, hπQ⟩ := hπ
  have he : π₀ = π₁ := by
    apply Subtype.ext
    have := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) (hπ₀.trans hπ₁.symm)
    simpa only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] using this
  subst he
  have hle := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l
  refine ⟨?_, ?_⟩
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hle]
    have : (Q'.comap (Subalgebra.inclusion hle : N.constants →+* (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants)).IsPrime :=
      Ideal.comap_isPrime _ _
    rw [hπQ, Ideal.mem_comap]
    rfl
  · intro y hy hyQ
    obtain ⟨M, hM, hMt⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_pi_pow_mem_traceIdeal k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI
    have hM' : AddMonoidAlgebra.single (M • N.piExponent) (N.piCoefficient ^ M) ∈ N.chart := by
      rw [← AddMonoidAlgebra.single_pow]; exact hM
    have hMt' : (⟨_, hM'⟩ : N.chart) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D N.chart := by
      have : (⟨_, hM'⟩ : N.chart) = ⟨_, hM⟩ := Subtype.ext (AddMonoidAlgebra.single_pow _ _ _).symm
      rw [this]; exact hMt
    have hs := hF.2.2.2 _ _ hM' hMt'
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squareNorm_pow hπ₀ M] at hs
    have hd := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.augmentation_mul_inv_mem_child (D := D) hC F l hs
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at hd
    have hg := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_ne_zero hI hF hl
    have heq : (Subalgebra.inclusion hle π₀) ^ M = y * ⟨_, hd⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Subalgebra.coe_inclusion, MulMemClass.coe_mul, hy]
      field_simp
    have : (Subalgebra.inclusion hle π₀) ^ M ∈ Q' := by
      rw [heq]; exact Q'.mul_mem_right _ hyQ
    exact hQ'.mem_of_pow_mem M this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildInclusion
