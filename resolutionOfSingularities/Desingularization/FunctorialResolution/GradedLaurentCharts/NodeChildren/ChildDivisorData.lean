import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildInclusion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.OddIdealDivision
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildDivisorData
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.exists_pi_child {Sj : Ideal A} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)} (hD : D ∈ Dset)
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    (hC : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set _))
    (hπ : ∃ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent ∧
      ∀ (Q : Ideal N.constants) [Q.IsPrime], (Sj.map (algebraMap A N.constants) ≤ Q ↔ π₀ ∈ Q))
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length) :
    ∃ π₀ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).weightTwoCoefficients (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piCoefficient (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).piExponent ∧
      ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q.IsPrime],
        (Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q ↔ π₀ ∈ Q) := by
  obtain ⟨π₀, hπ₀, hπQ⟩ := hπ
  have hP := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.pi_condition_child hD hI hC ⟨π₀, hπ₀, hπQ⟩ hF hl π₀ hπ₀
  have hgC := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.squaredNorms_getD_mem_chart hI hC hF hl
  let y : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants := ⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l hgC⟩
  refine ⟨(Subalgebra.inclusion (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l) π₀ * y) ^ 2, ?_, ?_⟩
  · show AddMonoidAlgebra.single 0 (((π₀ : FractionRing A) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F).getD l 1) ^ 2) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients ((N.piCoefficient * (F.getD l (1, 0)).1) ^ 2 * N.weightTwoCoefficients D ^ (-((N.piExponent + (F.getD l (1, 0)).2) D)))
        (2 • (N.piExponent + (F.getD l (1, 0)).2) - ((N.piExponent + (F.getD l (1, 0)).2) D) • (2 • Pi.single D 1))
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_quotient, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_child_eq hI hπ₀ hF hl]
  · intro Q hQ
    rw [(hP Q).1]
    constructor
    · intro h
      exact Q.pow_mem_of_mem (Q.mul_mem_right _ h) 2 two_pos
    · intro h
      rcases hQ.mem_or_mem (hQ.mem_of_pow_mem 2 h) with h2 | h2
      · exact h2
      · exact (hP Q).2 y rfl h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.colIdeal_other_child {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {pw : Ideal A} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r}
    (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) (hmono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom) (hDom : Dom N.constants)
    (hDom' : Dom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants)
    (hoth : ∀ m : ℕ, m ∉ Set.range cidx → ∀ (Q : Ideal N.constants) [Q.IsPrime], Q.comap (algebraMap A N.constants) ≤ pw →
      ¬ CI N.constants m ≤ Q) :
    ∀ m : ℕ, m ∉ Set.range cidx → ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q.IsPrime],
      Q.comap (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ pw → ¬ CI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants m ≤ Q := by
  intro m hm Q hQ hpw hCI
  have hle := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l
  rw [hmono _ _ hDom hDom' hle m Q, Ideal.map_le_iff_le_comap] at hCI
  exact hoth m hm (Q.comap (Subalgebra.inclusion hle : N.constants →+* (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants))
    (by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.comap_comap_inclusion hle]; exact hpw) hCI

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_injective_chart (C : Subalgebra A (FractionRing A)) : Function.Injective (algebraMap A C) :=
  fun _ _ hab => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val hab)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.exists_principal_of_inclusion {C C' : Subalgebra A (FractionRing A)} (h : C ≤ C') (Q' : Ideal C') [hQ' : Q'.IsPrime] (J : Ideal A)
    (hJ : ∃ t ∈ nonZeroDivisors (Localization.AtPrime (Q'.comap (Subalgebra.inclusion h : C →+* C'))),
      J.map (algebraMap A (Localization.AtPrime (Q'.comap (Subalgebra.inclusion h : C →+* C')))) = Ideal.span {t}) :
    ∃ t ∈ nonZeroDivisors (Localization.AtPrime Q'), J.map (algebraMap A (Localization.AtPrime Q')) = Ideal.span {t} := by
  set ι : C →+* C' := (Subalgebra.inclusion h : C →+* C')
  set Q := Q'.comap ι
  let φ := Localization.localRingHom Q Q' ι rfl
  have hcomp : φ.comp (algebraMap A (Localization.AtPrime Q)) = algebraMap A (Localization.AtPrime Q') := by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A C (Localization.AtPrime Q),
      Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply A C' (Localization.AtPrime Q')]
    rfl
  obtain ⟨t, ht, hJt⟩ := hJ
  have hmap : J.map (algebraMap A (Localization.AtPrime Q')) = Ideal.span {φ t} := by
    rw [← hcomp, ← Ideal.map_map, hJt, Ideal.map_span, Set.image_singleton]
  refine ⟨φ t, ?_, hmap⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
  apply ht0
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime Q')) := by
    rw [IsScalarTower.algebraMap_eq A C' (Localization.AtPrime Q')]
    exact (IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors Q')).comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.algebraMap_injective_chart C')
  have hJ0 : J = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    have hm : algebraMap A (Localization.AtPrime Q') a ∈ J.map (algebraMap A (Localization.AtPrime Q')) :=
      Ideal.mem_map_of_mem _ ha
    rw [hmap, h0, Ideal.mem_span_singleton, zero_dvd_iff] at hm
    exact (Ideal.mem_bot).2 (hinj (hm.trans (map_zero _).symm))
  rw [hJ0, Ideal.map_bot] at hJt
  exact (Ideal.span_singleton_eq_bot.1 hJt.symm)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.colIdeal_near_child {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
    {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r}
    (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) (hmono : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom) (hDom : Dom N.constants)
    (hDom' : Dom (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants)
    (hnear : ∀ (Q : Ideal N.constants) [Q.IsPrime], Q.comap (algebraMap A N.constants) ≤ pw →
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
      (IW.map (algebraMap A N.constants) ≤ Q → Sj.map (algebraMap A N.constants) ≤ Q ∨ ∃ D : Fin r, CI N.constants (cidx D) ≤ Q)) :
    ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) [Q.IsPrime], Q.comap (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ pw →
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
      (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
        Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
      (IW.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q → Sj.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants) ≤ Q ∨
        ∃ D₁ : Fin r, CI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants (cidx D₁) ≤ Q) := by
  intro Q hQ hpw
  have hle := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chart_le_child N D F l
  have H := hnear (Q.comap (Subalgebra.inclusion hle : N.constants →+* (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).constants))
    (by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.comap_comap_inclusion hle]; exact hpw)
  refine ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.exists_principal_of_inclusion hle Q IW H.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.exists_principal_of_inclusion hle Q Sj H.2.1, fun hIW => ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hle] at hIW
  rcases H.2.2 hIW with h | ⟨D', hD'⟩
  · exact Or.inl ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.map_le_iff_le_comap_inclusion hle _ _).2 h)
  · refine Or.inr ⟨D', ?_⟩
    rw [hmono _ _ hDom hDom' hle _ Q, Ideal.map_le_iff_le_comap]
    exact hD'

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.divisor_eq_zero_child {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r} {D : Fin r} {Dset : Finset (Fin r)}
    (hz : ∀ D' ∈ Dset, ∀ x ∈ N.divisorGenerators D', x = 0) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ)
    (hf : (F.getD l (1, 0)).1 ≠ 0) :
    ∀ D' ∈ Dset.erase D, ∀ x ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D', x = 0 := by
  intro D' hD' x hx
  have hne := Finset.ne_of_mem_erase hD'
  have hD'' := Finset.mem_of_mem_erase hD'
  set X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2
  change x ∈ (if D' = D then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D X (N.piCoefficient * (F.getD l (1, 0)).1) (N.piExponent + (F.getD l (1, 0)).2)
    else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 (N.divisorGenerators D'))) at hx
  rw [if_neg hne] at hx
  obtain ⟨-, hxX, hmem⟩ := hx
  have hgen : ∀ y : X, (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 (N.divisorGenerators D') → y = 0 := by
    intro y hy
    obtain ⟨-, M, w, hw, hyw⟩ := hy
    have hw0 : w = 0 := by
      have hb : Submodule.span X {z | z ∈ N.divisorGenerators D' ∧ z ∈ X} = ⊥ :=
        (Submodule.span_eq_bot).2 fun z hz' => hz D' hD'' z hz'.1
      rw [hb] at hw
      exact (Submodule.mem_bot _).1 hw
    rw [hw0] at hyw
    apply Subtype.ext
    have := congrArg (· * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 ^ M) hyw
    simp only [zero_mul, mul_assoc, ← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.single_mul_monomialInverse hf, one_pow, mul_one] at this
    exact this
  have hb : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 (N.divisorGenerators D')) = ⊥ :=
    Ideal.span_eq_bot.2 fun y hy => hgen y hy
  rw [hb, Ideal.mem_bot] at hmem
  exact congrArg Subtype.val hmem

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildDivisorData
