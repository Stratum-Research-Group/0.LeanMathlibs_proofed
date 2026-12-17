import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartFiniteType
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoherenceProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover.FrameVariables
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.NormBoundIdeals
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.SupremumNorms
import Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.OpenCoverLocality
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.FractionFieldEmbeddings.IntegralClosureComparison
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
import Desingularization.FunctorialResolution.SncCharts.PointLifts.ValuedPoints
import Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.NormalizedPowers
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.TubeChartBlowupNormalCrossings
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

variable {k KY : Type u} [Field k] [Field KY] [Algebra k KY] {ι V : Type} {Ach : ι → Subalgebra k KY}
  {co : V → KY} {hco : ∀ i v, co v ∈ Ach i} {vT : V} {B : Type u} [CommRing B] [Algebra k B] {T : B}
  [IsDomain B] [IsIntegrallyClosed B]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.hasNormalCrossingsOnBlowup_of_valuative [PerfectField k] [Algebra.FiniteType k B] (C : _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0)
    (hft : ∀ i, Algebra.FiniteType k (Ach i)) (I : ∀ i, Ideal (Ach i)) (d e k₀ : ℕ) (he : 1 ≤ e)
    (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i)
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
      (y' : Ach i' →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i vT⟩) →
      _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i vT⟩) < 1 → _root_.Desingularization.FunctorialResolution.setNorm y (I i : Set (Ach i)) = _root_.Desingularization.FunctorialResolution.setNorm y' (I i' : Set (Ach i')))
    (hPow : ∀ i, _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal I (d * e) i) (⟨co vT, hco i vT⟩ : Ach i))
    (hSnc : ∀ i, _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal I (d * e) i) (⟨co vT, hco i vT⟩ : Ach i))
    (JB' : Ideal B) (hJ : T ^ (k₀ * d) ∈ JB') (hR : _root_.Desingularization.FunctorialResolution.FormalTubes.RegularOverParameter JB' T)
    (hfun : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ ξ : B →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ, 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ T) →
      _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (ξ T) < 1 → ∀ m (hm : IsUnit (ξ (C.denominator m))), _root_.Desingularization.FunctorialResolution.setNorm ξ (JB' : Set B) = _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound C I d ξ m hm) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup JB' T := by
  have hc := _root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.regular_and_normalCrossings_blowupIdeal_of_coherent C hT0 hft I (d * e) k₀ hTk hCoh hPow hSnc
  exact _root_.Desingularization.FunctorialResolution.SncCharts.IntegralClosureComparison.hasNormalCrossingsOnBlowup_of_le_integralClosure_pow JB' (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.normBoundIdeal C I (d * e)) T e he (_root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.pow_mem_blowupIdeal C I d e JB' hfun)
    (_root_.Desingularization.FunctorialResolution.SncCharts.ChartCoverCriterion.blowupIdeal_le_integralClosure_pow C hT0 I d e k₀ JB' hJ hfun) hR hc.1 hc.2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.normPullback_eq_pow (C : _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.AwayChartCover Ach co hco vT B T) (I : ∀ i, Ideal (Ach i)) (d : ℕ) {κ : Type u} [Field κ]
    [Algebra k κ] (ξ : B →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (m : Fin C.size) (hm : IsUnit (ξ (C.denominator m))) :
    _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound C I d ξ m hm = _root_.Desingularization.FunctorialResolution.setNorm ((_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.awayPointExtension ξ hm).comp (C.chartMap m)) (I (C.chartIndex m) : Set (Ach (C.chartIndex m))) ^ d := by
  unfold _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.chartNormBound _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.integralClosurePowIdeal
  rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_integralClosure, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_pow]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.hasNormalCrossingsOnBlowup_of_subsingleton {R : Type u} [CommRing R] [Subsingleton R] (J : Ideal R) (t : R) :
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnBlowup J t := by
  intro j _ Qp _
  haveI : Subsingleton (Localization.Away j) := inferInstance
  haveI : Subsingleton (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim (a : Localization.Away j) b)⟩
  exact absurd (Subsingleton.elim (⊤ : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j)) Qp.asIdeal) (Qp.2.ne_top ∘ Eq.symm)

end

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.algebraTubeChartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.algebraFrameChartAlgebra

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.tubeChartBlowups_normalCrossings (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) {ι : Type} [Finite ι] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2))
    (hch : ∀ i, _root_.Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ _root_.Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal F.X J) (hsnc : ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F.X F.π) R)
    (hπ : ∀ R, F.π R = _root_.Desingularization.LogRegularModels.spanIn R {S.ambientCoordinate (Sum.inr (Sum.inl ()))}) (k₀ d : ℕ) (hd : 1 ≤ d)
    (hTk : ∀ R ∈ F.X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ^ k₀ ∈ J R)
    (hMap : S.TubeChartsMapSmoothly T6 Ach hco) (hCoh : S.SupNormsCoherent Ach hco J) : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowupsHaveNormalCrossings S T6 Ach J k₀ d := by
  haveI := S.perfectField
  haveI := _root_.Desingularization.PerfectBaseField.of_perfectField k
  refine (_root_.Desingularization.FunctorialResolution.SncCharts.PowerChartCriterion.exists_regular_and_normalCrossings_integralClosure_pow F Ach hch J hJ hsnc hπ (fun i => hco i _)).elim fun e he => ?_
  have he1 := he.1
  have hPS := he.2 d hd
  intro i j a' b' hi hj h₁ h₂ g Jm hg JB hJB hR hfun
  have hM := hMap i j a' b' hi hj h₁ h₂ g Jm hg
  by_cases hnt : Nontrivial (S.FrameChartAlgebra (T6.chart i j a' b' hi hj h₁ h₂) g Jm)
  · have hM' := hM hnt
    have hD := hM'.1
    have hIC := hM'.2.1
    have hT0 := hM'.2.2.1
    refine hM'.2.2.2.elim fun C hpt => ?_
    haveI := hD
    haveI := hIC
    haveI : Algebra.FiniteType k (S.FrameChartAlgebra (T6.chart i j a' b' hi hj h₁ h₂) g Jm) := S.chart_finiteType _ g Jm hg hD
    have hft : ∀ i, Algebra.FiniteType k (Ach i) := fun i => (Subalgebra.fg_iff_finiteType _).1 (hch i).1.1
    have hTk' : ∀ i, (⟨S.ambientCoordinate (Sum.inr (Sum.inl ())), hco i _⟩ : Ach i) ^ k₀ ∈ S.sectionIdeal Ach J i := by
      intro i
      refine Ideal.subset_span ?_
      refine ⟨(Ach i).pow_mem (hco i _) k₀, fun R hR => ?_⟩
      exact hTk R ((hch i).2 hR)
    have hCoh' : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
        (y' : Ach i' →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) →
        0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i (Sum.inr (Sum.inl ()))⟩) → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i (Sum.inr (Sum.inl ()))⟩) < 1 →
        _root_.Desingularization.FunctorialResolution.setNorm y (S.sectionIdeal Ach J i : Set (Ach i)) = _root_.Desingularization.FunctorialResolution.setNorm y' (S.sectionIdeal Ach J i' : Set (Ach i')) := by
      intro κ _ _ hκ i i' y y' hv h0 h1
      unfold _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.sectionIdeal
      rw [_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_span, _root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_span]
      exact hCoh κ hκ i i' y y' hv h0 h1
    refine _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.hasNormalCrossingsOnBlowup_of_valuative C hT0 hft (S.sectionIdeal Ach J) d e k₀ he1 hTk' hCoh' (fun i => (hPS i).1)
      (fun i => (hPS i).2) JB hJB hR ?_
    intro κ _ _ hκ ξ h0 h1 m' hm
    refine (_root_.Desingularization.FunctorialResolution.SncCharts.PointLifts.exists_pointLift_of_lt_one S _ g Jm ξ h1).elim fun ξ₁ hx => ?_
    refine (hfun κ hκ ξ h0 h1 ξ₁ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2).elim fun i₀ hy => ?_
    refine hy.elim fun y hy' => ?_
    have hv : ∀ v, y ⟨_, hco i₀ v⟩ = (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.awayPointExtension ξ hm).comp (C.chartMap m') ⟨_, hco (C.chartIndex m') v⟩ := fun v =>
      (hy'.1 v (hco i₀ v)).trans
        (hpt κ hκ ξ h0 h1 ξ₁ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2 m' hm v).symm
    have eyT := (hv (Sum.inr (Sum.inl ()))).trans (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.awayExtension_coord C ξ m' hm)
    have h0' : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i₀ (Sum.inr (Sum.inl ()))⟩) := (congrArg (fun z => 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm z) eyT).mpr h0
    have h1' : _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (y ⟨_, hco i₀ (Sum.inr (Sum.inl ()))⟩) < 1 := (congrArg (fun z => _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm z < 1) eyT).mpr h1
    have hp := (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.normPullback_eq_pow C (S.sectionIdeal Ach J) d ξ m' hm).trans
      (congrArg (· ^ d) (_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.supNorm_span ((_root_.Desingularization.FunctorialResolution.JetTubes.SmoothCovers.awayPointExtension ξ hm).comp (C.chartMap m'))
        {a : Ach (C.chartIndex m') | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach (C.chartIndex m'))}))
    exact hy'.2.trans ((congrArg (· ^ d) (hCoh κ hκ i₀ (C.chartIndex m') y _ hv h0' h1')).trans hp.symm)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.hasNormalCrossingsOnBlowup_of_subsingleton _ _

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeCharts.TubeChartBlowupNormalCrossings
