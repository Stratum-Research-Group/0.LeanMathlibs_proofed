import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubePointsInCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Polynomial

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {κ : Type u} [Field κ] [Algebra k κ]

theorem tube_norm_bound (T6 : S.TubeCover) (hκ : IsAlgClosed κ) (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht0 : S.tValue ξ ≠ 0)
    (ht1 : hahnNorm (S.tValue ξ) < 1) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
    (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
    (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j))
    (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.vanishingIdeal S.innerBound) ≤
      hahnNorm (S.tValue ξ) ^ S.innerBound) :
    hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) ∧
    (∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
      (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent →
      ∀ {n₁ n₁' : ℕ} {a₁ a₂ : K} (h₁' : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂' : a₂ ∈ Q.piece (0, n₁' + 1))
        (hP : IsUnit (P.eval (Q.generator h₁' * Q.generator h₂'))),
        fittingValueAtArc k P h₁' h₂' hP (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension =
          _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) ∧
        (1 ≤ (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension →
          fittingValueAtArc k P h₁' h₂' hP ((T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension - 1) = 0)) ∧
    max (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.newtonIdeal S.tubeLevel))
        (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) *
          hahnNorm (S.tValue ξ) ^ S.M) =
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) *
        max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) ∧
    ∃ P₀ : Q.FibrePoint (HahnRing κ), P₀.HasParameter (S.tValue ξ) ∧
      (∀ c : k, P₀.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀) ≤ hahnNorm (S.tValue ξ) ^ (S.innerBound - S.fittingExponent) ∧
      max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀)) (hahnNorm (S.tValue ξ) ^ S.M) =
        max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) := by
  classical
  have hA : Algebra.FiniteType k A := S.finiteType
  have hSS : Q.bigradedAlgebra.FG := S.reesAlgebra_fg
  have hyT : (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu).toAlgHom (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter =
      S.tValue ξ := by
    rw [S.tubePoint_apply T6 hi hj h₁ h₂]
    exact S.chartEvaluation_parameter T6 hi hj h₁ h₂ _ _ _ hxu
  have hfe : (T6.chart i j a' b' hi hj h₁ h₂).fiberData.fittingExponent = S.fittingExponent :=
    (T6.chart i j a' b' hi hj h₁ h₂).fiberData_height
  have htpos : 0 < hahnNorm (S.tValue ξ) := ArcApproximation.norm_pos ht0
  have htn : ∀ n : ℕ, hahnNorm (S.tValue ξ) ^ n ≤ 1 := fun n => pow_le_one₀ htpos.le ht1.le
  have H := S.tube_chart_first_condition T6 i j a' b' hi hj h₁ h₂ κ (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) hκ
    (by rw [hyT]; exact hI)
  dsimp only at H
  rw [hyT, hfe] at H
  obtain ⟨hψ, hfib, ⟨Pc, hPcT, hPcd, hPcmin, hPcN⟩, -⟩ := H
  have hgT : Pc.toAlgHom (Q.chartParameter h₁ h₂) = S.tValue ξ := by
    rw [← (T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]; exact hPcT
  have hP0T : (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom).HasParameter (S.tValue ξ) :=
    pointOfChart_isParameter h₁ h₂ _ _ hgT
  have hc1 : ∀ c : k, (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom).eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) =
      algebraMap k (HahnRing κ) c := by
    intro c
    rw [pointOfChart_eval]
    exact Pc.toAlgHom.commutes c
  have hd0eq : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))
      (S.arcSectionValues ξ) (S.formalPointSectionValues (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom)) =
      arcDist (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.coord (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu).toAlgHom
        (Pc.toAlgHom.comp (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction) := by
    have h := S.dist_eq_jetDistance T6 hi hj h₁ h₂ ξ hxu Pc.toAlgHom hgT
    rw [← S.tubePoint_apply T6 hi hj h₁ h₂ ξ ht0 ht1 hxu] at h
    exact h.symm
  have hd0le : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))
      (S.arcSectionValues ξ) (S.formalPointSectionValues (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom)) ≤
      hahnNorm (S.tValue ξ) ^ (S.innerBound - S.fittingExponent) := by
    rw [hd0eq]; exact hPcd
  have hmin : ∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
      (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
      max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))
        (S.arcSectionValues ξ) (S.formalPointSectionValues (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))) (hahnNorm (S.tValue ξ) ^ S.M) ≤
      max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P))
        (hahnNorm (S.tValue ξ) ^ S.M) := by
    intro P hPT hPk
    by_cases hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ)
        (S.formalPointSectionValues P) < 1
    · have hu := S.isUnit_chart_of_jetDistance_lt_one hi hj h₁ h₂ ξ hxu P hd
      have h := hPcmin (S.chartPoint T6 hi hj h₁ h₂ P hu hPk hPT ht0 ht1)
        (S.chartPoint_parameter T6 hi hj h₁ h₂ P hu hPk hPT ht0 ht1)
      rw [S.distance_chart_point T6 hi hj h₁ h₂ ξ ht0 ht1 hxu P hu hPk hPT, ← hd0eq] at h
      exact h
    · push Not at hd
      exact le_trans (max_le (hd0le.trans (htn _)) (htn _)) (le_trans hd (le_max_left _ _))
  have hfd : max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) =
      max (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))
        (S.arcSectionValues ξ) (S.formalPointSectionValues (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))) (hahnNorm (S.tValue ξ) ^ S.M) := by
    unfold formalFiberDistance
    have hmem : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))
        (S.arcSectionValues ξ) (S.formalPointSectionValues (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom)) ∈
        (fun P => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ)
          (S.formalPointSectionValues P)) ''
        {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧
          ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c} :=
      ⟨_, ⟨hP0T, hc1⟩, rfl⟩
    have hbdd : BddBelow ((fun P => S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ)
          (S.formalPointSectionValues P)) ''
        {P : Q.FibrePoint (HahnRing κ) | P.HasParameter (S.tValue ξ) ∧
          ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨P, -, rfl⟩
      exact S.distance_nonneg _ _ _ _
    apply le_antisymm
    · exact max_le_max (csInf_le hbdd hmem) le_rfl
    · rcases le_or_gt (S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))
          (S.arcSectionValues ξ) (S.formalPointSectionValues (pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom))) (hahnNorm (S.tValue ξ) ^ S.M) with h | h
      · rw [max_eq_right h]; exact le_max_right _ _
      · rw [max_eq_left h.le]
        refine le_max_of_le_left (le_csInf ⟨_, hmem⟩ ?_)
        rintro _ ⟨P, ⟨hPT, hPk⟩, rfl⟩
        have h' := hmin P hPT hPk
        rw [max_eq_left h.le] at h'
        rcases le_max_iff.mp h' with h'' | h''
        · exact h''
        · exact absurd h'' (not_le.mpr h)
  refine ⟨hψ, ?_, ?_, ⟨pointOfChart h₁ h₂ Pc.toAlgHom.toRingHom, hP0T, hc1, hd0le, hfd.symm⟩⟩
  · intro P hPT hPk hd n₁ n₁' a₁ a₂ h₁' h₂' hP
    have hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)) :=
      S.isUnit_chart_of_jetDistance_lt_one hi hj h₁ h₂ ξ hxu P (lt_of_lt_of_le hd (htn _))
    have hfv : fittingValueAtArc k P h₁ h₂ hu (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension =
        _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu)
          ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) := by
      have h := hfib (S.chartPoint T6 hi hj h₁ h₂ P hu hPk hPT ht0 ht1)
        (S.chartPoint_parameter T6 hi hj h₁ h₂ P hu hPk hPT ht0 ht1)
        (by rw [S.distance_chart_point T6 hi hj h₁ h₂ ξ ht0 ht1 hxu P hu hPk hPT]; exact hd)
      rw [← h]
      unfold fittingValueAtArc _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm
      rw [← fitting_chart_instance h₁ h₂ _ (T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]
      rfl
    refine ⟨?_, fun hd1 => ?_⟩
    · rw [ChartFittingNorms.fittingNorm_chart_independent hA hSS P h₁' h₂' h₁ h₂ hP hu, hfv]
    · rw [ChartFittingNorms.fittingNorm_chart_independent hA hSS P h₁' h₂' h₁ h₂ hP hu]
      unfold fittingValueAtArc
      rw [← fitting_chart_instance h₁ h₂ _ (T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]
      have hbot := NewtonFamilies.fittingIdeal_below_rank_eq_bot k (Q.Chart h₁ h₂) (T6.chart i j a' b' hi hj h₁ h₂).fiberData hd1
      erw [hbot]
      rw [Submodule.bot_coe, Set.image_singleton, map_zero, HahnNorm.hahnNorm_zero, csSup_singleton]
  · rw [hfd, hd0eq]
    exact hPcN

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
