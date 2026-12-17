import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubePointsAndDistance
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedCharts
import Desingularization.FunctorialResolution.FormalTubes.ArcApproximationFromLemmas
import Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.UniqueLift
import Desingularization.FunctorialResolution.FormalTubes.NewtonLift
import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.KaehlerMinors
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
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

lemma fitting_chart_instance {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
    (T' : Q.Chart h₁ h₂) (hT' : T' = Q.chartParameter h₁ h₂) (D : ℕ) :
    (letI := polynomialAlgebraOf (k := k) T'
     fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D) = chartFittingIdeal k Q h₁ h₂ D := by
  subst hT'
  rfl

lemma distance_nonneg {κ : Type u} [Field κ] (y y' : (Fin S.jetData.rank ⊕ Fin S.dim) → HahnRing κ) (σ σ' : powerSubalgebra k Q.baseIdeal q → HahnRing κ) :
    0 ≤ S.jetDistance y y' σ σ' := by
  unfold jetDistance
  split_ifs
  · exact Real.iSup_nonneg fun _ => HahnNorm.hahnNorm_nonneg _
  · exact zero_le_one

theorem tube_chart_first_condition (T6 : S.TubeCover) (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0))
    (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)) :
    ArcApproximation (T6.chart i j a' b' hi hj h₁ h₂).embeddingData S.innerBound S.M S.tubeLevel := by
  have hE := (T6.chart i j a' b' hi hj h₁ h₂).fiberData_height
  exact arcApproximation_of_lemmas
    (unique_hahnSeries_point_lift_of_newton exists_unique_newton_lift
      fittingIdeal_kaehler_eq_jacobian_minors_mod_pow hahnNorm_properties)
    fittingIdeal_kaehler_eq_jacobian_minors_mod_pow hahnNorm_properties exists_unique_taylor_lift S.h₃
    (T6.chart i j a' b' hi hj h₁ h₂).bound_constant _ (by rw [hE]; exact S.consts)

variable {κ : Type u} [Field κ] [Algebra k κ]

lemma distance_chart_point (T6 : S.TubeCover) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
    (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht0 : S.tValue ξ ≠ 0) (ht1 : hahnNorm (S.tValue ξ) < 1) (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j))
    (P : Q.FibrePoint (HahnRing κ)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) (hT : P.HasParameter (S.tValue ξ)) :
    arcDist (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.coord (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu).toAlgHom
        ((S.chartPoint T6 hi hj h₁ h₂ P hu hPk hT ht0 ht1).toAlgHom.comp (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.restriction) =
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) := by
  rw [tubePoint_apply]
  have hg : (S.chartPoint T6 hi hj h₁ h₂ P hu hPk hT ht0 ht1).toAlgHom (Q.chartParameter h₁ h₂) = S.tValue ξ := by
    rw [← (T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter]
    exact chartPoint_parameter S T6 hi hj h₁ h₂ P hu hPk hT ht0 ht1
  rw [dist_eq_jetDistance S T6 hi hj h₁ h₂ ξ hxu _ hg]
  have e : (S.chartPoint T6 hi hj h₁ h₂ P hu hPk hT ht0 ht1).toAlgHom.toRingHom = P.toChart h₁ h₂ hu := rfl
  rw [e, jetCoordinates_pointOfChart, baseEval_pointOfChart]

private lemma max_sInf_image_eq {α : Type*} (s : Set α) (f : α → ℝ) (a c : ℝ) (hmem : ∃ x ∈ s, f x = a)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hmin : ∀ x ∈ s, max a c ≤ max (f x) c) :
    max a c = max (sInf (f '' s)) c := by
  obtain ⟨x₀, hx₀, rfl⟩ := hmem
  have hne : (f '' s).Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  have hbdd : BddBelow (f '' s) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx⟩
  apply le_antisymm
  · by_cases h : c ≤ sInf (f '' s)
    · rw [max_eq_left h]
      apply le_csInf hne
      rintro _ ⟨x, hx, rfl⟩
      have hcx : c ≤ f x := h.trans (csInf_le hbdd ⟨x, hx, rfl⟩)
      simpa [max_eq_left hcx] using hmin x hx
    · rw [not_le] at h
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h
      have := hmin x hx
      rw [max_eq_right hlt.le] at this
      exact this.trans (le_max_right _ _)
  · exact max_le_max (csInf_le hbdd ⟨x₀, hx₀, rfl⟩) le_rfl

theorem tube_point_in_chart (T6 : S.TubeCover) (hκ : IsAlgClosed κ) (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (ht0 : S.tValue ξ ≠ 0)
    (ht1 : hahnNorm (S.tValue ξ) < 1) {i j : Fin S.jetData.rank} {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
    (hj : S.jetData.degree j = (0, b' + 1)) (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
    (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j))
    (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.vanishingIdeal S.innerBound) ≤
      hahnNorm (S.tValue ξ) ^ S.innerBound)
    (P : Q.FibrePoint (HahnRing κ)) (hPT : P.HasParameter (S.tValue ξ))
    (hPk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c)
    (hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent)
    (Dim : ℕ) {n₁ n₁' : ℕ} {a₁ a₂ : K} (h₁' : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂' : a₂ ∈ Q.piece (0, n₁' + 1))
    (hP : IsUnit (P.eval (Q.generator h₁' * Q.generator h₂')))
    (hfit : hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P h₁' h₂' hP Dim)
    (hdim : Dim = 0 ∨ fittingValueAtArc k P h₁' h₂' hP (Dim - 1) = 0) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) =
        fittingValueAtArc k P h₁' h₂' hP Dim ∧
      max (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.newtonIdeal S.tubeLevel))
          (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) *
            hahnNorm (S.tValue ξ) ^ S.M) =
        fittingValueAtArc k P h₁' h₂' hP Dim * max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) := by
  have hyt : (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu).toAlgHom
      (T6.chart i j a' b' hi hj h₁ h₂).embeddingData.parameter = S.tValue ξ := by
    rw [tubePoint_apply]
    exact chartEvaluation_parameter S T6 hi hj h₁ h₂ _ _ _ hxu
  have hht := (T6.chart i j a' b' hi hj h₁ h₂).fiberData_height
  have hpar := (T6.chart i j a' b' hi hj h₁ h₂).fiberData_parameter
  have hu0 : 0 < hahnNorm (S.tValue ξ) :=
    lt_of_le_of_ne (HahnNorm.hahnNorm_nonneg _) fun h => ht0 (HahnNorm.hahnNorm_eq_zero_iff.1 h.symm)
  have hue : 0 < hahnNorm (S.tValue ξ) ^ S.fittingExponent := pow_pos hu0 _
  have hle1 : ∀ n : ℕ, hahnNorm (S.tValue ξ) ^ n ≤ 1 := fun n =>
    pow_le_one₀ (HahnNorm.hahnNorm_nonneg _) ht1.le
  have hA := tube_chart_first_condition S T6 i j a' b' hi hj h₁ h₂ κ
    (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu) hκ (by rw [hyt]; exact hI)
  obtain ⟨hψ, hfitEq, ⟨P₀, hP₀par, hP₀d, hP₀min, hP₀eq⟩, -⟩ := hA
  rw [hyt, hht] at hψ
  have hPu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)) :=
    S.isUnit_chart_of_jetDistance_lt_one hi hj h₁ h₂ ξ hxu P (hd.trans_le (hle1 _))
  have hψeq := hfitEq (S.chartPoint T6 hi hj h₁ h₂ P hPu hPk hPT ht0 ht1)
    (by rw [hyt]; exact chartPoint_parameter S T6 hi hj h₁ h₂ P hPu hPk hPT ht0 ht1)
    (by rw [distance_chart_point S T6 hi hj h₁ h₂ ξ ht0 ht1 hxu P hPu hPk hPT, hyt, hht]; exact hd)
  have hψ' : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm
      (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu)
      ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) =
      fittingValueAtArc k P h₁ h₂ hPu (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension := by
    rw [← hψeq]
    unfold _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm fittingValueAtArc
    rw [← fitting_chart_instance h₁ h₂ _ hpar]
    rfl
  have hbot : 1 ≤ (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension →
      fittingValueAtArc k P h₁ h₂ hPu ((T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension - 1) = 0 := by
    intro h
    unfold fittingValueAtArc
    rw [← fitting_chart_instance h₁ h₂ _ hpar,
      NewtonFamilies.fittingIdeal_below_rank_eq_bot k _ (T6.chart i j a' b' hi hj h₁ h₂).fiberData h]
    exact ChartFittingNorms.sSup_norm_bot _
  have hci : ∀ D, fittingValueAtArc k P h₁ h₂ hPu D = fittingValueAtArc k P h₁' h₂' hP D := fun D =>
    ChartFittingNorms.fittingNorm_chart_independent S.finiteType S.reesAlgebra_fg P h₁ h₂ h₁' h₂' hPu hP D
  have hmono := fun {j j' : ℕ} (h : j ≤ j') =>
    ChartFittingNorms.fittingNorm_mono S.finiteType S.reesAlgebra_fg P h₁' h₂' hP h
  have hDim : Dim = (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hbot (by omega)
      rw [hci] at h0
      have := hmono (show Dim ≤ (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension - 1 by omega)
      linarith
    · rcases hdim with h | h
      · omega
      have := hmono (show (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension ≤ Dim - 1 by omega)
      rw [← hci, ← hψ'] at this
      linarith
  have hval : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm
      (S.tubePoint T6 hi hj h₁ h₂ ξ ht0 ht1 hxu)
      ((T6.chart i j a' b' hi hj h₁ h₂).embeddingData.jacobianIdeal S.tubeLevel) =
      fittingValueAtArc k P h₁' h₂' hP Dim := by
    rw [hψ', hci, hDim]
  refine ⟨hval, ?_⟩
  rw [hyt] at hP₀eq hP₀min hP₀d
  rw [hP₀eq, hval]
  congr 1
  have hg₀ : P₀.toAlgHom (Q.chartParameter h₁ h₂) = S.tValue ξ := by
    rw [← hpar, hP₀par, hyt]
  have hd₀ := dist_eq_jetDistance S T6 hi hj h₁ h₂ ξ hxu P₀.toAlgHom hg₀
  rw [← tubePoint_apply S T6 hi hj h₁ h₂ ξ ht0 ht1 hxu] at hd₀
  unfold formalFiberDistance
  apply max_sInf_image_eq
  · refine ⟨JetSetup.pointOfChart h₁ h₂ P₀.toAlgHom.toRingHom,
      ⟨JetSetup.pointOfChart_isParameter h₁ h₂ _ _ hg₀, fun c => ?_⟩, hd₀.symm⟩
    rw [JetSetup.pointOfChart_eval]
    exact P₀.toAlgHom.commutes c
  · rintro P'' -
    exact distance_nonneg S _ _ _ _
  · rintro P'' ⟨hP''T, hP''k⟩
    by_cases hlt : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P'') (S.arcSectionValues ξ)
        (S.formalPointSectionValues P'') < 1
    · have hu'' := S.isUnit_chart_of_jetDistance_lt_one hi hj h₁ h₂ ξ hxu P'' hlt
      have := hP₀min (S.chartPoint T6 hi hj h₁ h₂ P'' hu'' hP''k hP''T ht0 ht1)
        (chartPoint_parameter S T6 hi hj h₁ h₂ P'' hu'' hP''k hP''T ht0 ht1)
      rwa [distance_chart_point S T6 hi hj h₁ h₂ ξ ht0 ht1 hxu P'' hu'' hP''k hP''T] at this
    · rw [not_lt] at hlt
      refine le_trans (max_le ?_ (hle1 _)) (hlt.trans (le_max_left _ _))
      exact hP₀d.trans (hle1 _)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
