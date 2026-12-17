import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalAndJacobianNorms
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
lemma away_lift_algebraMap_eq {D : Type u} [CommRing D] {κ : Type u} [Field κ] (s : D) (w : D →+* HahnRing κ) (hu : IsUnit (w s))
    (d : D) : IsLocalization.Away.lift (S := Localization.Away s) s hu (algebraMap D _ d) = w d := by
  exact IsLocalization.lift_eq _ _

section

variable (T6 : S.TubeCover) (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa]
  [Algebra R Aa] [Algebra R (S.AwayShiftedCoord h)] [Algebra k Aa] (T : Aa)

lemma tensorLift_toTensorChart {κ : Type u} [Field κ] [Algebra k κ] (y : Aa →ₐ[k] HahnRing κ) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ r : R, y (algebraMap R Aa r) = IsLocalization.Away.lift _ hu (algebraMap R (S.AwayShiftedCoord h) r)) (x : S.ParameterRing) :
    ξ x = ChartFittingNorms.tensorLift y (IsLocalization.Away.lift _ hu) hc (S.toTensorChart h x) := by
  show ξ x = ChartFittingNorms.tensorLift y (IsLocalization.Away.lift _ hu) hc
    (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h) (algebraMap S.ParameterRing (S.AwayShiftedCoord h) x))
  rw [ChartFittingNorms.tensorLift_right]
  exact (away_lift_algebraMap_eq _ (ξ : S.ParameterRing →+* HahnRing κ) hu x).symm

lemma tensorLift_tubeChartUnit {κ : Type u} [Field κ] [Algebra k κ] (y : Aa →ₐ[k] HahnRing κ) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ r : R, y (algebraMap R Aa r) = IsLocalization.Away.lift _ hu (algebraMap R (S.AwayShiftedCoord h) r)) (α : S.TubeIndex) :
    ChartFittingNorms.tensorLift y (IsLocalization.Away.lift _ hu) hc (S.tubeChartUnit h (R := R) (Aa := Aa) α) =
      S.uValues ξ α.1.1 * S.uValues ξ α.1.2.1 := by
  show ChartFittingNorms.tensorLift y (IsLocalization.Away.lift _ hu) hc
    (S.toTensorChart h (S.frameCoordHom (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1)))) = _
  rw [← S.tensorLift_toTensorChart h y ξ hu hc, S.frameCoordHom_X_mul_X, map_mul,
    ← S.frameCoordinates_eq_eval, ← S.frameCoordinates_eq_eval]

theorem tube_cover_norm_values (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (MvPolynomial.X none))
    (HIn : ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ),
      (∃ w : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* HahnRing κ, (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h)) →
      S.tValue ξ ≠ 0 → hahnNorm (S.tValue ξ) < 1 →
      S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))) :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ (y : HahnArc k κ Aa T) (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))),
        (∀ r : R, y.toAlgHom (algebraMap R Aa r) = IsLocalization.Away.lift _ hu (algebraMap R (S.AwayShiftedCoord h) r)) →
        ∃ z : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T),
          (∀ a, z.toAlgHom (algebraMap Aa _ a) = y.toAlgHom a) ∧
          ∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
            (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
            S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent →
            ∀ (Dim : ℕ) {n₁ n₁' : ℕ} {a₁ a₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
              (hP : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))),
              hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P h₁ h₂ hP Dim →
              (Dim = 0 ∨ fittingValueAtArc k P h₁ h₂ hP (Dim - 1) = 0) →
              supNorm z (SetLike.coe (S.coverJacobianIdeal h (R := R) T T6)) = fittingValueAtArc k P h₁ h₂ hP Dim ∧
                supNorm z (SetLike.coe (S.coverNormalIdeal h (R := R) T T6)) =
                  fittingValueAtArc k P h₁ h₂ hP Dim * max (S.formalFiberDistance ξ) (hahnNorm (S.tValue ξ) ^ S.M) := by
  intro κ _ _ hκ y ξ hu hc
  have hξw := S.tensorLift_toTensorChart h y.toAlgHom ξ hu hc
  have htw : S.tValue ξ = y.toAlgHom T := by
    show ξ (MvPolynomial.X none) = _
    rw [hξw, ← HT, ChartFittingNorms.tensorLift_algebraMap_left]
  have ht0 : S.tValue ξ ≠ 0 := htw ▸ y.parameter_ne_zero
  have ht1 : hahnNorm (S.tValue ξ) < 1 := htw ▸ y.hahnNorm_parameter_lt_one
  have hIn := HIn κ ξ ⟨ChartFittingNorms.tensorLift y.toAlgHom (IsLocalization.Away.lift _ hu) hc,
    RingHom.ext fun x => hξw x⟩ ht0 ht1
  have hTube := S.tubeOfFiberCondition (κ := κ)
  unfold JetSetup.TubeOfFiberCondition at hTube
  have hBound := S.idealNormBoundOfFiberCondition (κ := κ)
  unfold JetSetup.IdealNormBoundOfFiberCondition at hBound
  have hTube' := hTube ξ ht1 hIn
  obtain ⟨i, j, a', b', hi, hj, hxu⟩ := hTube'
  let α : S.TubeIndex := ⟨(i, j, a', b'), hi, hj⟩
  have hα : IsUnit (ChartFittingNorms.tensorLift y.toAlgHom (IsLocalization.Away.lift _ hu) hc
      (S.tubeChartUnit h (R := R) (Aa := Aa) α)) := by
    rw [S.tensorLift_tubeChartUnit h y.toAlgHom ξ hu hc α]
    exact hxu
  have hz := ChartFittingNorms.exists_arc_on_cover_chart T (S.tubeChartUnit h (R := R) (Aa := Aa)) y
    (IsLocalization.Away.lift _ hu) hc α hα
  obtain ⟨z, hz1, hz2⟩ := hz
  refine ⟨z, hz1, ?_⟩
  intro P hPT hPk hd Dim n₁ n₁' a₁ a₂ h₁ h₂ hP hfit hdim
  have key : ∀ (β : S.TubeIndex) (g : Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) β) →+* HahnRing κ),
      (∀ x, z.toAlgHom x = g (x (some β))) →
      (∀ x, ξ x = g (algebraMap _ _ (S.toTensorChart h (R := R) (Aa := Aa) x))) ∧
        IsUnit (S.uValues ξ β.1.1 * S.uValues ξ β.1.2.1) := by
    intro β g hg
    have hzt : ∀ t : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h),
        g (algebraMap _ _ t) = ChartFittingNorms.tensorLift y.toAlgHom (IsLocalization.Away.lift _ hu) hc t := by
      intro t
      let x : ∀ o : Option S.TubeIndex,
          Localization.Away (SmoothCoverDescent.coverFamily T (S.tubeChartUnit h (R := R) (Aa := Aa)) o) :=
        fun o => algebraMap _ _ t
      have e1 := (hz2 (show SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa)) from x)).symm.trans
        (hg (show SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa)) from x))
      exact e1.symm.trans (away_lift_algebraMap_eq _ _ hα t)
    refine ⟨fun x => (hξw x).trans (hzt _).symm, ?_⟩
    have hu' : IsUnit (g (algebraMap _ _ (S.tubeChartUnit h (R := R) (Aa := Aa) β))) :=
      (IsLocalization.Away.algebraMap_isUnit _).map g
    rw [hzt, S.tensorLift_tubeChartUnit h y.toAlgHom ξ hu hc β] at hu'
    exact hu'
  have hJ := ChartFittingNorms.arc_on_cover_factors_through_chart T
    (S.tubeChartUnit h (R := R) (Aa := Aa)) (S.tubeJacobianIdeal h (R := R) (Aa := Aa) T6) z
  have hN := ChartFittingNorms.arc_on_cover_factors_through_chart T
    (S.tubeChartUnit h (R := R) (Aa := Aa)) (S.tubeNormalIdeal h (R := R) (Aa := Aa) T6) z
  obtain ⟨β, g, hg, hsupJ⟩ := hJ
  obtain ⟨β', g', hg', hsupN⟩ := hN
  have kβ := key β g hg
  have kβ' := key β' g' hg'
  have hξg := kβ.1
  have hxuβ := kβ.2
  have hξg' := kβ'.1
  have hxuβ' := kβ'.2
  have Hβ := S.tube_point_in_chart T6 hκ ξ ht0 ht1 β.2.1 β.2.2 (β.2.1 ▸ S.isJetOf.1 β.1.1) (β.2.2 ▸ S.isJetOf.1 β.1.2.1) hxuβ
    (hBound ξ ht1 hIn T6 β.2.1 β.2.2 (β.2.1 ▸ S.isJetOf.1 β.1.1) (β.2.2 ▸ S.isJetOf.1 β.1.2.1) hxuβ ht0 ht1)
    P hPT hPk hd Dim h₁ h₂ hP hfit hdim
  have Hβ' := S.tube_point_in_chart T6 hκ ξ ht0 ht1 β'.2.1 β'.2.2 (β'.2.1 ▸ S.isJetOf.1 β'.1.1) (β'.2.2 ▸ S.isJetOf.1 β'.1.2.1) hxuβ'
    (hBound ξ ht1 hIn T6 β'.2.1 β'.2.2 (β'.2.1 ▸ S.isJetOf.1 β'.1.1) (β'.2.2 ▸ S.isJetOf.1 β'.1.2.1) hxuβ' ht0 ht1)
    P hPT hPk hd Dim h₁ h₂ hP hfit hdim
  constructor
  · refine hsupJ.trans ?_
    rw [S.norm_tubeJacobianIdeal T6 h β g ξ hξg ht0 ht1 hxuβ]
    exact Hβ.1
  · refine hsupN.trans ?_
    rw [S.norm_tubeNormalIdeal T6 h β' g' ξ hξg' ht0 ht1 hxuβ', mul_comm (hahnNorm (S.tValue ξ) ^ S.M)]
    exact Hβ'.2

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
