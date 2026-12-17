import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormValues
import Desingularization.FunctorialResolution.JetTubes.JetSetup.InverseInclusion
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

variable (T6 : S.TubeCover) (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa]
  [Algebra R Aa] [Algebra R (S.AwayShiftedCoord h)] [Algebra k Aa] (T : Aa)

theorem tube_cover_jacobian_data (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (MvPolynomial.X none))
    (Hk : ∀ c : k, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap k Aa c) = S.toTensorChart h (algebraMap k S.ParameterRing c))
    (Hv : ∀ p : S.ParameterPolynomialRing, ∃ a : Aa, algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a = S.toTensorChart h (S.parameterSubstitution p))
    (Hx : ∀ j : Fin S.jetData.rank, ∃ a : Aa,
      algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a = S.toTensorChart h (MvPolynomial.X (some (Sum.inr j))))
    (HIn : ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ),
      (∃ w : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* HahnRing κ, (ξ : S.ParameterRing →+* HahnRing κ) = w.comp (S.toTensorChart h)) →
      S.tValue ξ ≠ 0 → hahnNorm (S.tValue ξ) < 1 →
      S.InFormalFiber (S.uValues ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ))
        (S.baseMap ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)).toRingHom
        (S.tValue ((Ideal.Quotient.mkₐ k (Ideal.span {S.tValue ξ ^ S.innerBound})).comp ξ)))
    (hL : S.NearbyFormalPointsTransport) :
    algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) T ^ (S.M + S.fittingExponent + 1) ∈ S.coverJacobianIdeal h (R := R) T T6 ∧
    algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) T ^ (S.M + S.fittingExponent + 1) ∈ S.coverNormalIdeal h (R := R) T T6 ∧
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (S.coverJacobianIdeal h (R := R) T T6) = SetLike.coe (S.coverJacobianIdeal h (R := R) T T6) ∧
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (S.coverNormalIdeal h (R := R) T T6) = SetLike.coe (S.coverNormalIdeal h (R := R) T T6) ∧
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ z₁ z₂ : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T),
        (∀ a : Aa, z₁.toAlgHom (algebraMap Aa _ a) = z₂.toAlgHom (algebraMap Aa _ a)) →
        supNorm z₁ (SetLike.coe (S.coverJacobianIdeal h (R := R) T T6)) = supNorm z₂ (SetLike.coe (S.coverJacobianIdeal h (R := R) T T6))) ∧
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ z₁ z₂ : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T),
        (∀ a : Aa, z₁.toAlgHom (algebraMap Aa _ a) = z₂.toAlgHom (algebraMap Aa _ a)) →
        supNorm z₁ (SetLike.coe (S.coverNormalIdeal h (R := R) T T6)) = supNorm z₂ (SetLike.coe (S.coverNormalIdeal h (R := R) T T6))) ∧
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (S.pow_mem_coverJacobianIdeal h (R := R) T T6 HT).1
  · exact (S.pow_mem_coverJacobianIdeal h (R := R) T T6 HT).2
  · exact S.integralClosure_coverJacobianIdeal h (R := R) T T6
  · exact S.integralClosure_coverNormalIdeal h (R := R) T T6
  · intro κ _ _ hκ z₁ z₂ hz
    exact (S.tube_cover_inverse_inclusion T6 h (R := R) T HT Hk Hv Hx HIn hL κ hκ z₁ z₂ hz).1
  · intro κ _ _ hκ z₁ z₂ hz
    exact (S.tube_cover_inverse_inclusion T6 h (R := R) T HT Hk Hv Hx HIn hL κ hκ z₁ z₂ hz).2
  · exact S.tube_cover_norm_values T6 h (R := R) T HT HIn

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
