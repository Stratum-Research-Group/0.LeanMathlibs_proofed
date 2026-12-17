import Desingularization.FunctorialResolution.JetTubes.JetSetup.ArcsOfTubeCharts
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

section

variable (T6 : S.TubeCover) (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa]
  [Algebra R Aa] [Algebra R (S.AwayShiftedCoord h)] [Algebra k Aa] (T : Aa)

theorem tube_cover_inverse_inclusion (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (MvPolynomial.X none))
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
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ z₁ z₂ : HahnArc k κ (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) (algebraMap Aa _ T),
        (∀ a : Aa, z₁.toAlgHom (algebraMap Aa _ a) = z₂.toAlgHom (algebraMap Aa _ a)) →
        supNorm z₁ (SetLike.coe (S.coverJacobianIdeal h (R := R) T T6)) = supNorm z₂ (SetLike.coe (S.coverJacobianIdeal h (R := R) T T6)) ∧
          supNorm z₁ (SetLike.coe (S.coverNormalIdeal h (R := R) T T6)) = supNorm z₂ (SetLike.coe (S.coverNormalIdeal h (R := R) T T6)) := by
  intro κ _ _ hκ z₁ z₂ hz
  have P := S.point_data_property T6 h (R := R) T (κ := κ)
  have P1 := P HT Hk HIn z₁
  have P2 := P HT Hk HIn z₂
  obtain ⟨α₁, ξ₁, ht0₁, ht1₁, hxu₁, P1'⟩ := P1
  obtain ⟨α₂, ξ₂, ht0₂, ht1₂, hxu₂, P2'⟩ := P2
  obtain ⟨hag₁, hv₁, hJ₁, hN₁⟩ := P1'
  obtain ⟨hag₂, hv₂, hJ₂, hN₂⟩ := P2'
  have hagree : ∀ (a : Aa) (x : S.ParameterRing),
      algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) a = S.toTensorChart h x →
        ξ₂ x = ξ₁ x := fun a x hax =>
    (hag₂ a x hax).trans ((hz a).symm.trans (hag₁ a x hax).symm)
  have hTv : S.tValue ξ₂ = S.tValue ξ₁ := hagree T _ HT
  have hC : S.constantValues ξ₂ = S.constantValues ξ₁ := by
    funext l
    obtain ⟨a, ha⟩ := Hv (MvPolynomial.X (Sum.inl l))
    exact (shiftedCoord_eq S ξ₂ l).trans ((hagree a _ ha).trans (shiftedCoord_eq S ξ₁ l).symm)
  have hX : S.xValues ξ₂ = S.xValues ξ₁ := by
    funext j
    obtain ⟨a, ha⟩ := Hx j
    exact hagree a _ ha
  have e₁ := S.eq_of_equal_tube_coordinates T6 hL hκ ξ₁ ξ₂ ht0₁ ht1₁ ht0₂ ht1₂ hTv hC hX (i₁ := α₁.1.1) (j₁ := α₁.1.2.1) (a₁ := α₁.1.2.2.1) (b₁ := α₁.1.2.2.2)
    (i₂ := α₂.1.1) (j₂ := α₂.1.2.1) (a₂ := α₂.1.2.2.1) (b₂ := α₂.1.2.2.2)
    α₁.2.1 α₁.2.2 _ _ hxu₁ hv₁ α₂.2.1 α₂.2.2 _ _ hxu₂ hv₂
  have e₂ := S.eq_of_equal_tube_coordinates T6 hL hκ ξ₂ ξ₁ ht0₂ ht1₂ ht0₁ ht1₁ hTv.symm hC.symm hX.symm (i₁ := α₂.1.1) (j₁ := α₂.1.2.1) (a₁ := α₂.1.2.2.1) (b₁ := α₂.1.2.2.2)
    (i₂ := α₁.1.1) (j₂ := α₁.1.2.1) (a₂ := α₁.1.2.2.1) (b₂ := α₁.1.2.2.2)
    α₂.2.1 α₂.2.2 _ _ hxu₂ hv₂ α₁.2.1 α₁.2.2 _ _ hxu₁ hv₁
  have hB₁ := (S.tube_norm_bound T6 hκ ξ₁ ht0₁ ht1₁ _ _ _ _ hxu₁ hv₁).2.2.1
  have hB₂ := (S.tube_norm_bound T6 hκ ξ₂ ht0₂ ht1₂ _ _ _ _ hxu₂ hv₂).2.2.1
  refine ⟨hJ₁.trans (e₁.1.symm.trans hJ₂.symm), hN₁.trans (Eq.trans ?_ hN₂.symm)⟩
  refine ((congrArg (max _) (mul_comm _ _)).trans hB₁).trans
    (Eq.trans ?_ ((congrArg (max _) (mul_comm _ _)).trans hB₂).symm)
  exact congrArg₂ (· * ·) e₁.1.symm (le_antisymm e₂.2 e₁.2)

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
