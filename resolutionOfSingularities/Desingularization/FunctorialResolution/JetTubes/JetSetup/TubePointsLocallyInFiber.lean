import Desingularization.FunctorialResolution.JetTubes.JetSetup.LocallyInFiber
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeTruncations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.UniversalFrames
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}

lemma tube_ideal_mem_chart_pow (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    {x : S.TubeRing i j} (hx : x ∈ TA.embeddingData.vanishingIdeal S.innerBound) :
    ∃ y : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm, algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) x =
      algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) TA.embeddingData.parameter ^ S.innerBound * y := by
  classical
  have hmem : algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm))
      (x * TA.embeddingData.jacobianDet g Jm ^ S.innerBound) *
      IsLocalization.Away.invSelf (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) ^ S.innerBound ∈
        TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm := by
    simp only [EtaleCoordinateChart.ambientChartAt, EtaleCoordinateChart.ambientChart, Subalgebra.mem_restrictScalars]
    refine Subalgebra.algebraMap_mem (integralClosure _ _) (Subtype.mk _ ?_)
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  have hu : algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm))
      (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) *
      IsLocalization.Away.invSelf (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) = 1 :=
    IsLocalization.Away.mul_invSelf _
  rw [map_mul] at hu
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, map_mul, map_pow]
  calc algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) x
      = algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) x *
          (algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) TA.embeddingData.parameter *
            algebraMap (S.TubeRing i j) (Localization.Away (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) (TA.embeddingData.jacobianDet g Jm) *
              IsLocalization.Away.invSelf (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm)) ^ S.innerBound := by
        rw [hu, one_pow, mul_one]
    _ = _ := by ring

theorem tube_point_locallyInFiber (TA : S.TubeChart i j h₁ h₂) {B : Type u} [CommRing B] [Algebra k B] (θ : S.TubeRing i j →+* B)
    (χ : S.ParameterRing →ₐ[k] B) (hI : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound, θ x ∈ Ideal.span {θ TA.embeddingData.parameter ^ S.innerBound})
    (hσ : ∀ c, χ (S.universalScalar c) = θ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))
    (hT : χ (MvPolynomial.X none) = θ TA.embeddingData.parameter)
    (hx : ∀ l, χ (S.universalFrameCoordinate l) = θ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))))
    : S.LocallyInFiber χ := by
  intro Λ _ _ _ π hπ
  set ρ : S.TubeRing i j →+* Λ := π.toRingHom.comp θ with hρ
  have hpar : ρ TA.embeddingData.parameter = π (χ (MvPolynomial.X none)) := by
    simp [ρ, hT]
  have hT' : ρ TA.embeddingData.parameter ^ S.innerBound = 0 := by rw [hpar]; exact hπ
  have hI' : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound, ρ x = 0 := by
    intro x hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hI x hx)
    have : ρ x = π c * ρ TA.embeddingData.parameter ^ S.innerBound := by
      simp only [ρ, RingHom.comp_apply, ← hc, map_mul, map_pow]; rfl
    rw [this, hT', mul_zero]
  have key := S.tube_point_in_fiber_of_nilpotent TA ρ hI' hT'
  have hu : S.uValues (π.comp χ) = fun l => ρ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) := by
    funext l
    rw [S.frameCoordinates_eq_eval]
    simp [ρ, hx]
  have hb : (S.baseMap (π.comp χ)).toRingHom = ρ.comp ((algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C) := by
    ext c
    show π (χ (S.universalScalar c)) = _
    simp [ρ, hσ]
  have ht : S.tValue (π.comp χ) = ρ TA.embeddingData.parameter := by
    rw [hpar]; rfl
  rw [hu, hb, ht]
  exact key

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
