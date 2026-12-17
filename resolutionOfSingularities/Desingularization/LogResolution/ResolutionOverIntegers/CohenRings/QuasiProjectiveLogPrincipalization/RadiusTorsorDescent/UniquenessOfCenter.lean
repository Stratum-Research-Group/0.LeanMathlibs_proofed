import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConditionOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianIdealConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace ChartLiftsOfBoundaryPoints
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem untiltIdealNorm_eq_of_eq_spanIn_singleton (W : PointSpace Λ K) (J : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) (R' : Subalgebra Λ K) (g : K)
    (hR' : R' ∈ W) (hc : IsCenter P R') (huniq : ∀ R₁ ∈ W, IsCenter P R₁ → R₁ = R') (hg : g ∈ R')
    (hJ : J R' = spanIn R' {g}) : untiltIdealNorm W J P = P.seminorm g := by
  let w := UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  have hwv : ∀ f, w.v f = P.seminorm f := fun _ => rfl
  have hgJ : g ∈ J R' := by rw [hJ]; exact Submodule.subset_span rfl
  apply IsGreatest.csSup_eq
  refine ⟨⟨R', hR', hc, g, hgJ, rfl⟩, ?_⟩
  rintro r ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  obtain rfl := huniq R₁ hR₁ hc₁
  rw [hJ] at hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  rw [show r • g = (r : K) * g from rfl, ← hwv, ← hwv, w.mul _ (hc.1 r.2) _ (hc.1 hg)]
  have h1 : w.v (r : K) ≤ 1 := (hc.2 _ r.2).1
  have h0 : 0 ≤ w.v g := w.nonneg g
  nlinarith

theorem isCenter_unique (hM : ModelProperties Λ) {W W0 : PointSpace Λ K} (hW0m : F.IsBlowupModel W0) (hWW0 : IsOpenSubspace W W0)
    (P : UntiltPoint Vp Λ K t) (hPX : P.R ∈ F.X) (hP1 : (1 : K) ∈ F.π P.R) (R' : Subalgebra Λ K) (hR'W : R' ∈ W)
    (hc : IsCenter P R') : ∀ R₁ ∈ W, IsCenter P R₁ → R₁ = R' := by
  let w := UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  have hvar := hM.var hW0m
  have hwX : w ∈ F.tube F.X := by rw [← hvar.2.2.2.2.1]; exact ⟨hPX, hP1, R', hWW0.1 hR'W, hc⟩
  obtain ⟨R₃, -, huniq⟩ := hM.centre hW0m hwX
  intro R₁ hR₁ hc₁
  exact (huniq R₁ ⟨hWW0.1 hR₁, hc₁⟩).trans (huniq R' ⟨hWW0.1 hR'W, hc⟩).symm

set_option maxHeartbeats 800000 in
theorem exists_isChartLift_of_mem_boundaryPoints (hX : ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots Vp) (hM : ModelProperties Λ) {W : PointSpace Λ K} (hW : IsSncInvariantOpen F W)
    (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F W) (R' : Subalgebra Λ K) (hR'W : R' ∈ W)
    (hc : IsCenter P R') (c' : ZariskiChart p (frameBoundaryIdeal F) W) (hR'c' : R' ∈ spec c'.A) :
    ∃ (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O), IsChartLift c' (AlgHom.id Λ K) P j' τ' := by
  obtain ⟨⟨hPX, hP1, -, hlt⟩, -⟩ := id hP
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, -, -⟩ := id hW
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have h1' := JacobianElements.one_not_mem_pullback_of_isCenter F hM hW0m P hlt (hWW0.1 hR'W) hc
  set mm : K := ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) with hmm
  have hpi : pullback F.X F.π R' = spanIn R' {mm} := c'.pi R' hR'c'
  have hmR : mm ∈ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'c' (Subtype.property _)
  have hmπ : mm ∈ pullback F.X F.π R' := by rw [hpi]; exact Submodule.subset_span rfl
  have hlt1 : P.seminorm mm < 1 := (hc.2 mm hmR).2.2 fun hu => h1' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.one_mem_spanIn_of_isUnitIn hmπ hu)
  let w := UntiltPointSubalgebra.toLocalSeminorm hCy P
  have hvar := hM.var hW0m
  have hIW : IsCoherentIdeal W0 (pullback F.X F.π) := hvar.2.2.2.1.1
  have hIV : IsCoherentIdeal W (pullback F.X F.π) := fun A hA hAV => hIW A hA (hAV.trans hWW0.1)
  have hCo : IsCosupportedIn W (pullback F.X F.π) (pullback F.X F.π) := by
    intro R₂ hR₂ f hf
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hWW0.2 hIV hR₂ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hwV : w ∈ F.tube W := ⟨hPX, hP1, R', hR'W, hc⟩
  have hpos0 := hM.pos hW0m hWW0 hIV hCo hwV
  have huniq := isCenter_unique Vp F hM hW0m hWW0 P hPX hP1 R' hR'W hc
  have hpos : 0 < P.seminorm mm := by
    rcases (w.nonneg mm).lt_or_eq with h | h
    · exact h
    exfalso
    have hle : idealNorm W (pullback F.X F.π) w ≤ 0 := by
      refine csSup_le ⟨w.v 0, R', hR'W, hc, 0, zero_mem _, rfl⟩ ?_
      rintro r ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
      obtain rfl := huniq R₁ hR₁ hc₁
      rw [hpi] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [show r • mm = (r : K) * mm from rfl, w.mul _ (hc.1 r.2) _ (hc.1 hmR), ← h, mul_zero]
    linarith
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.exists_isChartLift_of_isCenter_of_monomial_lt_one hX hAC hCy c' P R' hc hR'c' hpos hlt1

end
end ChartLiftsOfBoundaryPoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
