import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ZariskiChartsOfWindows
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

namespace ChartLiftSupremum

def ExistsChartLiftOfBase : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop) (V : PointSpace Λ K) (T : IdealSheaf Λ K) (r₀ : ℕ),
  WindowPremises κ t Vp F → WindowHypotheses (p := p) F eqv V T r₀ →
  ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∃ (c : ZariskiChart p (pullback F.X F.π) V) (jj : c.S →+* WittVector p O) (τ : Fin c.n → O),
    IsChartLift c (AlgHom.id Λ K) P jj τ

set_option maxHeartbeats 800000 in
theorem existsChartLiftOfBase_of_finiteNormalization (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) :
    ExistsChartLiftOfBase Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ hP hW P hPz
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  obtain ⟨hFp, hsc1, -, hCy, -, -, hAC⟩ := hP
  have hW' := hW
  obtain ⟨⟨W, hWm, hVW⟩, hsnc, -⟩ := hW
  obtain ⟨⟨hPX, hP1, ⟨R₀, hR₀V, hc⟩, hlt⟩, -⟩ := hPz
  have hvar := hM.var hWm
  have hR₀W : R₀ ∈ W := hVW.1 hR₀V
  let w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hCy P
  have hv1 : P.seminorm 1 = 1 := w.one
  have hmemR : ∀ R ∈ F.X, ∀ f ∈ F.π R, f ∈ R := fun R hR f hf => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR hf
  have h1 : (1 : K) ∉ pullback F.X F.π R₀ := by
    intro h1
    obtain ⟨hX, hπ⟩ := (hvar.2.2.2.2.2 R₀).1 ⟨hR₀W, h1⟩
    have hbdd : BddAbove {x | ∃ R ∈ F.X, IsCenter P R ∧ ∃ f ∈ F.π R, x = P.seminorm f} :=
      ⟨1, by rintro x ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (hmemR R hR f hf)).1⟩
    have := le_csSup hbdd ⟨R₀, hX, hc, 1, hπ, rfl⟩
    change P.seminorm 1 ≤ untiltIdealNorm F.X F.π P at this
    linarith
  obtain ⟨c₀, hc₀, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.InvertibleBoundaryChart.exists_zariskiChart_of_windowHypotheses hB hFN hZ F hFp hsc1 hW' hR₀V h1
  set mm : K := (((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A)) : K) with hmm
  have hpi : pullback F.X F.π R₀ = spanIn R₀ {mm} := c₀.pi R₀ hc₀
  have hmR : mm ∈ R₀ := ChartLiftSupremum.CoherentIdealMembership.le_of_mem_spec hc₀ (∏ i, c₀.xA i ^ c₀.C.α i : c₀.A).2
  have hmπ : mm ∈ pullback F.X F.π R₀ := by rw [hpi]; exact Submodule.subset_span rfl
  have hlt1 : P.seminorm mm < 1 := (hc.2 mm hmR).2.2 fun hu => h1 (ChartLiftSupremum.CoherentIdealMembership.one_mem_spanIn_of_isUnit hmπ hu)
  have hIW : IsCoherentIdeal W (pullback F.X F.π) := hvar.2.2.2.1.1
  have hIV : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hIW A hA (hAV.trans hVW.1)
  have hCo : IsCosupportedIn V (pullback F.X F.π) (pullback F.X F.π) := by
    intro R hR f hf
    exact ⟨ChartLiftSupremum.CoherentIdealMembership.mem_of_mem_isCoherentIdeal hVW.2 hIV hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hwV : w ∈ F.tube V := ⟨hPX, hP1, R₀, hR₀V, hc⟩
  have hwX : w ∈ F.tube F.X := by rw [← hvar.2.2.2.2.1]; exact ⟨hPX, hP1, R₀, hR₀W, hc⟩
  have hpos0 := hM.pos hWm hVW hIV hCo hwV
  have hpos : 0 < P.seminorm mm := by
    rcases (w.nonneg mm).lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨R', -, huniq⟩ := hM.centre hWm hwX
    have hle : idealNorm V (pullback F.X F.π) w ≤ 0 := by
      refine csSup_le ⟨w.v 0, R₀, hR₀V, hc, 0, zero_mem _, rfl⟩ ?_
      rintro x ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
      have e : R₁ = R₀ := (huniq R₁ ⟨hVW.1 hR₁, hc₁⟩).trans (huniq R₀ ⟨hR₀W, hc⟩).symm
      subst e
      rw [hpi] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [show r • mm = (r : K) * mm from rfl, w.mul _ (hc.1 r.2) _ (hc.1 hmR), ← h, mul_zero]
    linarith
  obtain ⟨jj, τ, hl⟩ := ChartLiftSupremum.exists_isChartLift_of_pos_of_lt_one hX hAC hCy c₀ P R₀ hc hc₀ hpos hlt1
  exact ⟨c₀, jj, τ, hl⟩

end ChartLiftSupremum

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum

theorem hasUntiltIdealNormLeSupremum_of_finiteNormalization (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) :
    HasUntiltIdealNormLeSupremum Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F eqv V T r₀ hP hW J₁ hJ₁ _ P hPz
  exact untiltIdealNorm_le_supremum F V T hW.1.choose_spec.2.2 hJ₁ P
    (inBall_self (existsChartLiftOfBase_of_finiteNormalization Λ p κ red s t φ hFN hZ hX hB K Vp F eqv V T r₀ hP hW P hPz) _)

theorem hasSupremumEqIdealNormOnMoveClosedSet_of_finiteNormalization (hFN : FiniteNormalization Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ) (hX : ChartPointExtendsAlongChartMap.{u}) (hWin : NormLeOnClosedBallOfOpenBall Λ)
    (hSh : OpenBallShadowExists Λ p κ red s t φ) : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ Vp j F om eqv V T r₀ hP hW J₁ hJ₁ hInv hCo TTT hTTT hcl P hPT
  have hPZ := hTTT hPT
  have hAC := hP.2.2.2.2.2.2
  refine supremum_eq_untiltIdealNorm F V T P (inBall_self (existsChartLiftOfBase_of_finiteNormalization Λ p κ red s t φ hFN hZ hX hB K Vp F eqv V T r₀ hP hW P hPZ) _)
    hW.1.choose_spec.2.2 hJ₁ ?_
  refine hWin K Vp t F eqv V T r₀ hAC hW J₁ hJ₁ hInv hCo P hPZ ?_
  intro Q hQ
  obtain ⟨Q', hQ'Z, hQ'B, hQQ'⟩ := hSh hB K Vp F eqv V T r₀ hP hW P hPZ Q hQ
  rw [hQQ' J₁ hJ₁]
  exact ((hcl P hPT Q' hQ'Z ⟨Or.inr hQ'B, hQ'Z⟩).2).le

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
