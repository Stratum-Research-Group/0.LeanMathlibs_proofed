import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.DistinguishedBallCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeUnderDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BallRestrictionToOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogLiftStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CoordinateDeviation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryIdealNormPositivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal LiesOver IsSncInvariantOpen)
universe u

namespace DistinguishedBallCoordinates

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem one_not_mem_pull_of_untiltIdealNorm_lt_one (hM : ModelProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {W : PointSpace Λ K} (hWm : F.IsBlowupModel W)
    (P : UntiltPoint Vp Λ K t) (hlt : untiltIdealNorm F.X F.π P < 1) (R₀ : Subalgebra Λ K) (hR₀W : R₀ ∈ W)
    (hc : IsCenter P R₀) : (1 : K) ∉ pullback F.X F.π R₀ := by
  have hvar := hM.var hWm
  have hv1 : P.seminorm 1 = 1 := UnitBallSubalgebra.seminorm_one P
  have hmemR : ∀ R ∈ F.X, ∀ f ∈ F.π R, f ∈ R := fun R hR f hf =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.idealSheaf_subset F.inv F.idl hR hf
  intro h1
  obtain ⟨hX, hπ⟩ := (hvar.2.2.2.2.2 R₀).1 ⟨hR₀W, h1⟩
  have hbdd : BddAbove {x | ∃ R ∈ F.X, IsCenter P R ∧ ∃ f ∈ F.π R, x = P.seminorm f} :=
    ⟨1, by rintro x ⟨R, hR, hcR, f, hf, rfl⟩; exact (hcR.2 f (hmemR R hR f hf)).1⟩
  have := le_csSup hbdd ⟨R₀, hX, hc, 1, hπ, rfl⟩
  change P.seminorm 1 ≤ untiltIdealNorm F.X F.π P at this
  linarith

set_option maxHeartbeats 800000 in
theorem exists_isChartLift_of_isCenter_mem_spec (hM : ModelProperties Λ) (hX : ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots Vp) (hCy : UntiltFieldIsValued Vp) {j : ℕ}
    {F : EquivariantBoundaryVariety Λ K j} {W V : PointSpace Λ K} (hWm : F.IsBlowupModel W) (hVW : IsOpenSubspace V W)
    (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (R₀ : Subalgebra Λ K) (hR₀V : R₀ ∈ V)
    (hc : IsCenter P R₀) {U : PointSpace Λ K} (c₀ : ZariskiChart p (pullback F.X F.π) U) (hc₀ : R₀ ∈ spec c₀.A) :
    ∃ (jj : c₀.S →+* WittVector p O) (τ : Fin c₀.n → O), IsChartLift c₀ (AlgHom.id Λ K) P jj τ := by
  obtain ⟨⟨hPX, hP1, -, -⟩, hlt⟩ := hP
  have hvar := hM.var hWm
  have hR₀W : R₀ ∈ W := hVW.1 hR₀V
  let w := UntiltPointSubalgebra.toLocalSeminorm hCy P
  have h1 := one_not_mem_pull_of_untiltIdealNorm_lt_one hM hWm P hlt R₀ hR₀W hc
  set mm : K := ((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A) : K) with hmm
  have hpi : pullback F.X F.π R₀ = spanIn R₀ {mm} := c₀.pi R₀ hc₀
  have hmR : mm ∈ R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hc₀ (Subtype.property _)
  have hmπ : mm ∈ pullback F.X F.π R₀ := by rw [hpi]; exact Submodule.subset_span rfl
  have hlt1 : P.seminorm mm < 1 :=
    (hc.2 mm hmR).2.2 fun hu => h1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.one_mem_spanIn_of_isUnitIn hmπ hu)
  have hIW : IsCoherentIdeal W (pullback F.X F.π) := hvar.2.2.2.1.1
  have hIV : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hIW A hA (hAV.trans hVW.1)
  have hCo : IsCosupportedIn V (pullback F.X F.π) (pullback F.X F.π) := by
    intro R hR f hf
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hVW.2 hIV hR hf, 1, by
      rw [pow_one]; exact Submodule.subset_span hf⟩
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
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.exists_isChartLift_of_isCenter_of_monomial_lt_one hX hAC hCy c₀ P R₀ hc hc₀ hpos hlt1

end

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {n₀ : ℕ} (t : Fin n₀ → Λ) {j : ℕ}

set_option maxHeartbeats 1600000 in
theorem jacobianNormsReadOnTowerCharts_of_invertibleMonomialIdeal {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ}
    (F : InvertibleBoundaryVariety Λ K j p t) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hM : ModelProperties Λ) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension Λ)
    (hX : ChartPointExtendsAlongChartMap.{u}) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) (hδ : DimAddPDegreeEqOfDominates p F.toEquivariantBoundaryVariety)
    (hMono : LogCoordinatesMonomialUnderDomination (p := p) F.toEquivariantBoundaryVariety) (hS2a : StablePrincipalization.JacobianIsInvertibleMonomialIdeal Vp t F.toEquivariantBoundaryVariety) : JacobianNormsReadOnTowerCharts Vp t F.toEquivariantBoundaryVariety := by
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K) p]
    intro h0
    exact hB.p_ne_zero ((FaithfulSMul.algebraMap_injective Λ K) (h0.trans (map_zero _).symm))
  have hZF := hZ p κ red e n₀ s t φ hB K j F
  have hRkF := hRk p κ red e n₀ s t φ hB K hp0
  intro hAC V W W₂ hV hW hW₂ hWV hW₂W P hP a b ha hb
  obtain ⟨⟨hPX, hP1, ⟨R₂, hR₂W, hc₂⟩, hlt0⟩, hlt⟩ := id hP
  obtain ⟨⟨W20, hW20m, hWW20⟩, -, hsncW₂, -⟩ := id hW₂
  obtain ⟨⟨W0, hW0m, hWW0⟩, -, hsncW, -⟩ := id hW
  obtain ⟨⟨V0, hV0m, hVV0⟩, -, hsncV, -⟩ := id hV
  obtain ⟨R₁, hR₁W, hdom₂⟩ := hW₂W R₂ hR₂W
  have hc₁ := UnitBallSubalgebra.isCenter_of_dominates hc₂ hdom₂
  obtain ⟨R, hRV, hdom₁⟩ := hWV R₁ hR₁W
  have hc := UnitBallSubalgebra.isCenter_of_dominates hc₁ hdom₁
  have h12 := one_not_mem_pull_of_untiltIdealNorm_lt_one hM hW20m P hlt R₂ (hWW20.1 hR₂W) hc₂
  have h11 := one_not_mem_pull_of_untiltIdealNorm_lt_one hM hW0m P hlt R₁ (hWW0.1 hR₁W) hc₁
  have h10 := one_not_mem_pull_of_untiltIdealNorm_lt_one hM hV0m P hlt R (hVV0.1 hRV) hc
  have hPW : P ∈ boundaryPoints (Vp := Vp) (t := t) F.toEquivariantBoundaryVariety W := ⟨⟨hPX, hP1, ⟨R₁, hR₁W, hc₁⟩, hlt0⟩, hlt⟩
  obtain ⟨c, hRc, -⟩ := hZF V0 V R hV0m hVV0 hRV (hsncV R hRV) h10
  obtain ⟨c10, hR₁c10, -⟩ := hZF W0 W R₁ hW0m hWW0 hR₁W (hsncW R₁ hR₁W) h11
  obtain ⟨c20, hR₂c20, -⟩ := hZF W20 W₂ R₂ hW20m hWW20 hR₂W (hsncW₂ R₂ hR₂W) h12
  rcases F with ⟨F₀, hFp, hsc, hpinv⟩
  subst hFp
  have hAR₁ : c.A ≤ R₁ := fun x hx => hdom₁.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hRc hx)
  obtain ⟨c₁, L₁, hle₁, hR₁c₁, hσ1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftCharts.existsLogLiftAtBoundaryPoint Λ K j F₀ V W c c10 R R₁ hRc hR₁c10
    hdom₁.1 (fun x hx _ hu => by_contra fun hn => (hdom₁.2 ⟨hx, hn⟩).2 hu) hAR₁ h11
    (hMono V W hV hW hWV c c10 R R₁ hRc hR₁c10 hR₁W hdom₁ h11)
  have hAR₂ : c₁.A ≤ R₂ := fun x hx => hdom₂.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR₁c₁ hx)
  obtain ⟨c₂, L₂, hle₂, hR₂c₂, hσ2⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatPAdicLiftCharts.existsLogLiftAtBoundaryPoint Λ K j F₀ W W₂ c₁ c20 R₁ R₂ hR₁c₁ hR₂c20
    hdom₂.1 (fun x hx _ hu => by_contra fun hn => (hdom₂.2 ⟨hx, hn⟩).2 hu) hAR₂ h12
    (hMono W W₂ hW hW₂ hW₂W c₁ c20 R₁ R₂ hR₁c₁ hR₂c20 hR₂W hdom₂ h12)
  have d0 := hRkF (pullback F₀.X F₀.π) V c R hRc h10
  have d1 := hRkF (pullback F₀.X F₀.π) W c₁ R₁ hR₁c₁ h11
  have d2 := hRkF (pullback F₀.X F₀.π) W₂ c₂ R₂ hR₂c₂ h12
  have h₁ : c.n = c₁.n := hδ V W hV hW hWV R hRV R₁ hR₁W hdom₁ h11 c.n c₁.n d0 d1
  have h₂ : c₁.n = c₂.n := hδ W W₂ hW hW₂ hW₂W R₁ hR₁W R₂ hR₂W hdom₂ h12 c₁.n c₂.n d1 d2
  obtain ⟨j₂, τ₂, hl₂⟩ := exists_isChartLift_of_isCenter_mem_spec hM hX hAC hCy hW20m hWW20 P hP R₂ hR₂W hc₂ c₂ hR₂c₂
  obtain ⟨⟨J₂, hJ₂⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := F₀.p) (O := O) c₂.n c₂.S c₂.C j₂
  obtain ⟨⟨J₁, hJ₁⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := F₀.p) (O := O) c₁.n c₁.S c₁.C (j₂.comp L₂.Φ)
  obtain ⟨⟨J₀, hJ₀⟩, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := F₀.p) (O := O) c.n c.S c.C ((j₂.comp L₂.Φ).comp L₁.Φ)
  obtain ⟨⟨τ₁, hτ₁, -⟩, E₂, hE2c, hE2r, hE2s⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial Vp _ _ _ _ c₁.C c₂.C L₂ j₂ τ₂ J₂ J₁ hl₂.2.1 hJ₂ hJ₁
  obtain ⟨-, E₁, hE1c, hE1r, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.logLiftFormalExpansionFunctorial Vp _ _ _ _ c.C c₁.C L₁ (j₂.comp L₂.Φ) τ₁ J₁ J₀ hτ₁ hJ₁ hJ₀
  have hσ1' : ∀ (x : K) (hx : x ∈ c.A) (hx' : x ∈ c₁.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨x, hx⟩ →
      Ideal.Quotient.mk _ (L₁.Φ s) = c₁.fch.ι ⟨x, hx'⟩ := fun x hx _ s hs => hσ1 ⟨x, hx⟩ s hs
  have hσ2' : ∀ (x : K) (hx : x ∈ c₁.A) (hx' : x ∈ c₂.A) (s : c₁.S), Ideal.Quotient.mk _ s = c₁.fch.ι ⟨x, hx⟩ →
      Ideal.Quotient.mk _ (L₂.Φ s) = c₂.fch.ι ⟨x, hx'⟩ := fun x hx _ s hs => hσ2 ⟨x, hx⟩ s hs
  have hl₁ : IsChartLift c₁ (AlgHom.id Λ K) P (j₂.comp L₂.Φ) τ₁ :=
    ⟨fun x hx => hl₂.1 x (hle₂ hx), hτ₁, fun x s hs => hl₂.2.2 _ _ (hσ2 x s hs)⟩
  have ha' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F₀) V W P
      (untiltNorm Vp ((j₂.comp L₂.Φ) (c₁.C.definingEquation F₀.p)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h₁ E₁) : ℝ) :=
    ⟨c, c₁, h₁, L₁, j₂.comp L₂.Φ, τ₁, J₁, E₁, hle₁, hσ1', hl₁, hJ₁, hE1c, hE1r, rfl⟩
  have hb' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F₀) W W₂ P (untiltNorm Vp (j₂ (c₂.C.definingEquation F₀.p)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.jacobianDet h₂ E₂) : ℝ) :=
    ⟨c₁, c₂, h₂, L₂, j₂, τ₂, J₂, E₂, hle₂, hσ2', hl₂, hJ₂, hE2c, hE2r, rfl⟩
  obtain ⟨-, hu1, -⟩ := hS2a hAC V W hV hW hWV
  obtain ⟨-, hu2, -⟩ := hS2a hAC W W₂ hW hW₂ hW₂W
  exact ⟨c, c₁, c₂, h₁, h₂, L₁, L₂, j₂, τ₂, J₂, J₁, E₁, E₂, hle₁, hle₂, hσ1', hσ2', hl₂, hJ₂, hE1c, hE2c,
    hE1r, hE2s, hu1 P hPW _ _ ha ha', hu2 P hP _ _ hb hb'⟩

end
end DistinguishedBallCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
