import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.RestrictedSupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u

theorem existsTubePointWithSameIdealNorms (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ExistsTubePointWithSameIdealNorms Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V _ O _ _ _ Vp _ _ hStd P Q' r hP _ hB
  obtain ⟨c, j, j', τ, τ', hl, hl', hsc, hd⟩ := hB
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hA : c.A ≤ Q'.R := SupportRestriction.subalgebra_le_support_of_isChartLift hl'
  have hl'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') (SupportRestriction.restrictSupport hCy Q' hA) j' τ' := SupportRestriction.isChartLift_restrictSupport hCy hl'
  obtain ⟨Rc, hRVs, hcen⟩ := LiftSpecialization.exists_isCenter_mem_spec_of_isChartLift hCy c hl''
  have hcen' := (SupportRestriction.isCenter_restrictSupport_iff hCy Q' hA hcen.1).1 hcen
  have hRV := c.sub hRVs
  obtain ⟨W, ⟨J₀, hJ₀, rfl⟩, hVW⟩ := hStd.2.2.2
  have nV : ∀ R ∈ V, ∀ x : K', IsIntegral R x → x ∈ R := fun R hR x hx => by
    obtain ⟨A, hAc, hRA, -⟩ := hVW.2 R hR
    exact LiftSpecialization.mem_of_isIntegral_of_mem_spec hAc hRA hx
  set a₀ : c.A := ∏ i, c.xA i ^ c.C.α i with ha₀
  set m : K' := ((a₀ : c.A) : K') with hm
  set b : ℝ := (Vp.v (∏ i, τ' i ^ c.C.α i) : ℝ) with hb
  have hb1 : b < 1 := by rw [hb]; exact_mod_cast hl'.2.1.2.2
  have hb0 : b ≠ 0 := by
    rw [hb]; exact_mod_cast fun h => hl'.2.1.2.1 (Vp.eq_zero _ h)
  have hbnn : 0 ≤ b := NNReal.coe_nonneg _
  have hmv : Q'.seminorm m = b := LiftSpecialization.seminorm_coordinate_monomial_eq hCy hl'
  have hmA : m ∈ (SupportRestriction.restrictSupport hCy Q' hA).R := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a₀.2
  have hmv'' : (SupportRestriction.restrictSupport hCy Q' hA).seminorm m = b := by rw [SupportRestriction.restrictSupport_seminorm hCy Q' hA hmA, hmv]
  have hmq : a₀ ∉ SupportRestriction.kernelOn Q' hA := fun h =>
    (SupportRestriction.mem_kernelOn_iff Q' hA _).1 h (LiftSpecialization.isUnitIn_support_of_seminorm_ne_zero hCy Q' (hA a₀.2) (by rw [← hm, hmv]; exact hb0))
  have hm0 : m ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hmq
  have hmi : m⁻¹ ∈ (SupportRestriction.restrictSupport hCy Q' hA).R := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ hmq
  have hQs : (SupportRestriction.restrictSupport hCy Q' hA).R ∈ spec c.A := ⟨_, SupportRestriction.kernelOn_isPrime hCy Q' hA, rfl⟩
  have hQV : (SupportRestriction.restrictSupport hCy Q' hA).R ∈ V := c.sub hQs
  have h1 : (1 : K') ∈ pullback X'.F.X X'.F.π (SupportRestriction.restrictSupport hCy Q' hA).R := by
    rw [c.pi _ hQs]
    change (1 : K') ∈ Submodule.span (SupportRestriction.restrictSupport hCy Q' hA).R {m}
    have := Submodule.smul_mem (Submodule.span (SupportRestriction.restrictSupport hCy Q' hA).R {m})
      (⟨m⁻¹, hmi⟩ : (SupportRestriction.restrictSupport hCy Q' hA).R) (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hm0] at this
  have := LiftSpecialization.isLocalRing_support hCy (SupportRestriction.restrictSupport hCy Q' hA)
  have hX := LiftSpecialization.mem_space_of_mem_normalizedBlowup X'.F hJ₀ (S := (SupportRestriction.restrictSupport hCy Q' hA).R) (hVW.1 hQV) h1
  have hlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π (SupportRestriction.restrictSupport hCy Q' hA) < 1 := by
    refine lt_of_le_of_lt (Real.sSup_le ?_ hbnn) hb1
    rintro x ⟨R, hR, hc, f, hf, rfl⟩
    have := LiftSpecialization.isLocalRing_unitBall hCy (SupportRestriction.restrictSupport hCy Q' hA)
    obtain ⟨R₀, hR₀, d₀⟩ := LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
    have dS := LiftSpecialization.dominates_unitBall_of_isCenter hCy (SupportRestriction.restrictSupport hCy Q' hA) hcen
    have dR := LiftSpecialization.dominates_unitBall_of_isCenter hCy (SupportRestriction.restrictSupport hCy Q' hA) hc
    have e : R = R₀ := LiftSpecialization.eq_of_dominates_of_mem X'.F.var hR hR₀ dR ⟨d₀.1.trans dS.1, fun x hx => dS.2 (d₀.2 hx)⟩
    rw [← e] at d₀
    have hfp : f ∈ pullback X'.F.X X'.F.π Rc :=
      Submodule.subset_span ⟨R, hR, d₀, hf⟩
    rw [c.pi _ hRVs] at hfp
    exact LiftSpecialization.seminorm_le_of_mem_spanIn hCy (SupportRestriction.restrictSupport hCy Q' hA) hcen.1 (fun g hg => (hcen.2 g hg).1) (T := {m})
      (by rintro _ rfl; exact hmA) hbnn (by rintro _ rfl; exact hmv''.le) f hfp
  refine ⟨SupportRestriction.restrictSupport hCy Q' hA, ⟨hX.1, hX.2, ⟨_, hRV, hcen⟩, hlt⟩, ⟨c, j, j', τ, τ', hl, hl'', hsc, hd⟩, ?_⟩
  intro J hJ
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  congr 1
  ext x
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, (SupportRestriction.isCenter_restrictSupport_iff hCy Q' hA hc.1).1 hc, f, hf, SupportRestriction.restrictSupport_seminorm hCy Q' hA (hc.1 (hJ R hR hf))⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    have := LiftSpecialization.isLocalRing_unitBall hCy Q'
    have e := SupportRestriction.eq_of_mem_normalizedBlowup_of_dominates X'.F.var (hVW.1 hR) (hVW.1 hRV) (nV R hR) (nV _ hRV)
      (LiftSpecialization.dominates_unitBall_of_isCenter hCy Q' hc) (LiftSpecialization.dominates_unitBall_of_isCenter hCy Q' hcen')
    have hle : R ≤ (SupportRestriction.restrictSupport hCy Q' hA).R := by rw [e]; exact hcen.1
    exact ⟨R, hR, (SupportRestriction.isCenter_restrictSupport_iff hCy Q' hA hle).2 hc, f, hf, (SupportRestriction.restrictSupport_seminorm hCy Q' hA (hle (hJ R hR hf))).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
