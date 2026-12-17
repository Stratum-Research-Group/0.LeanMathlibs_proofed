import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormOfCommonRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConditionOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ExistenceOfLogLiftAlongEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LogLiftAlongEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.DominationUnderRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
universe u
namespace CommonChartRefinement
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

theorem dominates_trans {A B C : Subalgebra Λ K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem pullback_eq_spanIn_of_dominates {RT Ra R0 : Subalgebra Λ K} (hLocal : IsLocalSubalgebra RT) (hd : Dominates RT Ra) (hR0 : R0 ∈ F.X)
    (hd0 : Dominates Ra R0) : pullback F.X F.π RT = spanIn RT (pullback F.X F.π Ra) := by
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
    rintro f ⟨R, hRX, hdR, hf⟩
    have e : R = R0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.DominatingRestriction.eq_of_dominates_of_mem_space F hLocal hRX hR0 hdR (dominates_trans hd hd0)
    subst e
    exact Submodule.subset_span (Submodule.subset_span ⟨R, hRX, hd0, hf⟩)
  · refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
    intro f hf
    change f ∈ Submodule.span Ra _ at hf
    refine Submodule.span_induction
      (p := fun x _ => x ∈ Submodule.span RT {f | ∃ R ∈ F.X, Dominates RT R ∧ f ∈ F.π R}) ?_ ?_ ?_ ?_ hf
    · rintro g ⟨R, hRX, hdR, hg⟩
      exact Submodule.subset_span ⟨R, hRX, dominates_trans hd hdR, hg⟩
    · exact zero_mem _
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro r x _ hx
      have hr : (r : K) ∈ RT := hd.1 r.2
      exact Submodule.smul_mem (Submodule.span RT {f | ∃ R ∈ F.X, Dominates RT R ∧ f ∈ F.π R})
        (⟨(r : K), hr⟩ : RT) hx
end

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

set_option maxHeartbeats 1600000 in
theorem exists_zariskiChart_logLift_at_center (hB : FrobeniusLiftBase Λ p κ red s t φ) (hMono : LogCoordinatesMonomialUnderDomination (p := p) F) {T U : PointSpace Λ K}
    (hT : IsSncInvariantOpen F T) (hU : IsSncInvariantOpen F U) (hTLiesOverU : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver T U) (P : UntiltPoint Vp Λ K t)
    (hPX : P.R ∈ F.X) (hP1 : (1 : K) ∈ F.π P.R) (hlt : untiltIdealNorm F.X F.π P < 1)
    (RT : Subalgebra Λ K) (hLocal : RT ∈ T) (hcT : IsCenter P RT)
    (c : ZariskiChart p (frameBoundaryIdeal F) U) (hc : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1)
    (c₀ : ZariskiChart p (frameBoundaryIdeal F) T) (hRTc0 : RT ∈ spec c₀.A) :
    ∃ (c₁ : ZariskiChart p (frameBoundaryIdeal F) T) (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c₁.C) (Lr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c₀.C c₁.C),
      RT ∈ spec c₁.A ∧ c.A ≤ c₁.A ∧ (∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c₁.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (L.Φ s) = c₁.fch.ι ⟨a, ha'⟩) ∧
      c₀.A ≤ c₁.A ∧ c₀.n = c₁.n ∧ (∀ (a : K) (ha : a ∈ c₀.A) (ha' : a ∈ c₁.A) (s : c₀.S), Ideal.Quotient.mk _ s = c₀.fch.ι ⟨a, ha⟩ →
        Ideal.Quotient.mk _ (Lr.Φ s) = c₁.fch.ι ⟨a, ha'⟩) ∧
      ∃ Ra ∈ spec c.A, Ra ∈ U ∧ Dominates RT Ra ∧ (1 : K) ∉ pullback F.X F.π Ra := by
  classical
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hV : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨Ra, hRac, hcRa⟩ := hPt.cen_ex (w := UntiltPointSubalgebra.toLocalSeminorm hCy P) (A := c.A) (fun a ha => (hc a ha).1)
    (fun a ha => (hc a ha).2)
  have hRaU : Ra ∈ U := c.sub hRac
  obtain ⟨Ra0, hRa0, hdTa⟩ := hTLiesOverU RT hLocal
  have hcRa0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.isCenter_of_dominates hcT hdTa
  obtain ⟨⟨U0, hU0m, hUU0⟩, -, -, -⟩ := id hU
  obtain ⟨⟨T0, hT0m, hTT0⟩, -, -, -⟩ := id hT
  have hvar := hM.var hU0m
  have hUv : IsNormalVariety U := hV.openVar K U U0 hvar.1 hUU0 ⟨Ra, hRaU⟩
  have e0 : Ra = Ra0 := hPt.cen_uniq hUv hRaU hRa0 hcRa hcRa0
  rw [← e0] at hdTa
  have h1T : (1 : K) ∉ pullback F.X F.π RT :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.one_not_mem_pullback_of_isCenter F hM hT0m P hlt (hTT0.1 hLocal) hcT
  have h1a : (1 : K) ∉ pullback F.X F.π Ra :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.one_not_mem_pullback_of_isCenter F hM hU0m P hlt (hUU0.1 hRaU) hcRa
  have hRaU0 := hUU0.1 hRaU
  obtain ⟨J, -, hJ⟩ := id hU0m
  rw [hJ] at hRaU0
  obtain ⟨R0, hR0X, -, -, -, -, -, -, hdom0⟩ := hRaU0
  have hRTloc : IsLocalSubalgebra RT := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.DominatingRestriction.isLoc_of_mem_spec hRTc0
  have hπeq : pullback F.X F.π RT = spanIn RT ((AlgHom.id Λ K) '' pullback F.X F.π Ra) := by
    rw [AlgHom.coe_id, Set.image_id]
    exact pullback_eq_spanIn_of_dominates F hRTloc hdTa hR0X hdom0
  have hcomap : RT.comap (AlgHom.id Λ K) = RT := by
    ext x
    simp
  have hdomc : Dominates (RT.comap (AlgHom.id Λ K)) Ra := by
    rw [hcomap]
    exact hdTa
  have hcAT : ∀ a ∈ c.A, (AlgHom.id Λ K) a ∈ RT :=
    fun a ha => hdTa.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hRac ha)
  have hmon := hMono U T hU hT hTLiesOverU c c₀ Ra RT hRac hRTc0 hLocal hdTa h1T
  obtain ⟨c₁, L, Lr, hRTc1, hA1, hσ, hA01, hn01, hσr⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LogLiftAlongEmbedding.logLiftAlongEmbeddingWithRefinementExists Λ K K
    (AlgHom.id Λ K) j j F F p U T c c₀ Ra RT hRac hRTc0 hdomc hcAT h1T hπeq (by simpa using hmon)
  exact ⟨c₁, L, Lr, hRTc1, fun a ha => hA1 a ha, fun a ha ha' s hs => hσ a ha ha' s hs, hA01, hn01, hσr,
    Ra, hRac, hRaU, hdTa, h1a⟩
end

end CommonChartRefinement
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
