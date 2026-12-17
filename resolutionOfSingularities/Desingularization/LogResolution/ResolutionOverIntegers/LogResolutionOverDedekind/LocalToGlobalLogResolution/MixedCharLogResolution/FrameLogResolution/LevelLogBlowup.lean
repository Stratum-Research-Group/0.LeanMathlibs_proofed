import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SeparationIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelIdealPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem existsLevelLogBlowupData (hSD : NormalizedBlowupProperties.SncDivisorTailOfPrincipal.{u} p) (hK3 : SncOfSncForSubdivisorLogBlowup.{u} p) (hTR : ToricResolutionMonomialIdeal.{u} p)
    (hSDC : GoodSetOfSncOpenInModel.{u} p) (m : ℕ) : NormalizedBlowupProperties.ExistsLevelLogBlowupData.{u} p m := by
  intro hS c
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  obtain ⟨Vs0, hLB0, hVs0⟩ := exists_isLogBlowup_isPrincipalAt_levelIdeal hTR hSDC c
  obtain ⟨J0, -, -, -, hJ0⟩ := id hLB0
  obtain ⟨W0, hW0, hVs0W0⟩ := logBlowupOpenInModel p c.K c.F c.D c.okF c.dd c.Ws c.Vs Vs0 c.str.1 c.str.2.1 hLB0
  have htube := tubeLogBlowupEq p c.K c.F c.D c.okF c.Ws c.Vs Vs0 c.str.1 c.str.2.1 hLB0
  obtain ⟨hDD', hDS', hSnc', -⟩ := divisorTailProperties_of_sncDivisorTailOfPrincipal p hSD c.K c.F c.D c.okF c.dd
  obtain ⟨N, Is, hIs, hsepW⟩ := exists_separationIdeals_divisorComponents c
  let I' : Fin (c.l + N) → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K := Fin.append c.I Is
  have hIZ : IdealsCosupportedInBoundary c.F I' := by
    intro i
    refine Fin.addCases (motive := fun i => IsCoherentIdeal c.F.X (I' i) ∧ IsCosupportedIn c.F.X (I' i) c.F.π)
      (fun i => ?_) (fun i => ?_) i
    · simp only [I', Fin.append_left]; exact c.hI i
    · simp only [I', Fin.append_right]; exact ⟨(hIs i).1.1, isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal c.F (hIs i).1⟩
  have hIpr : ∀ i, ∀ R ∈ Vs0, IsPrincipalAt (pullback c.F.X (I' i)) R := by
    intro i
    refine Fin.addCases (motive := fun i => ∀ R ∈ Vs0, IsPrincipalAt (pullback c.F.X (I' i)) R)
      (fun i => ?_) (fun i => ?_) i
    · simp only [I', Fin.append_left]
      exact isPrincipalAt_pullback_of_isOpenSubspace c.F hW0 hVs0W0 (c.hI i).1 (fun R hR => (c.prX R hR).2.2.2 i)
    · simp only [I', Fin.append_right]
      exact isPrincipalAt_pullback_normalizedBlowup c.F c.str.1 c.str.2.1 hJ0 (hIs i).2
  have hab : ∀ R ∈ Vs0, IsPrincipalAt (pullback c.F.X c.a) R ∧ IsPrincipalAt (pullback c.F.X c.b) R := fun R hR =>
    ⟨isPrincipalAt_pullback_normalizedBlowup c.F c.str.1 c.str.2.1 hJ0 (fun R hR => (c.prVs R hR).1) R hR,
      isPrincipalAt_pullback_normalizedBlowup c.F c.str.1 c.str.2.1 hJ0 (fun R hR => (c.prVs R hR).2) R hR⟩
  have hnear0 : IsTubeNeighborhood c.F Vs0 (sublevelSet c.F c.a c.b (Real.exp (-((((c.n₀ : ℚ) / c.r : ℚ)) : ℝ)))) := by
    rw [← level_eq]
    obtain ⟨hL, O, hO, hCO, hOt⟩ := c.str.2.2.2.2
    refine ⟨hL, O, hO, hCO, fun w hw => ?_⟩
    have h : w ∈ c.F.tube c.Vs ∩ c.F.normSphere := ⟨hOt hw, hw.2⟩
    rw [← htube] at h
    exact h.1
  have hstr0 : IsSncStructureNear c.F (fun i => c.D i.succ)
      (sublevelSet c.F c.a c.b (Real.exp (-((((c.n₀ : ℚ) / c.r : ℚ)) : ℝ)))) W0 Vs0 :=
    ⟨hW0, hVs0W0, fun R hR _ => (hSnc' W0 hW0 R (hVs0W0.1 hR) (hVs0 R hR).1).1,
      fun R hR => (hVs0 R hR).1.2, hnear0⟩
  have hrQ : (0 : ℚ) < c.r := by exact_mod_cast c.hr
  have hq0 : (0 : ℚ) ≤ (c.n₀ : ℚ) / c.r := by positivity
  have hq01 : (c.n₀ : ℚ) / c.r < (c.n₁ : ℚ) / c.r :=
    div_lt_div_of_pos_right (by exact_mod_cast c.hn.1) hrQ
  obtain ⟨Ja, hMl, Vs1, V0, hLB1, hO1, hO2, hNear⟩ := hS c.K c.F c.okF (fun i => c.D i.succ) hDD' (hDS' c.sat)
    c.a c.b c.qa c.qb _ _ hq0 hq01 W0 Vs0 hstr0 hab (c.l + N) I' hIZ hIpr
  obtain ⟨J1, -, -, -, hJ1⟩ := id hLB1
  have hJam : c.F.IsBlowupModel (normalizedBlowup c.F.X Ja) := ⟨Ja, hMl.1, rfl⟩
  have hV0 : ∀ R ∈ V0, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) c.D R ∧
      IsPrincipalAt (pullback c.F.X (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties.levelIdeal c.F c.a c.b c.r c.n₂)) R := by
    intro R hR
    have hRa := hO2.1 hR
    have hm : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback c.F.X c.F.π) (fun i => c.D i.succ) R := by
      by_cases h1 : (1 : c.K) ∈ pullback c.F.X c.F.π R
      · exact isSncWithDivisors_of_off_boundary p c.K c.F _ c.okF hDD' _ hJam R hRa h1
      · exact ⟨(hMl.2 R hRa).1 h1, (hMl.2 R hRa).2.1⟩
    have hsub := isLogBlowup_of_isLogBlowup_tail p c.K (pullback c.F.X c.F.π) c.D Vs0 Vs1
    exact ⟨hK3 c.K c.F c.D c.okF c.dd W0 Vs0 hW0 hVs0W0 (fun R hR => (hVs0 R hR).1) (Finset.univ.erase 0) Vs1
      (hsub.2.1.1 hLB1) R (hO1.1 hR) ((hsub.2.2 R).1 hm),
      isPrincipalAt_pullback_normalizedBlowup c.F hW0 hVs0W0 hJ1 (fun R hR => (hVs0 R hR).2) R (hO1.1 hR)⟩
  have hN1 : IsTubeNeighborhood c.F V0 (sublevelSet c.F c.a c.b (level c.r c.n₁)) := by rw [level_eq]; exact hNear
  have hN2 : IsTubeNeighborhood c.F V0 (sublevelSet c.F c.a c.b (level c.r c.n₂)) :=
    isTubeNeighborhood_of_subset c.F (sublevelSet_mono c.F c.a c.b (level_le_of_le c.hr (le_of_lt c.hn.2.1))) hN1
  refine ⟨Vs0, Vs1, V0, Ja, hLB0, ⟨W0, hW0, hVs0W0⟩, hVs0, ?_, ?_, hLB1, hO1, hO2, hV0, hN1, ?_⟩
  · refine ⟨hMl.1, fun R hR => ⟨(hMl.2 R hR).1, (hMl.2 R hR).2.1, fun i => ?_⟩⟩
    have := (hMl.2 R hR).2.2 (Fin.castAdd N i)
    simpa [I'] using this
  · intro R hR O hO O' hO' hne
    refine hsepW _ hJam (fun i R hR => ?_) R hR O hO O' hO' hne
    have := (hMl.2 R hR).2.2 (Fin.natAdd c.l i)
    simpa [I'] using this
  · exact (level_open_tube_neighborhood p c.K c.F c.okF c.a c.b c.qa c.qb _ V0 hJam hO2 c.r c.n₂ c.n₃ c.hr c.hn.2.2.1
      (fun R hR => (hV0 R hR).2) hN2).1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
