import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelIdealPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelIdealPrincipalization

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {m : ℕ}

theorem exists_separationIdeals_divisorComponents (c : LevelExtensionData.{u} p m) : ∃ (N : ℕ) (Is : Fin N → IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K),
    (∀ i, c.F.IsAdmissibleIdeal c.F.X (Is i) ∧ ∀ R ∈ c.Vs, IsPrincipalAt (pullback c.F.X (Is i)) R) ∧
    ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K, c.F.IsBlowupModel W → (∀ i, ∀ R ∈ W, IsPrincipalAt (pullback c.F.X (Is i)) R) →
      ∀ R ∈ W, ∀ O ∈ c.D 0, ∀ O' ∈ c.D 0, O ≠ O' → ¬ (R ≤ O ∧ R ≤ O') := by
  have hsep := exists_separating_admissibleIdeal p c.K c.F c.okF c.D c.dd _ c.Ws c.Vs c.str
  have h2 : ∀ x : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K × Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K,
      ∃ I : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K,
      x.1 ∈ c.D 0 → x.2 ∈ c.D 0 → x.1 ≠ x.2 →
        c.F.IsAdmissibleIdeal c.F.X I ∧ (∀ R ∈ c.Vs, IsPrincipalAt (pullback c.F.X I) R) ∧
        ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K, c.F.IsBlowupModel W → (∀ R ∈ W, IsPrincipalAt (pullback c.F.X I) R) →
          ∀ R ∈ W, ¬ (R ≤ x.1 ∧ R ≤ x.2) := by
    intro x
    by_cases hx : x.1 ∈ c.D 0 ∧ x.2 ∈ c.D 0 ∧ x.1 ≠ x.2
    · obtain ⟨I, hI⟩ := hsep x.1 hx.1 x.2 hx.2.1 hx.2.2
      exact ⟨I, fun _ _ _ => hI⟩
    · exact ⟨c.F.π, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hx⟩
  choose S hS using h2
  have hT : {x : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K × Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K |
      (x.1 ∈ c.D 0 ∧ x.2 ∈ c.D 0) ∧ x.1 ≠ x.2}.Finite :=
    (((c.dd.1 0).1.prod (c.dd.1 0).1)).subset (fun x hx => hx.1)
  refine ⟨hT.toFinset.card, fun i => S (hT.toFinset.equivFin.symm i).1, fun i => ?_, ?_⟩
  · have hm := (hT.toFinset.equivFin.symm i).2
    rw [Set.Finite.mem_toFinset] at hm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    have h := hS _ h1 h2 h3
    exact ⟨h.1, h.2.1⟩
  · intro W hW hP R hR O hO O' hO' hne
    have hx : (O, O') ∈ hT.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨hO, hO'⟩, hne⟩
    refine (hS (O, O') hO hO' hne).2.2 W hW (fun R1 hR1 => ?_) R hR
    have h := hP (hT.toFinset.equivFin ⟨(O, O'), hx⟩) R1 hR1
    simpa using h

theorem isPrincipalAt_pullback_normalizedBlowup {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {W V V1 : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W)
    {J0 : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hV1 : V1 = normalizedBlowup V J0) {A : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hA : ∀ R ∈ V, IsPrincipalAt (pullback F.X A) R) : ∀ R' ∈ V1, IsPrincipalAt (pullback F.X A) R' := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  subst hV1
  intro R' hR'
  have hloc := ComponentHypersurface.isLocalSubalgebra_of_mem_normalizedBlowup hR'
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
  exact isPrincipalAt_pullback_of_dominates_liesOver hI F.var (hM.var hW).1 (hM.var hW).2.2.1.1 (hVW.1 hR) hloc hd (hA R hR)

theorem isPrincipalAt_pullback_of_isOpenSubspace {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {W V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W)
    {A : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hA : IsCoherentIdeal F.X A) (hP : ∀ R ∈ F.X, IsPrincipalAt A R) :
    ∀ R ∈ V, IsPrincipalAt (pullback F.X A) R := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hM := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties.{u} p
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  intro R hR
  obtain ⟨R0, hR0, hd⟩ := (hM.var hW).2.2.1.1 R (hVW.1 hR)
  exact isPrincipalAt_pullback_of_dominates hI F.var hA hR0 (PrincipalityTransfer.isLocalSubalgebra_of_mem_of_isNormalVariety hB (hM.var hW).1 (hVW.1 hR)) hd (hP R0 hR0)

theorem isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hJ : F.IsAdmissibleIdeal F.X J) : IsCosupportedIn F.X J F.π := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  intro R hR
  rw [← hI.pull_self F.var F.idl hR]
  exact hJ.2.2 R hR

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelIdealPrincipalization
