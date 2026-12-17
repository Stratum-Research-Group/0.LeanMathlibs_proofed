import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def PreimageIdealIsCoherent : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH),
    IsCoherentIdeal h.FH.X MM → IsCoherentIdeal h.Wa (componentPreimage h.O h.ρ (h.blowupCenterIdeal MM))

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem spanIn_blowupCenterIdeal_subset (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) :
    spanIn S (h.blowupCenterIdeal MM S) ⊆ h.blowupCenterIdeal MM S :=
  spanIn_spanIn_normalization_subset S _

theorem boundaryIdeal_subset_radicalIn_of_le_component (h : ComponentSetting p K) [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    (e : ℕ) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRW : R ∈ h.Wa) (hRO : R ≤ h.O)
    (hJJ : JJ R = componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R) (hcos1 : IsCosupportedIn h.closure (h.blowupCenterIdeal MM) h.boundaryIdealOnClosure) :
    pullback h.F.X h.F.π R ⊆ radicalIn R (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R) := by
  have hWv : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  have hKK := idealMul_powAddDivisorIdeal_eq JJ (h.D 0) e R
  have hmemJJ : ∀ x : K, x ∈ JJ R ↔
      ∃ hx : x ∈ R, ∀ hO : R ≤ h.O, h.ρ ⟨x, hO hx⟩ ∈ h.blowupCenterIdeal MM (residueSubalgebra h.O h.ρ R) := by
    intro x; rw [hJJ]; rfl
  set S := residueSubalgebra h.O h.ρ R with hS
  have hSHa : S ∈ h.closure := residueSubalgebra_mem_closure h (isOpenSubspace_self hWv) hRW hRO
  have hpow : ∀ f ∈ pullback h.F.X h.F.π R, ∃ n, f ^ n ∈ JJ R := by
    intro f hf
    have hfR := pullback_boundaryIdeal_subset h.F R hf
    obtain ⟨-, n, hn⟩ := hcos1 S hSHa (residueMap_mem_boundaryIdealOnClosure h hRW hRO hf (hRO hfR))
    refine ⟨n, (hmemJJ _).2 ⟨R.pow_mem hfR n, fun hO => ?_⟩⟩
    have e1 : (⟨f ^ n, hO (R.pow_mem hfR n)⟩ : h.O) = (⟨f, hRO hfR⟩ : h.O) ^ n := Subtype.ext (by simp)
    rw [e1, map_pow]; exact spanIn_blowupCenterIdeal_subset h MM S hn
  intro f hf
  obtain ⟨n, hn⟩ := hpow f hf
  refine ⟨pullback_boundaryIdeal_subset h.F R hf, n + n * e, ?_⟩
  rw [hKK]
  apply Submodule.subset_span
  rw [pow_add, pow_mul]
  exact Submodule.mul_mem_mul (Submodule.subset_span hn)
    (Submodule.mem_sup_left (Submodule.pow_mem_pow _ (Submodule.subset_span hn) e))

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {m : ℕ}

structure ComponentHypersurfaceData (c : NormalizedBlowupProperties.LevelExtensionData.{u} p m) (V0a : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) (Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K)
    (O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K) where
  KH : Type u
  [instField : Field KH]
  [instAlgebra : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH]
  ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH
  FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0
  j0 : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH
  MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH
  s2 : NormalizedBlowupProperties.ComponentIdealData c V0a Ja O ρ FH j0 MM

attribute [instance] ComponentHypersurfaceData.instField ComponentHypersurfaceData.instAlgebra

theorem ComponentHypersurfaceData.nonempty_of_componentIdealData {c : NormalizedBlowupProperties.LevelExtensionData.{u} p m} {V0a : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K} {Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}
    {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}
    (h : ∃ (KH : Type u) (_ : Field KH) (_ : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH) (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH)
      (FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0) (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH), NormalizedBlowupProperties.ComponentIdealData c V0a Ja O ρ FH j0 MM) :
    Nonempty (ComponentHypersurfaceData c V0a Ja O) := by
  obtain ⟨KH, _, _, ρ, FH, j0, MM, hs⟩ := h
  exact ⟨⟨KH, ρ, FH, j0, MM, hs⟩⟩

noncomputable def ComponentHypersurfaceData.toHypersurfaceSetting {c : NormalizedBlowupProperties.LevelExtensionData.{u} p m} {V0a : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K} {Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K}
    {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) c.K} (d : ComponentHypersurfaceData c V0a Ja O) (hO : O ∈ c.D 0)
    (hmod : c.F.IsBlowupModel (normalizedBlowup c.F.X Ja)) : ComponentSetting p c.K where
  F := c.F
  okF := c.okF
  m := m
  D := c.D
  dd := c.dd
  sat := c.sat
  Wa := normalizedBlowup c.F.X Ja
  model := hmod
  O := O
  hO := hO
  KH := d.KH
  ρ := d.ρ
  res := d.s2.1
  FH := d.FH
  hfr := d.s2.2.1

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentHypersurface
