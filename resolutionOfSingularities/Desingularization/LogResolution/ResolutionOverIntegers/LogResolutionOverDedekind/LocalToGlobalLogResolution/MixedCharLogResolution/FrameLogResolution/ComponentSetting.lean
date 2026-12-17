import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH]

def conductor : IdealSheaf k KH := fun S => {x | x ∈ S ∧ ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S, x * y ∈ S}

def normalizationPushforward (Hn : PointSpace k KH) (M : IdealSheaf k KH) : IdealSheaf k KH :=
  fun S => {y | y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S ∧ ∀ S' ∈ Hn, Dominates S' S → y ∈ M S'}

def boundaryConductorIdeal (Hn : PointSpace k KH) (πH MM : IdealSheaf k KH) : IdealSheaf k KH :=
  fun S => spanIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) {x | ∃ a ∈ πH S, ∃ c ∈ conductor S, ∃ y ∈ normalizationPushforward Hn MM S, x = a * c * y}

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]

def componentPreimage (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (j : IdealSheaf k KH) : IdealSheaf k K :=
  fun R => {x | ∃ hx : x ∈ R, ∀ h : R ≤ O, ρ ⟨x, h hx⟩ ∈ j (residueSubalgebra O ρ R)}

def powAddDivisorIdeal (JJ : IdealSheaf k K) (Ds : Set (Subalgebra k K)) (e : ℕ) : IdealSheaf k K := idealAdd (idealPow JJ e) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds)

end

structure ComponentSetting (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] where
  F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0
  okF : IsAdmissibleFrame p true F
  m : ℕ
  D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
  dd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D
  sat : IsComponentFiberSaturated F D
  Wa : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  model : F.IsBlowupModel Wa
  O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K
  hO : O ∈ D 0
  KH : Type u
  [instFieldResidueField : Field KH]
  [instAlgebraResidueField : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH]
  ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH
  res : IsResidueMap O ρ
  FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0
  hfr : IsComponentFrame F Wa O ρ FH

attribute [instance] ComponentSetting.instFieldResidueField ComponentSetting.instAlgebraResidueField

namespace ComponentSetting
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)

noncomputable def closure : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH := componentClosure h.Wa h.O h.ρ

noncomputable def boundaryIdealOnClosure : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH := pullbackAlong h.Wa h.O h.ρ (pullback h.F.X h.F.π)

noncomputable def blowupCenterIdeal (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH := boundaryConductorIdeal h.FH.X h.boundaryIdealOnClosure MM

def OffOtherComponents (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) : Prop := ∀ O' ∈ h.D 0, O' ≠ h.O → ¬ R ≤ O'

end ComponentSetting

def UnitMulMonomialOfVanishingLocusInParameters : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A], IsRegularLocalRing A →
  ∀ {r : ℕ} (x : Fin r → A), IsPartOfRegularSystemOfParameters A x → ∀ g : A, g ≠ 0 → (∏ l, x l) ∈ (Ideal.span {g}).radical →
    ∃ (γ : Fin r → ℕ) (c : Aˣ), g = c * ∏ l, x l ^ γ l

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
