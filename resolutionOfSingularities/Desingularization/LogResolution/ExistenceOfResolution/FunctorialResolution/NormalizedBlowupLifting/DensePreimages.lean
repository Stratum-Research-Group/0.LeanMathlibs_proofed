import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BlowupIsoAwayFromCenter.BlowupIsoAwayFromCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.CentersOverNonRegularLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDenseDomain.DensePreimage
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentIdealSupport.SupportInZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ExistenceOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.DensePreimages
open AlgebraicGeometry CategoryTheory

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (hI : Er.I = E.I.comap q) : Er.I.subscheme ⟶ E.I.subscheme :=
  Scheme.IdealSheafData.subschemeMap Er.I E.I q
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr hI.symm.le)

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap_comp_subschemeι {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (hI : Er.I = E.I.comap q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E Er q hI ≫ E.I.subschemeι = Er.I.subschemeι ≫ q := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {K : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K)
    (V : S.Opens) (hV : Dense (V : Set S)) : Dense ((π ⁻¹ᵁ V : W.Opens) : Set W) := by
  obtain ⟨B, b, ν, hb, rfl, -, -, U, -, hUi, hUd'⟩ := h
  have hνU : IsIso (ν ∣_ U) := hUi
  have hbK : IsIso (b ∣_ K.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b K hb
  have hbd : Dense ((b ⁻¹ᵁ K.support.compl : B.Opens) : Set B) := by
    have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hb.1
    rw [Scheme.IdealSheafData.support_comap] at hd
    exact hd
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.dense_preimage_inf b K.support.compl hbd V hV
  have h2 : Dense ((b ⁻¹ᵁ V : B.Opens) : Set B) :=
    h1.mono (fun x hx => (show b x ∈ K.support.compl ⊓ V from hx).2)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.dense_preimage_of_dense_of_isIso_restrict ν U hUd' (b ⁻¹ᵁ V) h2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.DensePreimages
