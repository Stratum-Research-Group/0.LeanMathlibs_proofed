import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.CenterIdealSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.SupportOperations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.WeightIdealSupport
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.IdealSupportOfDescent
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.idealSupport_of_descentQuasiCoherent {p : ℕ} [Fact p.Prime] (hQC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentMapsQuasiCompact.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.DescentIdealSupportInZeroLocus.{u} p := by
  intro Tr hTr κ δ E D hFl hD
  obtain ⟨hqcN, hqcφ⟩ := hQC Tr hTr κ δ E D hFl hD
  have hsq : D.φ ≫ D.ν ≫ D.Er.I.subschemeι = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase := hD.2.2.2.2.2.2.1
  have hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E D.Er D.q D.t := hD.1.1
  have hZb : IsClosed (D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) := Scheme.zeroLocus_isClosed _ _
  have hSN : IsClosed ((D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) :=
    hZb.preimage (D.ν ≫ D.Er.I.subschemeι).base.hom.continuous
  have hF : (D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} =
      D.φ.base ⁻¹' ((D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) := by
    rw [← hsq]; rfl
  have hJp : ((D.pushforwardProductIdeal δ).support : Set D.Nu) ⊆
      (D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_map_subset _ _ hSN (by rw [← hF]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_centerIdealProduct_subset hD))
  have hA : ((((D.pushforwardProductIdeal δ).comap D.φ) ^ δ.eJ * D.weightIdealProduct).support : Set D.U.Ifff.subscheme) ⊆
      D.φ.base ⁻¹' ((D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_mul_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_comap_subset _ _ hJp)) (by rw [← hF]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_weightIdealProduct_subset hD)
  have hJs : ((D.pushforwardWeightedIdeal δ).support : Set D.Nu) ⊆
      (D.ν ≫ D.Er.I.subschemeι).base ⁻¹' D.Er.EE.zeroLocus (U := ⊤) {D.Er.T'} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_map_subset _ _ hSN hA
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightZeroIdeal
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_map_subset _ _ (Scheme.zeroLocus_isClosed _ _)
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.support_pow_subset
  intro x hx
  have h1 := hJs hx
  rw [Set.mem_preimage, Scheme.zeroLocus_singleton]
  intro hmem
  have h3 : (D.ν ≫ D.Er.I.subschemeι).base x ∈ D.Er.EE.basicOpen D.Er.boundaryFunction := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E D.Er D.q D.t hUp, ← Scheme.preimage_basicOpen_top]
    show D.q.base ((D.ν ≫ D.Er.I.subschemeι).base x) ∈ E.EE.basicOpen E.T
    simpa [Scheme.Hom.comp_apply] using hmem
  have h2 : (D.ν ≫ D.Er.I.subschemeι).base x ∈ D.Er.EE.zeroLocus (U := ⊤) {D.Er.boundaryFunction} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.zeroLocus_rootParam]; exact h1
  rw [Scheme.zeroLocus_singleton] at h2
  exact h2 h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.stalksRegularAwayFromBoundary_of_descentQuasiCoherent {p : ℕ} [Fact p.Prime] (hQC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentMapsQuasiCompact.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.StalksRegularAwayFromBoundary.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.stalksRegularAwayFromBoundary_of_idealSupport (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.idealSupport_of_descentQuasiCoherent hQC)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.IdealSupportOfDescent
