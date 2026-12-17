import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousMapsAndComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.TowerHomogeneityCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneousIdealProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.TowerCenterIdeals
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.centerIdealHomogeneous_of_tower {p : ℕ} [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.TowerIdealsHomogeneous.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p := by
  intro Tr κ δ E X hX
  obtain ⟨hK1, hK2⟩ := hT Tr κ δ E X hX
  obtain ⟨-, -, -, -, -, hν, -, hgN, hgY, -, hφ, hwt, -⟩ := hX.2.2.1.1
  have hbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong X.D.φ (X.D.pushforwardProductIdeal δ) := hX.2.2.2.1
  have : IsNoetherian X.D.Nu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isNoetherian_normalizedBlowup X.D hν
  have : QuasiCompact X.D.φ :=
    _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf X.D.φ (X.D.pushforwardProductIdeal δ) from hbl)
  have hLL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal X.D.gY (X.D.centerIdealProduct δ) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_mul _ hgY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_prod _ hgY _ _ fun j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_pow _ hgY (hK1 j) _)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_prod _ hgY _ _ fun j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_pow _ hgY (hK2 j) _)
  have hJp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal X.D.gN (X.D.pushforwardProductIdeal δ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_map hgN hgY hφ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_pow _ hgY hLL _)
  have hIS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal X.D.gY X.D.weightIdealProduct :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_prod _ hgY _ _ fun l _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_of_weight _ (hwt l)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_map hgN hgY hφ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_mul _ hgY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_pow _ hgY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.isHomogeneous_comap hgN hgY hφ hJp) _) hIS)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.TowerCenterIdeals
