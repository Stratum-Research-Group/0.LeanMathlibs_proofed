import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.BaseChange
import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.LocalizedReesModules
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementNearPoints
namespace Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.PairRings
universe u

section

noncomputable section

variable {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]

abbrev _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.awayAlgebraOfAway (s : B) : Algebra (Localization.Away s) (Localization.Away (algebraMap B KB s)) :=
  (IsLocalization.Away.map (Localization.Away s) (Localization.Away (algebraMap B KB s)) (algebraMap B KB) s).toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.awayAlgebraOfAway

instance _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.instIsScalarTowerAwayAway (s : B) : IsScalarTower B (Localization.Away s) (Localization.Away (algebraMap B KB s)) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change _ = IsLocalization.Away.map (Localization.Away s) (Localization.Away (algebraMap B KB s)) (algebraMap B KB) s
      (algebraMap B (Localization.Away s) x)
    rw [IsLocalization.Away.map, IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isBaseChange_comp {A K B KB C KC : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [CommRing C] [CommRing KC] [Algebra C KC] [Algebra B C] (a : A →+* B) (φ : K →+* KB)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (ψ : KB →+* KC) (QC : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData C KC)
    (h : @_root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData A K _ _ _ B KB _ _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom a) φ Q QB) (h' : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData ψ QB QC) :
    @_root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData A K _ _ _ C KC _ _ _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom ((algebraMap B C).comp a)) (ψ.comp φ) Q QC := by
  letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom a
  letI : Algebra A C := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom ((algebraMap B C).comp a)
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  exact (_root_.Desingularization.FunctorialResolution.GoodSetups.isBaseChange_properties A K B KB φ Q QB h).2.2.2.2 C KC ψ QC h'

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔞 IS : Ideal A} [Algebra k B]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap)) (s : B)
    (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS (Localization.Away s) (Localization.Away (algebraMap B KB s)) :=
  have _ : Nontrivial (Localization.Away s) := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.nontrivial_away s _ y hs
  have h₁ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.smooth_free_away s (Localization.Away s) (P.firstMap : A →+* B) P.relativeDimension P.smooth_first P.free_kaehler_first
  have h₂ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.smooth_free_away s (Localization.Away s) (P.secondMap : A →+* B) P.relativeDimension P.smooth_second P.free_kaehler_second
  { firstMap := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.algHomAway s P.firstMap
    secondMap := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.algHomAway s P.secondMap
    smooth_first := h₁.1
    smooth_second := h₂.1
    relativeDimension := P.relativeDimension
    free_kaehler_first := h₁.2
    free_kaehler_second := h₂.2
    map_ideal_eq := by
      change Ideal.map ((algebraMap B (Localization.Away s)).comp (P.firstMap : A →+* B)) 𝔞 =
        Ideal.map ((algebraMap B (Localization.Away s)).comp (P.secondMap : A →+* B)) 𝔞
      rw [← Ideal.map_map, ← Ideal.map_map]
      exact congrArg _ P.map_ideal_eq
    map_center_eq := by
      change Ideal.map ((algebraMap B (Localization.Away s)).comp (P.firstMap : A →+* B)) IS =
        Ideal.map ((algebraMap B (Localization.Away s)).comp (P.secondMap : A →+* B)) IS
      rw [← Ideal.map_map, ← Ideal.map_map]
      exact congrArg _ P.map_center_eq
    firstFractionMap := (algebraMap KB (Localization.Away (algebraMap B KB s))).comp P.firstFractionMap
    secondFractionMap := (algebraMap KB (Localization.Away (algebraMap B KB s))).comp P.secondFractionMap
    baseData := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesData (B' := Localization.Away s) (KB' := Localization.Away (algebraMap B KB s)) 𝔈B (IS.map P.firstMap)
    isBaseChange_first := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isBaseChange_comp (P.firstMap : A →+* B) P.firstFractionMap Q P.baseData _ _ P.isBaseChange_first
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isBaseChange_away (B' := Localization.Away s) (KB' := Localization.Away (algebraMap B KB s)) s P.baseData 𝔈B
        (IS.map P.firstMap) hR.2.2.1)
    isBaseChange_second := by
      have hQ2 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData P.baseData 𝔈B (IS.map P.secondMap) := by rw [← P.map_center_eq]; exact hR.2.2.1
      have h := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isBaseChange_away (B' := Localization.Away s) (KB' := Localization.Away (algebraMap B KB s)) s P.baseData 𝔈B
        (IS.map P.secondMap) hQ2
      rw [← P.map_center_eq] at h
      exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isBaseChange_comp (P.secondMap : A →+* B) P.secondFractionMap Q P.baseData _ _ P.isBaseChange_second h }

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway_relDim (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap))
    (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) : (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hR s y hs).relativeDimension = P.relativeDimension := rfl

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway_firstMap (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap))
    (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hR s y hs).firstMap : A →+* Localization.Away s) =
      (algebraMap B (Localization.Away s)).comp (P.firstMap : A →+* B) := rfl

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway_secondMap (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap))
    (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hR s y hs).secondMap : A →+* Localization.Away s) =
      (algebraMap B (Localization.Away s)).comp (P.secondMap : A →+* B) := rfl

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDatum_pairRingAway (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB)
    (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap)) (s : B) (y : Ideal B) [y.IsPrime] (hs : s ∉ y) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hR s y hs).baseData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule 𝔈B) (IS.map (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hR s y hs).firstMap) := by
  have := hR.1
  have := hR.2.1
  have h := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDatum_localizedReesData (B' := Localization.Away s) (KB' := Localization.Away (algebraMap B KB s)) s P.baseData 𝔈B
    (IS.map P.firstMap) hR
  have e : IS.map (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.pairRingAway P 𝔈B hR s y hs).firstMap = (IS.map P.firstMap).map (algebraMap B (Localization.Away s)) := by
    change Ideal.map ((algebraMap B (Localization.Away s)).comp (P.firstMap : A →+* B)) IS = _
    rw [← Ideal.map_map]; rfl
  rw [e]; exact h

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.PairRings
