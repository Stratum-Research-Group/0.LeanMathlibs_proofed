import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.AffineFromSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAlongCenters
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.isPureOfHeight_of_base_hypotheses {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureOfHeight (U.T2.level κ.L').2.V U.Ifff Er.c := by
  have hφ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hb
  have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.saturatedIdeal_comap_boundaryComplement hb
  have hπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hIf⟩ := hb
  intro W q hq
  set t : Γ((U.T2.level κ.L').2.V, W.1) :=
    (U.T2.level κ.L').2.V.presheaf.map (homOfLE le_top).op (U.secondTowerToBase.appTop Er.T') with ht
  have hsat : ∀ g, t * g ∈ U.Ifff.ideal W → g ∈ U.Ifff.ideal W := by
    intro g hg
    obtain ⟨k, hk⟩ := (hIf W (t * g)).1 hg
    exact (hIf W g).2 ⟨k + 1, by rw [pow_succ, mul_assoc]; exact hk⟩
  have htq : t ∉ q := by
    intro htq
    obtain ⟨y, hyJ, hty⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hq htq
    exact hyJ (hsat y hty)
  let a : PrimeSpectrum Γ((U.T2.level κ.L').2.V, W.1) := ⟨q, hq.1.1⟩
  have hyW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem W a
  have hys : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ U.Ifff.support := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem_support_iff U.Ifff W a).2 hq.1.2
  have hgen : ∀ z ∈ U.Ifff.support, z ⤳ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a → z = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a := by
    intro z hz hza
    obtain ⟨b, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_affineFromSpec_eq W (hza.mem_open W.1.isOpen hyW)
    have hba := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_specializes_iff W a b).1 hza
    have hJb := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem_support_iff U.Ifff W b).1 hz
    have hab : b = a := PrimeSpectrum.ext (le_antisymm hba (hq.2 ⟨b.2, hJb⟩ hba))
    rw [hab]
  have hyT : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ (U.T2.level κ.L').2.V.basicOpen t := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec_mem_basicOpen_iff W a t).2 htq
  have hyoff : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π := by
    have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∈ (U.T2.level κ.L').2.V.basicOpen (U.secondTowerToBase.appTop Er.T') := by
      have h0 := hyT
      rw [ht, Scheme.basicOpen_res] at h0
      exact h0.2
    rw [← Scheme.preimage_basicOpen_top] at h1
    change U.secondTowerToBase.base _ ∈ Er.EE.basicOpen Er.T' at h1
    rw [Scheme.mem_basicOpen_top] at h1
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a ∉ ((U.T2.level κ.L').2.π.support : Set _)
    rw [hπ, Scheme.IdealSheafData.support_comap]
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
      Set.mem_singleton_iff, forall_eq, not_not]
    rw [Scheme.mem_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow]
    exact (h1.pow _).mul (Er.w_unit.map _)
  let y' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π : Scheme.{u}) := ⟨_, hyoff⟩
  have hd1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.ringKrullDim_stalk_affineFromSpec W a
  have hd2 : ringKrullDim (Er.EE.presheaf.stalk (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).base y')) =
      ringKrullDim ((U.T2.level κ.L').2.V.presheaf.stalk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.affineFromSpec W).base a)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.ringKrullDim_stalk_openImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) y', ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.ringKrullDim_stalk_openImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι y']
    rfl
  have hs : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).base y' ∈ Er.I.support := by
    have h0 : y' ∈ (U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hys
    rw [hoff, Scheme.IdealSheafData.support_comap] at h0
    exact h0
  have hg : ∀ z ∈ (Er.I.support : Set Er.EE), z ⤳ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).base y' →
      z = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).base y' := by
    intro z hz hzy
    obtain ⟨w, rfl⟩ : z ∈ Set.range ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).base :=
      hzy.mem_open ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).isOpenEmbedding.isOpen_range ⟨y', rfl⟩
    have hwy : w ⤳ y' :=
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase).isOpenEmbedding.isInducing.specializes_iff.1 hzy
    have hw : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base w ∈ U.Ifff.support := by
      have h0 : w ∈ (Er.I.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).support := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hz
      rw [← hoff, Scheme.IdealSheafData.support_comap] at h0
      exact h0
    have h2 := hgen _ hw (hwy.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.continuous)
    have hwe : w = y' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.isOpenEmbedding.injective h2
    rw [hwe]
  have hc := Er.pure _ hs hg
  rw [hd2, hd1] at hc
  exact_mod_cast hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.pure_along_centers (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureAlongCenters.{u} p :=
  fun _ _ _ _ hH => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.isPureOfHeight_of_base_hypotheses (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.twoTowerBaseHypotheses_of_twoTowerHypotheses hH)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAlongCenters
