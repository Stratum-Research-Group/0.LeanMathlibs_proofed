import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_comp_of_closure {X Y W : Scheme.{u}} (g : X ⟶ Y) (ι : Y ⟶ W) [IsProper g] [IsOpenImmersion ι]
    [QuasiCompact ι] (h : closure (Set.range (g ≫ ι).base) ⊆ Set.range ι.base) : IsProper (g ≫ ι) := by
  have hgE : ValuativeCriterion.Existence g := by
    have : (ValuativeCriterion.Existence ⊓ @QuasiCompact) g := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact this.1
  have hUC : UniversallyClosed (g ≫ ι) := by
    apply UniversallyClosed.of_valuativeCriterion
    intro S
    obtain ⟨pt⟩ : Nonempty (Spec (.of S.K)) := inferInstance
    have hw := congrArg (fun f => f.base pt) S.commSq.w
    have hr : Set.range S.i₂.base ⊆ Set.range ι.base := by
      rintro _ ⟨y, rfl⟩
      apply h
      have hs : (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))).base pt ⤳ y := by
        refine (PrimeSpectrum.le_iff_specializes (R := S.R)
          ((Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))).base pt) y).mp ?_
        intro r hr
        have h0 : algebraMap S.R S.K r ∈ pt.asIdeal := hr
        have hbot : pt.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ _ pt.isPrime
        rw [hbot, Ideal.mem_bot] at h0
        have : r = 0 := IsFractionRing.injective S.R S.K (by rw [h0, map_zero])
        rw [this]; exact Ideal.zero_mem _
      have hs2 := hs.map S.i₂.base.hom.continuous
      rw [specializes_iff_mem_closure] at hs2
      refine closure_mono ?_ hs2
      rw [Set.singleton_subset_iff]
      exact ⟨S.i₁.base pt, by simpa using hw⟩
    let i₂' := IsOpenImmersion.lift ι S.i₂ hr
    have hsq : CommSq S.i₁ (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))) g i₂' := by
      constructor
      apply (cancel_mono ι).mp
      simp only [Category.assoc, i₂', IsOpenImmersion.lift_fac]
      exact S.commSq.w
    let S' : ValuativeCommSq g := ⟨S.R, S.K, S.i₁, i₂', hsq⟩
    obtain ⟨⟨l, hl1, hl2⟩⟩ := (hgE S').exists_lift
    exact ⟨⟨⟨l, hl1, by
      change l ≫ g ≫ ι = S.i₂
      rw [← Category.assoc, hl2]
      exact IsOpenImmersion.lift_fac ι S.i₂ hr⟩⟩⟩
  exact ⟨⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_tower_map {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ}
    {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j ≤ L, IsProper (T.toBase j)
  | 0, _ => by show IsProper (𝟙 _); infer_instance
  | j + 1, hj => by
    have h1 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerStepProperIsoOffBoundary p Tr hR s0 X0 I L Θ D T J K hT) j (by omega)).1
    have h2 := isProper_tower_map hR hT j (by omega)
    show IsProper (T.ν j ≫ T.toBase j); infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.windowData_noetherian {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) :
    IsLocallyNoetherian X.V ∧ TopologicalSpace.NoetherianSpace X.V := by
  have := X.crs.2.1
  have := X.crs.2.2.1
  have : IsLocallyNoetherian X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian X.str
  have : CompactSpace X.V := QuasiCompact.compactSpace_of_compactSpace X.str
  have : IsNoetherian X.V := ⟨⟩
  exact ⟨inferInstance, inferInstance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.twoTowerBaseHypotheses_of_twoTowerHypotheses {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U := by
  obtain ⟨hR, hκ, hr, -, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -, a12, a13, a14⟩ := h
  exact ⟨hR, hκ, hr, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a12, a13, a14⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
