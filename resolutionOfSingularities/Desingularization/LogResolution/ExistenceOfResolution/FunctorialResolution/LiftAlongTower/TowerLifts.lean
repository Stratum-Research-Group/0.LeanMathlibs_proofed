import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.GenericPointMorphism
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.TowerLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_of_isIso_over_open {V V' T : Scheme.{u}} (ν : V' ⟶ V) (O : V.Opens) [IsIso (ν ∣_ O)]
    (k0 : T ⟶ V) (hk0 : ∀ z, k0.base z ∈ O) : ∃ k : T ⟶ V', k ≫ ν = k0 := by
  have hr : Set.range k0.base ⊆ Set.range O.ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hk0 z
  refine ⟨IsOpenImmersion.lift O.ι k0 hr ≫ inv (ν ∣_ O) ≫ (ν ⁻¹ᵁ O).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
    IsOpenImmersion.lift_fac]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_of_isIso_off_support {V V' T : Scheme.{u}} (ν : V' ⟶ V) (I : V.IdealSheafData) [IsIso (ν ∣_ I.support.compl)]
    (k0 : T ⟶ V) (hk0 : ∀ z, k0.base z ∉ I.support) : ∃ k : T ⟶ V', k ≫ ν = k0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_of_isIso_over_open ν I.support.compl k0 hk0

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_along_tower_step {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0}
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) (j : ℕ) (hj : j < L) (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (l : Spec (CommRingCat.of R) ⟶ (T.level j).2.V) (hgen : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ l).base z ∉ (T.level j).2.π.support)
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((K j).comap l)) :
    ∃ l' : Spec (CommRingCat.of R) ⟶ (T.level (j + 1)).2.V, l' ≫ T.ν j = l ∧
      ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ l').base z ∉ (T.level (j + 1)).2.π.support := by
  have hN := (hT j hj).2.2.2.2.1
  have hπ := (hT j hj).2.2.2.2.2.2.1
  have := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerStepProperIsoOffBoundary p Tr hR s0 X0 I L Θ D T J K hT) j hj).2
  obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_of_isIso_off_support (T.ν j) (T.level j).2.π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ l) hgen
  obtain ⟨l', hl1, hl2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.normalizedBlowup_lift hN R l hK k hk
  refine ⟨l', hl1, fun z hz => hgen z ?_⟩
  rw [hl2] at hz
  rw [hπ, Scheme.IdealSheafData.support_comap] at hz
  rw [← hk]
  exact hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_along_tower {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0}
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (l0 : Spec (CommRingCat.of R) ⟶ X0.V) (hgen : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ l0).base z ∉ X0.π.support)
    (hK : ∀ j < L, ∀ l : Spec (CommRingCat.of R) ⟶ (T.level j).2.V, l ≫ T.toBase j = l0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((K j).comap l)) :
    ∀ j ≤ L, ∃ l : Spec (CommRingCat.of R) ⟶ (T.level j).2.V, l ≫ T.toBase j = l0 ∧
      ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism R ≫ l).base z ∉ (T.level j).2.π.support
  | 0, _ => ⟨l0, Category.comp_id _, hgen⟩
  | j + 1, hj => by
    obtain ⟨l, hl, hlg⟩ := exists_lift_along_tower hR hT R l0 hgen hK j (by omega)
    obtain ⟨l', hl1, hl2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.exists_lift_along_tower_step hR hT j (by omega) R l hlg (hK j (by omega) l hl)
    refine ⟨l', ?_, hl2⟩
    show l' ≫ T.ν j ≫ T.toBase j = l0
    rw [← Category.assoc, hl1, hl]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.TowerLifts
