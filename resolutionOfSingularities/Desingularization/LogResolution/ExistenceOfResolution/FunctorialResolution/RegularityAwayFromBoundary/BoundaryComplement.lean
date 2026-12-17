import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.OpenRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement {X : Scheme.{u}} (I : X.IdealSheafData) : X.Opens := I.support.compl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_comp_of_preimage {V' V Y : Scheme.{u}} (ν : V' ⟶ V) (g : V ⟶ Y) (O : V.Opens) (O' : V'.Opens)
    (hO : ν ⁻¹ᵁ O = O') [IsOpenImmersion (ν ∣_ O)] [IsOpenImmersion (O.ι ≫ g)] :
    IsOpenImmersion (O'.ι ≫ ν ≫ g) := by
  subst hO
  rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.preimage_boundaryComplement {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    f ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (I.comap f) := by
  ext x
  simp [Scheme.IdealSheafData.support_comap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_tower_boundaryComplement {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {s0 : ℕ}
    {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) {Y : Scheme.{u}} (g : X0.V ⟶ Y)
    (hg : IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X0.π).ι ≫ g)) :
    ∀ j ≤ L, IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (T.level j).2.π).ι ≫ T.toBase j ≫ g)
  | 0, _ => by
    show IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement X0.π).ι ≫ 𝟙 _ ≫ g)
    rw [Category.id_comp]; exact hg
  | j + 1, hj => by
    have h1 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerStepProperIsoOffBoundary p Tr hR s0 X0 I L Θ D T J K hT) j (by omega)).2
    have h2 := isOpenImmersion_tower_boundaryComplement hR hT g hg j (by omega)
    have hπ := (hT j (by omega)).2.2.2.2.2.2.1
    show IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (T.level (j + 1)).2.π).ι ≫ T.ν j ≫ T.toBase j ≫ g)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_comp_of_preimage (T.ν j) (T.toBase j ≫ g) _ _ (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.preimage_boundaryComplement, ← hπ])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ}
    {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {J K : ∀ j, (T.level j).2.V.IdealSheafData} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) :
    ∀ j ≤ L, (T.level j).2.π = X0.π.comap (T.toBase j)
  | 0, _ => by show X0.π = X0.π.comap (𝟙 _); rw [Scheme.IdealSheafData.comap_id]
  | j + 1, hj => by
    have hπ := (hT j (by omega)).2.2.2.2.2.2.1
    have h2 := tower_boundary_eq_comap hT j (by omega)
    show (T.level (j + 1)).2.π = X0.π.comap (T.ν j ≫ T.toBase j)
    rw [hπ, h2, Scheme.IdealSheafData.comap_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isRegularLocalRing_of_isOpenImmersion {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h] (x : X)
    (hY : IsRegularLocalRing (Y.presheaf.stalk (h.base x))) : IsRegularLocalRing (X.presheaf.stalk x) := by
  have := hY
  exact IsRegularLocalRing.of_ringEquiv (asIso (h.stalkMap x)).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) :
    IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) := by
  obtain ⟨hR, -, -, he0, -, -, -, -, -, hT1, hιo, hιD, -, -, hT2, -⟩ := hb
  have := hιo
  have := he0
  have h1 : IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T1.level κ.L).2.π).ι ≫ U.T1.toBase κ.L ≫ U.e0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_tower_boundaryComplement hR hT1 U.e0 (by infer_instance) κ.L le_rfl
  have h2 : IsOpenImmersion ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement U.firstOpen.π).ι ≫ U.ι ≫ U.T1.toBase κ.L ≫ U.e0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_comp_of_preimage U.ι _ _ _ (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.preimage_boundaryComplement, ← hιD.1.2.1])
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_tower_boundaryComplement hR hT2 (U.ι ≫ U.T1.toBase κ.L ≫ U.e0) h2 κ.L' le_rfl
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase] using h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) :
    (U.T2.level κ.L').2.π = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.secondTowerToBase := by
  obtain ⟨-, -, -, -, -, hπ, -, -, -, hT1, -, hιD, -, -, hT2, -⟩ := hb
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT2 κ.L' le_rfl, hιD.1.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.tower_boundary_eq_comap hT1 κ.L le_rfl, hπ]
  simp only [← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isUnit_res_of_le {X : Scheme.{u}} (t : Γ(X, ⊤)) (V : X.affineOpens) (h : V.1 ≤ X.basicOpen t) :
    IsUnit (X.presheaf.map (homOfLE le_top).op t : Γ(X, V.1)) := by
  have hb : X.basicOpen (X.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op t) = V.1 := by
    rw [Scheme.basicOpen_res]; exact inf_eq_left.mpr h
  have := (V.2.iSup_basicOpen_eq_self_iff (s := {X.presheaf.map (homOfLE le_top).op t})).mp (by
    apply le_antisymm
    · exact iSup_le fun f => X.basicOpen_le _
    · exact hb.symm.le.trans (le_iSup_of_le ⟨_, rfl⟩ le_rfl))
  exact Ideal.span_singleton_eq_top.mp this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement_le_basicOpen {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π ≤ (U.T2.level κ.L').2.V.basicOpen (U.secondTowerToBase.appTop Er.T') := by
  intro y hy
  rw [← Scheme.preimage_basicOpen_top]
  have hy' : y ∉ ((U.T2.level κ.L').2.π.support : Set _) := hy
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.secondTower_boundary_eq hb, Scheme.IdealSheafData.support_comap] at hy'
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Set.mem_singleton_iff, forall_eq, not_not] at hy'
  show U.secondTowerToBase.base y ∈ Er.EE.basicOpen Er.T'
  rw [Scheme.mem_basicOpen_top] at hy' ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction, map_mul, map_pow] at hy'
  exact (isUnit_pow_iff (Nat.pos_iff_ne_zero.mp Er.r0_pos)).mp (isUnit_of_mul_isUnit_left hy')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.saturatedIdeal_comap_boundaryComplement {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) :
    U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι = Er.I.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) := by
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement_le_basicOpen hb
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hIf⟩ := hb
  have key : ∀ V' : (U.T2.level κ.L').2.V.affineOpens, V'.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π →
      U.Ifff.ideal V' = (Er.I.comap U.secondTowerToBase).ideal V' := by
    intro V' hV'
    have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isUnit_res_of_le (U.secondTowerToBase.appTop Er.T') V' (hV'.trans hle)
    ext g
    rw [hIf]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨v, hv⟩ := hu.pow k
      have e : g = (↑v⁻¹ : Γ((U.T2.level κ.L').2.V, V'.1)) * (↑v * g) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [e, hv]
      exact Ideal.mul_mem_left _ _ hk
    · intro hg
      exact ⟨0, by simpa using hg⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, key]
  exact Scheme.Opens.ι_image_le _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isRegularLocalRing_image_of_isOpenImmersion {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h] (x : X)
    (hX : IsRegularLocalRing (X.presheaf.stalk x)) : IsRegularLocalRing (Y.presheaf.stalk (h.base x)) := by
  have := hX
  exact IsRegularLocalRing.of_ringEquiv (asIso (h.stalkMap x)).commRingCatIsoToRingEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.regular_away_from_boundary (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.RegularAwayFromBoundary.{u} p := by
  intro Tr κ Er U hb z hz
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isOpenImmersion_secondTower_boundaryComplement hb
  have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement_le_basicOpen hb
  have hIeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.saturatedIdeal_comap_boundaryComplement hb
  have hregB : ∀ w : (Er.I.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).subscheme,
      IsRegularLocalRing ((Er.I.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).subscheme.presheaf.stalk w) := by
    intro w
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isRegularLocalRing_of_isOpenImmersion (Er.I.comapIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).hom w
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isRegularLocalRing_of_isOpenImmersion (pullback.snd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) Er.I.subschemeι)
    apply Er.regOff
    set b := (Er.I.comapIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase)).hom.base w
    have hc : Er.I.subschemeι.base ((pullback.snd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) Er.I.subschemeι).base b) =
        U.secondTowerToBase.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base
          ((pullback.fst ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) Er.I.subschemeι).base b)) := by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition]
      rfl
    rw [hc, Scheme.zeroLocus_singleton]
    intro hT
    apply hT
    have h1 := hoff ((pullback.fst ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι ≫ U.secondTowerToBase) Er.I.subschemeι).base b).2
    rw [← Scheme.preimage_basicOpen_top] at h1
    exact h1
  have hregA : ∀ w : (U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).subscheme,
      IsRegularLocalRing ((U.Ifff.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).subscheme.presheaf.stalk w) := by
    rw [hIeq]; exact hregB
  have hz' : U.Ifff.subschemeι.base z ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι.base := by
    rw [Scheme.Opens.range_ι]; exact hz
  have hz'' : z ∈ Set.range (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι U.Ifff.subschemeι) := by
    rw [IsOpenImmersion.range_pullbackSnd]; exact hz'
  obtain ⟨a, rfl⟩ := hz''
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isRegularLocalRing_image_of_isOpenImmersion (pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι U.Ifff.subschemeι) a
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isRegularLocalRing_of_isOpenImmersion (U.Ifff.comapIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.boundaryComplement (U.T2.level κ.L').2.π).ι).inv a
  exact hregA _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
