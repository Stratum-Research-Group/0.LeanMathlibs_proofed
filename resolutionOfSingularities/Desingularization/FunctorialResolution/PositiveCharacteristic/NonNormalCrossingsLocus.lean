import Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.InitialColor
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StrictTransformsAndReindexing
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NonNormalCrossingsLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exists_affineOpen_ideal_eq_top_of_not_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (hx : x ∉ (I.support : Set X)) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ I.ideal U = ⊤ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U' : X.affineOpens := ⟨U, hU⟩
  have hx' := hx
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hxU,
    Scheme.mem_zeroLocus_iff] at hx'
  push Not at hx'
  obtain ⟨f, hf, hxf⟩ := hx'
  refine ⟨X.affineBasicOpen f, hxf, ?_⟩
  have hle : X.affineBasicOpen f ≤ U' := X.affineBasicOpen_le f
  rw [← I.map_ideal hle, Ideal.eq_top_iff_one]
  have hu : IsUnit (X.presheaf.map (homOfLE hle).op f) := X.toRingedSpace.isUnit_res_basicOpen f
  obtain ⟨v, hv⟩ := hu
  have hmem : X.presheaf.map (homOfLE hle).op f ∈ (I.ideal U').map (X.presheaf.map (homOfLE hle).op).hom :=
    Ideal.mem_map_of_mem _ hf
  rw [← hv] at hmem
  have := Ideal.mul_mem_left _ (↑v⁻¹ : Γ(X, X.basicOpen f)) hmem
  rwa [Units.inv_mul] at this

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus_in_colors : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.NonNormalCrossingsSubsetBoundary.{u} := by
  intro k _ s V x hx
  by_contra hxc
  apply hx
  obtain ⟨-, hg, hsupp⟩ := V.admissible
  obtain ⟨hreg, m, z, hspan, hdim, hσ, -, -⟩ := hg x
  have hxs : x ∉ (V.ideal.support : Set V.variety.X) := fun h => hxc (hsupp h)
  obtain ⟨U, hxU, hU⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exists_affineOpen_ideal_eq_top_of_not_mem_support V.ideal x hxs
  refine ⟨hreg, m, z, hspan, hdim, hσ, ⟨U, 1, hxU, one_mem _, by rw [hU, Ideal.span_singleton_one]⟩, ?_⟩
  intro x' _ hx'
  exact Set.mem_iUnion.mp (hsupp hx')

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isNormalCrossingsAt_stage_of_not_mem (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {k : Type u} [Field k] {s : ℕ} (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X)
    {j' : ℕ} (hT : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower V T j') :
    ∀ t (y : T.Y t), T.p t y ∉ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus V → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (T.Y t) (T.B t) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V T t) y := by
  obtain ⟨_, _, h0, hall⟩ := hT
  intro t
  induction t with
  | zero =>
    intro y hy
    have : IsIso (T.p 0) := T.p_zero
    have hB : T.B 0 = fun n => T.p 0 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n := funext h0
    rw [hB, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal, hGS _ _ (T.p 0) inferInstance (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V) V.ideal y]
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V.variety.X V.boundary V.ideal (T.p 0 y) := by
      by_contra h; exact hy h
    exact (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExtendedTower.isNormalCrossingsAt_initialColor_iff V _).1 this
  | succ t ih =>
    intro y hy
    have hpy : T.p (t + 1) y = T.p t (T.π t y) := by rw [← T.π_p t]; rfl
    rw [hpy] at hy
    have hoff : T.π t y ∉ ((T.c t).support : Set (T.Y t)) := fun h => hy ((hall t).1 h)
    let U : (T.Y t).Opens := ⟨((T.c t).support : Set (T.Y t))ᶜ, (T.c t).support.isClosed.isOpen_compl⟩
    have : IsIso (T.π t ∣_ U) := _root_.Desingularization.FunctorialResolution.TowerAppend.isIso_restrict_of_disjoint_support (T.blowup t) U (fun x hx => hx)
    have hUs : T.π t ⁻¹' (U : Set (T.Y t)) = (T.π t ⁻¹' ((T.c t).support : Set (T.Y t)))ᶜ := rfl
    have hC : ∀ n, T.B (t + 1) n ∩ T.π t ⁻¹' (U : Set (T.Y t)) =
        T.π t ⁻¹' T.B t n ∩ T.π t ⁻¹' (U : Set (T.Y t)) := by
      intro n
      rw [hUs]
      by_cases he : ∃ m, n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s t m
      · obtain ⟨m, rfl⟩ := he
        rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.colors_exceptionalIndex_eq_empty ⟨_, ‹_›, h0, hall⟩ t t m le_rfl, Set.preimage_empty, Set.empty_inter]
        refine Set.eq_empty_of_forall_notMem fun x hx => hx.2 ?_
        rw [← (hall t).2.2.2.2.2.2.2.2.2.2]
        exact Set.mem_iUnion.mpr ⟨m, hx.1⟩
      · push Not at he
        rw [(hall t).2.2.2.2.2.2.2.2.2.1 n he]
        exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.strictTransformSet_inter_compl _ _ _ ((hall t).2.2.2.2.2.2.2.1 n)
    have ht := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNormalCrossingsAt_transfer hGS (T.π t) U _ _ hC (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V T t) y hoff
    have hI : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V T (t + 1) = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V T t).comap (T.π t) := by
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal, ← Scheme.IdealSheafData.comap_comp, T.π_p]
    rw [hI]
    exact ht.2 (ih _ hy)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.unresolvedLocus_subset_nonNormalCrossings (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.Ingredients.SingularImageSubsetNonNormalCrossings.{u} := by
  intro k _ _ p _ _ s j R V x ⟨y, hy, hyx⟩
  by_contra hx
  rw [← hyx] at hx
  exact hy (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isNormalCrossingsAt_stage_of_not_mem hGS V (R.tower V) (R.tower_admissible V) j y hx)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NonNormalCrossingsLocus
