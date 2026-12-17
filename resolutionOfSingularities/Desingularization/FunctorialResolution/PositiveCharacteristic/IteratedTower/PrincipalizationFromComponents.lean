import Desingularization.FunctorialResolution.PositiveCharacteristic.NonNormalCrossingsInBoundary
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.PrincipalizationFromComponents
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.isBlowup_comp_iso {X X' Y : Scheme.{u}} {π : X' ⟶ X} (e : X ≅ Y) {I : Y.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (I.comap e.hom)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π ≫ e.hom) I := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]; exact h.1
  · intro W g hg
    have hge : (g ≫ e.inv) ≫ e.hom = g := by simp
    have hg' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((I.comap e.hom).comap (g ≫ e.inv)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hge]; exact hg
    obtain ⟨hh, hh1, hh2⟩ := h.2 W (g ≫ e.inv) hg'
    refine ⟨hh, ?_, fun h' h'e => hh2 h' ?_⟩
    · show hh ≫ π ≫ e.hom = g
      rw [← Category.assoc, hh1, hge]
    · show h' ≫ π = g ≫ e.inv
      rw [← cancel_mono e.hom, Category.assoc, hge]; exact h'e

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iso_hom_inv_apply_point {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) : e.hom (e.inv y) = y := by
  rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.noetherianSpace_variety {k : Type u} [Field k] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) : TopologicalSpace.NoetherianSpace V.X := by
  have := V.lft; have := V.qc
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.s
  have : IsNoetherian V.X := {}
  infer_instance

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.isBlowup_id_top (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (𝟙 X) (⊤ : X.IdealSheafData) := by
  refine ⟨?_, fun W g _ => ⟨g, by simp, fun h hh => by simpa using hh⟩⟩
  rw [Scheme.IdealSheafData.comap_top]
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  refine ⟨⟨U, hU⟩, 1, hx, one_mem _, ?_⟩
  simp [Ideal.span_singleton_one]

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.trivialTower (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower X where
  Y := fun _ => X
  p := fun _ => 𝟙 X
  π := fun _ => 𝟙 X
  c := fun _ => ⊤
  p_zero := inferInstance
  π_p := fun _ => by simp
  blowup := fun _ => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.isBlowup_id_top X
  B := fun _ _ => ∅

section

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iUnion_initialColors (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : (⋃ n, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V := by
  ext x
  simp only [Set.mem_iUnion, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor]
  constructor
  · rintro ⟨n, hn⟩
    by_cases h : n < s
    · rw [dif_pos h] at hn; exact ⟨⟨n, h⟩, hn⟩
    · rw [dif_neg h] at hn; simp at hn
  · rintro ⟨⟨n, h⟩, hn⟩
    exact ⟨n, by rw [dif_pos h]; exact hn⟩

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.colorIndex_injective_left {s i m i' m' : ℕ} (h : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i' m') : i = i' := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex at h
  have h' : Nat.pair i m = Nat.pair i' m' := by omega
  have := congrArg Nat.unpair h'
  simp only [Nat.unpair_pair, Prod.mk.injEq] at this
  exact this.1

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.exceptionalColors_eq_empty_of_le {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X} (h : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower V T j) (i m : ℕ) :
    ∀ i', i' ≤ i → T.B i' (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m) = ∅ := by
  obtain ⟨G, -, h0, hall⟩ := h
  intro i' hi'
  induction i' with
  | zero =>
    rw [h0]
    have : ¬ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m < s := by unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex; omega
    simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor, this]
  | succ i' ih =>
    obtain ⟨-, -, -, -, -, -, -, -, -, hst, -⟩ := hall i'
    have hne : ∀ m', _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i' m' := by
      intro m' he
      have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.colorIndex_injective_left he
      omega
    rw [hst _ hne, ih (by omega)]
    simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.strictTransformSet]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iUnion_colors_eq_preimage_boundary {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X} (h : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower V T j) :
    ∀ i, (⋃ n, T.B i n) = T.p i ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V := by
  have hok := h
  obtain ⟨G, -, h0, hall⟩ := h
  intro i
  induction i with
  | zero =>
    simp_rw [h0]; rw [← Set.preimage_iUnion, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iUnion_initialColors]
  | succ i ih =>
    obtain ⟨hsup, -, -, -, -, -, -, hcl, -, hst, henc⟩ := hall i
    ext y
    rw [Set.mem_preimage, ← T.π_p i, Scheme.Hom.comp_apply, ← Set.mem_preimage (f := T.p i), ← ih]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
      by_cases he : ∃ m, n = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m
      · obtain ⟨m, rfl⟩ := he
        have h1 : y ∈ ⋃ m, T.B (i + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m) := Set.mem_iUnion.2 ⟨m, hn⟩
        rw [henc] at h1
        have h2 := hsup h1
        rw [ih]; exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus_subset_boundary V h2
      · push Not at he
        rw [hst n (fun m hm => he m hm)] at hn
        have hc : IsClosed (T.π i ⁻¹' T.B i n) := (hcl n).preimage (T.π i).continuous
        have h3 : y ∈ T.π i ⁻¹' T.B i n := closure_minimal Set.sdiff_subset hc hn
        exact Set.mem_iUnion.2 ⟨n, h3⟩
    · intro hy
      by_cases hc : T.π i y ∈ ((T.c i).support : Set (T.Y i))
      · have h1 : y ∈ ⋃ m, T.B (i + 1) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m) := by rw [henc]; exact hc
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 h1
        exact Set.mem_iUnion.2 ⟨_, hm⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
        have hne : ∀ m, n ≠ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m := by
          rintro m rfl
          rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.exceptionalColors_eq_empty_of_le hok i m i le_rfl] at hn
          exact hn
        refine Set.mem_iUnion.2 ⟨n, ?_⟩
        rw [hst n hne]
        exact subset_closure ⟨hn, hc⟩

end

structure _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.PrincipalizationHypotheses : Prop where
  local_choice_exists : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalChoiceExists.{u}
  tower_extension : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.TowerExtensionExists.{u}
  has_invariant_local_centers : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.CanonicalLocalBlowupsExist.{u}

section

variable (H : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.PrincipalizationHypotheses.{u}) (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter {j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R :=
  Classical.choose (H.local_choice_exists k p s j R (H.has_invariant_local_centers k p s j R))

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter_spec {j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s R).IsCanonical ∧ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s R).IsAdmissible :=
  Classical.choose_spec (H.local_choice_exists k p s j R (H.has_invariant_local_centers k p s j R))

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower {j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s (j + 1) :=
  Classical.choose (H.tower_extension k p s j R (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s R) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter_spec H k p s R).1 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter_spec H k p s R).2)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower_spec {j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsTowerPrefix R (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower H k p s R) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s R)) ∧
      ∀ V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower H k p s R).unresolvedLocus V ⊆ R.unresolvedLocus V ∧
        ∀ ξ : V.variety.X, R.IsGenericUnresolvedPoint V ξ → ξ ∉ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower H k p s R).unresolvedLocus V :=
  Classical.choose_spec (H.tower_extension k p s j R (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s R) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter_spec H k p s R).1 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter_spec H k p s R).2)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower (r0 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s 0) : ∀ j : ℕ, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j
  | 0 => r0
  | j + 1 => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower H k p s (iteratedTower r0 j)

variable (r0 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s 0)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower_prefix (j : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsTowerPrefix (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (j + 1)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j))) :=
  (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower_spec H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j)).1

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso (j : ℕ) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) :
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (j + 1)).tower V).Y j ≅ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j).tower V).Y j :=
  Classical.choose (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower_prefix H k p s r0 j V) j le_rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_structureMap (j : ℕ) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) :
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 j V).hom ≫ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j).tower V).p j = ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (j + 1)).tower V).p j :=
  (Classical.choose_spec (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower_prefix H k p s r0 j V)).1 j le_rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_center (j : ℕ) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) :
    ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (j + 1)).tower V).c j =
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j)) V).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 j V).hom :=
  (Classical.choose_spec (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower_prefix H k p s r0 j V)).2.2.2.2

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X where
  Y i := ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower V).Y i
  p i := ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower V).p i
  π i := ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).π i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i V).hom
  c i := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i)) V
  p_zero := ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 0).tower V).p_zero
  π_p i := by rw [Category.assoc, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_structureMap, ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).π_p i]
  blowup i := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.isBlowup_comp_iso (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i V)
    (by rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_center]; exact ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).blowup i)
  B i := ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower V).B i

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.singularImage_iteratedTower_eq_empty (hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u}) (hS0 : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialSingularImageEmptyInterior.{u}) (hDD : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.DescendingChainDimensionBound.{u}) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (i : ℕ)
    (hi : topologicalKrullDim V.variety.X ≤ (i : WithBot ℕ∞)) : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).unresolvedLocus V = ∅ := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.noetherianSpace_variety V.variety
  refine hDD V.variety.X (fun j => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j).unresolvedLocus V) (fun j => hSC k p s j _ V) (hS0 k p s _ V) ?_ i hi
  intro j
  have h := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.nextTower_spec H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 j)).2 V
  exact ⟨h.1, fun ξ hξ hgen => h.2 ξ ⟨hξ, hgen⟩⟩

end

section

variable (H : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.PrincipalizationHypotheses.{u}) (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ)
  (r0 : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s 0)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower_admissible (hSC : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u}) (hS0 : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialSingularImageEmptyInterior.{u}) (hDD : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.DescendingChainDimensionBound.{u}) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) :
    ∃ G : V.variety.X.Opens, (G : Set V.variety.X) = (⋃ n, V.boundary n)ᶜ ∧
      ∀ i : ℕ,
        ((((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).c i).support : Set ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i)) ⊆
          (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i ⁻¹' (⋃ n, V.boundary n)) ∧
        (topologicalKrullDim V.variety.X ≤ (i : WithBot ℕ∞) → (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).c i = ⊤) ∧
        IsProper ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i) ∧ IsReduced ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i) ∧
        Dense (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i ⁻¹ᵁ G : ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i).Opens) :
          Set ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i)) ∧
        IsIso ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i ∣_ G) ∧
        (∀ n, IsClosed ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).B i n)) ∧
        {n | ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).B i n).Nonempty}.Finite ∧
        (topologicalKrullDim V.variety.X ≤ (i : WithBot ℕ∞) →
          (∀ y : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i)
            ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).B i) (V.ideal.comap ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i)) y) ∧
          (⋃ n, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).B i n) = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i ⁻¹' (⋃ n, V.boundary n)) := by
  obtain ⟨G, hG, -⟩ := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 0).tower_admissible V
  refine ⟨G, hG, fun i => ?_⟩
  obtain ⟨G₁, hG₁, -, hall₁⟩ := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower_admissible V
  obtain ⟨G₂, -, -, hall₂⟩ := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower_admissible V
  have hGG : G₁ = G := TopologicalSpace.Opens.ext (hG₁.trans hG.symm)
  subst hGG
  obtain ⟨-, -, -, hprop, hred, hdense, hiso, hcl, hfin, -, -⟩ := hall₁ i
  obtain ⟨hsup₂, -⟩ := hall₂ i
  refine ⟨?_, ?_, hprop, hred, hdense, hiso, hcl, hfin, fun hi => ⟨?_, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iUnion_colors_eq_preimage_boundary ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower_admissible V) i⟩⟩
  · show ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i)) V).support : Set (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower V).Y i)) ⊆
      ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower V).p i ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V
    intro y hy
    have h' : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i V).inv y ∈
        ((((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).c i).support : Set (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).Y i)) := by
      rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_center, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
        _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iso_hom_inv_apply_point]
      exact hy
    have h'' := hsup₂ h'
    rw [Set.mem_preimage, ← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_structureMap, Scheme.Hom.comp_apply, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iso_hom_inv_apply_point] at h''
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus_subset_boundary V h''
  · intro hi
    have hS := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.singularImage_iteratedTower_eq_empty H k p s r0 hSC hS0 hDD V i hi
    show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i)) V = ⊤
    have : IsEmpty {ξ : V.variety.X // (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).IsGenericUnresolvedPoint V ξ} :=
      ⟨fun ξ => by simpa [hS] using ξ.2.1⟩
    exact iInf_of_empty _
  · intro y
    have hS := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.singularImage_iteratedTower_eq_empty H k p s r0 hSC hS0 hDD V i hi
    by_contra hy
    have hmem : ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower V).p i y ∈ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).unresolvedLocus V := Set.mem_image_of_mem _ hy
    rw [hS] at hmem
    exact hmem

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower_functorial (V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) :
    ∃ g : ∀ i, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 W).Y i ⟶ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i,
      ∀ i, IsPullback (g i) ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 W).p i) ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i) a.morphism ∧
        (∀ h : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 W).Y i ⟶ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).Y i,
          h ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).p i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 W).p i ≫ a.morphism → h = g i) ∧
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 W).π i ≫ g i = g (i + 1) ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).π i ∧
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 W).c i = ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).c i).comap (g i) ∧
        ∀ n, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 W).B i n = g i ⁻¹' (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 V).B i n := by
  refine ⟨fun i => (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).stageMap a i, fun i => ?_⟩
  obtain ⟨hpb, huniq, -, -, hB⟩ := Classical.choose_spec ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).tower_pullback V W a) i
  obtain ⟨hpb', -, hπ', hc', -⟩ := Classical.choose_spec ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower_pullback V W a) i
  have hw' : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).stageMap a i ≫ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).p i =
      ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower W).p i ≫ a.morphism := hpb'.w
  have hπ'' : ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower W).π i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).stageMap a i =
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).stageMap a (i + 1) ≫ ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).π i := hπ'
  have hc'' : ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower W).c i =
      (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).c i).comap ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).stageMap a i) := hc'
  have hmap : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).stageMap a i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i W).inv ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).stageMap a i ≫
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i V).hom := by
    refine (huniq _ ?_).symm
    rw [Category.assoc, Category.assoc, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_structureMap, hw', ← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_structureMap H k p s r0 i W, Category.assoc,
      Iso.inv_hom_id_assoc]
  have hkey : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i W).hom ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).stageMap a i =
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).stageMap a i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i V).hom := by
    rw [hmap, Iso.hom_inv_id_assoc]
  refine ⟨hpb, huniq, ?_, ?_, hB⟩
  · show (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower W).π i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i W).hom) ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).stageMap a i =
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).stageMap a (i + 1) ≫ (((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 (i + 1)).tower V).π i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i V).hom)
    rw [Category.assoc, hkey, ← Category.assoc, hπ'', Category.assoc]
  · show _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i)) W =
      (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i)) V).comap ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).stageMap a i)
    have hc1 : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i)) W).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i W).hom =
        ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.chosenLocalCenter H k p s (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i)) V).comap
          ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.iteratedTower H k p s r0 i).stageMap a i)).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i W).hom := by
      rw [← _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_center, hc'', _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso_center, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hkey]
    have h2 := congrArg (fun J => Scheme.IdealSheafData.comap J (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.towerLevelIso H k p s r0 i W).inv) hc1
    simp only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
      Scheme.IdealSheafData.comap_id] at h2
    exact h2

end

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.functorialPrincipalization_of_components : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.PrincipalizationFromComponents.{u} := by
  intro _hGS hPull h1 hE hSC hS0 h0 hDD hL k _ _ p _ _ s
  classical
  obtain ⟨r0⟩ := h0 k p s
  let H : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.PrincipalizationHypotheses.{u} := ⟨h1, hE, hL⟩
  let T : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k), (Fin s → Set V.X) → V.X.IdealSheafData → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.X := fun V B I =>
    if h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I then _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 ⟨V, B, I, h⟩ else _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.trivialTower V.X
  have hT : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k) (B : Fin s → Set V.X) (I : V.X.IdealSheafData) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I),
      T V B I = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower H k p s r0 ⟨V, B, I, h⟩ := fun V B I h => dif_pos h
  refine ⟨T, fun V B I hin => ?_, fun V V' f hf hfs B I hin => ?_⟩
  · rw [hT V B I hin]
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower_admissible H k p s r0 hSC hS0 hDD ⟨V, B, I, hin⟩
  · have hin' := hPull k p s V V' f hf hfs B I hin
    rw [hT V B I hin, hT V' _ _ hin']
    exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.limitTower_functorial H k p s r0 ⟨V, B, I, hin⟩ ⟨V', _, _, hin'⟩ ⟨f, hf, hfs, fun _ => rfl, rfl⟩

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.IteratedTower.PrincipalizationFromComponents
