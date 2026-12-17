import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.InitialTowerRule
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isBlowup_id_top (X : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (𝟙 X) (⊤ : X.IdealSheafData) := by
  refine ⟨?_, fun W g _ => ⟨g, by simp, fun h hh => by simpa using hh⟩⟩
  rw [Scheme.IdealSheafData.comap_top]
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  refine ⟨⟨U, hU⟩, 1, hx, one_mem _, ?_⟩
  simp [Ideal.span_singleton_one]

variable {k : Type u} [Field k] {s : ℕ}

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isClosed_initialColor (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (n : ℕ) : IsClosed (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n) := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor
  split_ifs with h
  · exact (V.admissible.1.1 ⟨n, h⟩).1
  · exact isClosed_empty

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColors_finite (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : {n | (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n).Nonempty}.Finite := by
  refine (Set.finite_Iio s).subset fun n hn => ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor, dif_neg (show ¬ n < s from h)] at hn
  exact Set.not_nonempty_empty hn

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColor_val (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (n : Fin s) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n.1 = V.boundary n := by
  simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColor_eq_empty_of_le (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (n : ℕ) (h : s ≤ n) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n = ∅ := by
  simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor, not_lt.mpr h]

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isClosed_boundary (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : IsClosed (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V) :=
  isClosed_iUnion_of_finite fun n => (V.admissible.1.1 n).1

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.dense_compl_boundary (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Dense (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V)ᶜ := by
  have key : ∀ t : Finset (Fin s), Dense (⋂ n ∈ t, (V.boundary n)ᶜ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t _ ih =>
      rw [Finset.set_biInter_insert]
      have ha : Dense (V.boundary a)ᶜ := by
        rw [← interior_eq_empty_iff_dense_compl]
        have := (V.admissible.1.1 a).2
        rwa [IsNowhereDense, (V.admissible.1.1 a).1.closure_eq] at this
      exact ha.inter_of_isOpen_left ih (V.admissible.1.1 a).1.isOpen_compl
  have := key Finset.univ
  simp only [Finset.mem_univ, Set.iInter_true] at this
  rwa [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport, Set.compl_iUnion]

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.trivialTower (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower V.variety.X where
  Y := fun _ => V.variety.X
  p := fun _ => 𝟙 V.variety.X
  π := fun _ => 𝟙 V.variety.X
  c := fun _ => ⊤
  p_zero := inferInstance
  π_p := fun _ => by simp
  blowup := fun _ => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isBlowup_id_top V.variety.X
  B := fun _ => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.trivialTower_admissible (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsAdmissibleTower V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.trivialTower V) 0 := by
  refine ⟨⟨(_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.boundarySupport V)ᶜ, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isClosed_boundary V).isOpen_compl⟩, rfl, fun n => rfl, fun i => ⟨?_, ?_, fun _ => rfl, ?_,
    V.variety.reduced, ?_, ?_, fun n => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isClosed_initialColor V n, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColors_finite V, ?_, ?_⟩⟩
  · change ((⊤ : V.variety.X.IdealSheafData).support : Set V.variety.X) ⊆ _
    rw [Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact Set.empty_subset _
  · change IsNowhereDense ((⊤ : V.variety.X.IdealSheafData).support : Set V.variety.X)
    rw [Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    exact isNowhereDense_empty
  · change IsProper (𝟙 V.variety.X)
    infer_instance
  · exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.dense_compl_boundary V
  · change IsIso (𝟙 V.variety.X ∣_ _)
    infer_instance
  · intro n _
    change _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n = closure ((𝟙 V.variety.X : V.variety.X ⟶ V.variety.X) ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n \
      (𝟙 V.variety.X : V.variety.X ⟶ V.variety.X) ⁻¹' ((⊤ : V.variety.X.IdealSheafData).support : Set V.variety.X))
    rw [Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    simp [(_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isClosed_initialColor V n).closure_eq]
  · change (⋃ m, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exceptionalIndex s i m)) = (𝟙 V.variety.X : V.variety.X ⟶ V.variety.X) ⁻¹' ((⊤ : V.variety.X.IdealSheafData).support : Set V.variety.X)
    rw [Scheme.IdealSheafData.support_top, TopologicalSpace.Closeds.coe_bot]
    simp only [Set.preimage_empty]
    exact Set.iUnion_eq_empty.mpr fun m => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColor_eq_empty_of_le V _ (Nat.le_add_right _ _)

end

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.exists_initialTowerRule : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialTowerRuleExists.{u} := by
  intro k _ _ p _ _ s
  refine ⟨{ tower := fun V => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.trivialTower V, tower_admissible := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.trivialTower_admissible, tower_pullback := ?_, nonNormalCrossingsLocus_subset_image_center := fun _ h => absurd h (lt_irrefl 0) }⟩
  intro V W a
  refine ⟨fun _ => a.morphism, fun i => ⟨IsPullback.id_vert a.morphism, fun h hh => ?_, ?_, ?_, fun n => ?_⟩⟩
  · exact (Category.comp_id h).symm.trans hh
  · simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.trivialTower]
  · simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.trivialTower, Scheme.IdealSheafData.comap_top]
  · change _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor W n = a.morphism ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n
    unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor
    split_ifs with h
    · exact a.boundary_eq_preimage ⟨n, h⟩
    · rfl

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isNormalCrossingsAt_reindex {X : Scheme.{u}} {ι ι' : Type} (B : ι → Set X) (B' : ι' → Set X) (e : ι → ι')
    (hB : ∀ n, B' (e n) = B n) (hB' : ∀ n', (∀ n, e n ≠ n') → B' n' = ∅)
    (I J : X.IdealSheafData) (x : X) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x)
    (hJ : ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
      x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ J.ideal U = Ideal.span {f})
    (hJs : ∀ x' : X, x' ⤳ x → x' ∈ (J.support : Set X) → ∃ n, x' ∈ B' n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B' J x := by
  obtain ⟨hreg, m, z, hz, hdim, ⟨σ, hσ, hcol⟩, -, -⟩ := h
  have ex : ∀ n' : {n' : ι' // x ∈ B' n'}, ∃ n : ι, e n = n'.1 := by
    intro n'
    by_contra hc
    push Not at hc
    have := n'.2
    rw [hB' _ hc] at this
    exact this
  choose pre hpre using ex
  have hmem : ∀ n' : {n' : ι' // x ∈ B' n'}, x ∈ B (pre n') := fun n' => by
    rw [← hB, hpre]; exact n'.2
  refine ⟨hreg, m, z, hz, hdim, ⟨fun n' => σ ⟨pre n', hmem n'⟩, ?_, ?_⟩, hJ, hJs⟩
  · intro a b hab
    have h1 := hσ hab
    have h2 : pre a = pre b := congrArg Subtype.val h1
    apply Subtype.ext
    rw [← hpre a, ← hpre b, h2]
  · intro n' x' hx'
    have := hcol ⟨pre n', hmem n'⟩ x' hx'
    rw [← hB, hpre] at this
    exact this

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.exists_principal_of_not_mem_support {X : Scheme.{u}} (J : X.IdealSheafData) (x : X) (hx : x ∉ (J.support : Set X)) :
    ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
      x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ J.ideal U = Ideal.span {f} := by
  obtain ⟨U, hU, hxU, hUs⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨(J.support : Set X)ᶜ, J.support.isClosed.isOpen_compl⟩) hx
  refine ⟨⟨U, hU⟩, 1, hxU, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ι_eq_top_iff_ideal_eq_top,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_eq_empty, Scheme.IdealSheafData.support_comap]
  ext y
  simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  have := hUs y.2
  exact this

end

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.interior_initialSingularImage_eq_empty (hG : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialSingularImageEmptyInterior.{u} := by
  intro k _ _ p _ _ s R V
  have hsub : R.unresolvedLocus V ⊆ (V.ideal.support : Set V.variety.X) := by
    rintro _ ⟨y, hy, rfl⟩
    by_contra hx
    apply hy
    obtain ⟨G, -, h0, -⟩ := R.tower_admissible V
    have := (R.tower V).p_zero
    have hsm : Smooth ((R.tower V).p 0) := inferInstance
    have hgood : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V.variety.X (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V) V.ideal ((R.tower V).p 0 y) := by
      refine _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.isNormalCrossingsAt_reindex V.boundary (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V) Fin.val (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColor_val V) ?_ ⊤ V.ideal _ (V.admissible.2.1 _)
        (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.exists_principal_of_not_mem_support _ _ hx) ?_
      · intro n' hn'
        apply _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColor_eq_empty_of_le
        by_contra hlt
        exact hn' ⟨n', not_le.mp hlt⟩ rfl
      · intro x' _ hx'
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (V.admissible.2.2 hx')
        exact ⟨n.1, by rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.initialColor_val]; exact hn⟩
    have := (hG _ _ _ hsm (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V) V.ideal y).mpr hgood
    have hB : (R.tower V).B 0 = fun n => (R.tower V).p 0 ⁻¹' _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.initialColor V n := funext h0
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower V).Y 0) ((R.tower V).B 0) (V.ideal.comap ((R.tower V).p 0)) y
    rw [hB]
    exact this
  have hnd := V.admissible.1.2.2.2
  rw [IsNowhereDense, V.ideal.support.isClosed.closure_eq] at hnd
  exact Set.eq_empty_of_subset_empty (hnd ▸ interior_mono hsub)

section

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsLocusOpen : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k)), LocallyOfFiniteType s →
    ∀ {ι : Type} (B : ι → Set X) (I : X.IdealSheafData), (∀ n, IsClosed (B n)) → {n | (B n).Nonempty}.Finite →
      IsOpen {x | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x}

end

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage_of_isOpen_normalCrossingsLocus (hO : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsLocusOpen.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u} := by
  intro k _ _ p _ _ s j R V
  obtain ⟨G, -, -, hi⟩ := R.tower_admissible V
  obtain ⟨-, -, -, hprop, -, -, -, hcl, hfin, -, -⟩ := hi j
  have := V.variety.lft
  have := hprop
  have hlft : LocallyOfFiniteType ((R.tower V).p j ≫ V.variety.s) := inferInstance
  have hopen := hO k _ _ hlft ((R.tower V).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j) hcl hfin
  have hclosed : IsClosed (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerNonNormalCrossingsLocus V (R.tower V) j) := hopen.isClosed_compl
  exact ((R.tower V).p j).isClosedMap _ hclosed

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.InitialTowerRule
