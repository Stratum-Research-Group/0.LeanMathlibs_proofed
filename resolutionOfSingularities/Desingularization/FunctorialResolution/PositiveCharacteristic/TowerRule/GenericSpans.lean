import Desingularization.FunctorialResolution.GenericPointsFlat
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Fiber
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericSpans
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.smooth_map {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) : Smooth (R.stageMap a i) := by
  have := a.smooth
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) (R.map_isPullback_unique a i).1.flip ‹_›

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.boundary_eq_preimage {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i n : ℕ) :
    (R.tower W).B i n = R.stageMap a i ⁻¹' (R.tower V).B i n :=
  (Classical.choose_spec (R.tower_pullback V W a) i).2.2.2.2 n

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.towerIdeal_eq_comap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) i).comap (R.stageMap a i) := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal
  rw [a.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, R.map_comp_projection]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.isGoodAt_map_iff (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (z : (R.tower W).Y j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower W).Y j) ((R.tower W).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) j) z ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower V).Y j) ((R.tower V).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal V (R.tower V) j) (R.stageMap a j z) := by
  have e : (R.tower W).B j = fun n => R.stageMap a j ⁻¹' (R.tower V).B j n := funext (R.boundary_eq_preimage a j)
  rw [e, R.towerIdeal_eq_comap a j]
  exact hGS _ _ (R.stageMap a j) (R.smooth_map a j) _ _ z

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.sing_eq_preimage (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) :
    R.unresolvedLocus W = a.morphism ⁻¹' R.unresolvedLocus V := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨R.stageMap a j z, fun h ↦ hz ((R.isGoodAt_map_iff hGS a z).mpr h), ?_⟩
    show ((R.tower V).p j) (R.stageMap a j z) = a.morphism ((R.tower W).p j z)
    rw [← Scheme.Hom.comp_apply, R.map_comp_projection, Scheme.Hom.comp_apply]
  · rintro ⟨z, hz, hzy⟩
    have hP := (R.map_isPullback_unique a j).1
    obtain ⟨z₀, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback z y hzy
    refine ⟨hP.isoPullback.inv z₀, ?_, ?_⟩
    · intro hgood
      apply hz
      have := (R.isGoodAt_map_iff hGS a (hP.isoPullback.inv z₀)).mp hgood
      rwa [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, h1] at this
    · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, h2]

end

section

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.fiberProductVariety {k : Type u} [Field k] {X₁ X₂ X₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k} (a : X₁.X ⟶ X₂.X) (b : X₃.X ⟶ X₂.X)
    [Smooth a] [Smooth b] (_ha : a ≫ X₂.s = X₁.s) (hb : b ≫ X₂.s = X₃.s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k where
  X := pullback a b
  s := pullback.fst a b ≫ X₁.s
  reduced := by
    have := X₃.reduced
    exact _root_.Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.reduced_of_smooth_over_reduced _ _ (pullback.snd a b)
  separated := by
    have : IsSeparated b := by
      have : IsSeparated (b ≫ X₂.s) := by rw [hb]; exact X₃.separated
      exact IsSeparated.of_comp b X₂.s
    have := X₁.separated
    infer_instance
  lft := by
    have := X₁.lft
    infer_instance
  qc := by
    have : QuasiCompact b := by
      have : QuasiCompact (b ≫ X₂.s) := by rw [hb]; exact X₃.qc
      have := X₂.separated
      exact QuasiCompact.of_comp b X₂.s
    have := X₁.qc
    infer_instance

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SmoothDescent.fiberProductInput (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X₁ X₂ X₃ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s}
    (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom X₁ X₂) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom X₃ X₂) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s :=
  letI := a.smooth
  letI := b.smooth
  { variety := _root_.Desingularization.FunctorialResolution.SmoothDescent.fiberProductVariety a.morphism b.morphism a.comp_structureMorphism b.comp_structureMorphism
    boundary := fun n => pullback.fst a.morphism b.morphism ⁻¹' X₁.boundary n
    ideal := X₁.ideal.comap (pullback.fst a.morphism b.morphism)
    admissible := hIP k p s X₁.variety (_root_.Desingularization.FunctorialResolution.SmoothDescent.fiberProductVariety a.morphism b.morphism a.comp_structureMorphism b.comp_structureMorphism) (pullback.fst a.morphism b.morphism)
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
        (IsPullback.of_hasPullback a.morphism b.morphism).flip b.smooth) rfl X₁.boundary X₁.ideal X₁.admissible }

theorem _root_.Desingularization.FunctorialResolution.SmoothDescent.genericSpansExistAt_of_goodSmooth (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) : _root_.Desingularization.FunctorialResolution.SmoothDescent.GenericSpansExistAt R := by
  intro X₁ X₂ X₃ a b ξ₁ ξ₃ h₁ h₃ hab
  have ha := a.smooth
  have hb := b.smooth
  let Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s := _root_.Desingularization.FunctorialResolution.SmoothDescent.fiberProductInput hIP p a b
  have hcd : pullback.fst a.morphism b.morphism ≫ a.morphism = pullback.snd a.morphism b.morphism ≫ b.morphism := pullback.condition
  let c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X₁ := ⟨pullback.fst a.morphism b.morphism, MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) (IsPullback.of_hasPullback a.morphism b.morphism).flip hb, rfl, fun _ => rfl, rfl⟩
  let d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X₃ := ⟨pullback.snd a.morphism b.morphism, MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) (IsPullback.of_hasPullback a.morphism b.morphism) ha, by
      show pullback.snd a.morphism b.morphism ≫ X₃.variety.s = pullback.fst a.morphism b.morphism ≫ X₁.variety.s
      rw [← b.comp_structureMorphism, ← a.comp_structureMorphism, ← Category.assoc, ← Category.assoc, pullback.condition],
    fun n => by
      show pullback.fst a.morphism b.morphism ⁻¹' X₁.boundary n = pullback.snd a.morphism b.morphism ⁻¹' X₃.boundary n
      rw [a.boundary_eq_preimage, b.boundary_eq_preimage]
      exact congrArg (fun g : Y.variety.X ⟶ X₂.variety.X => ⇑g ⁻¹' X₂.boundary n) hcd,
    by
      show X₁.ideal.comap (pullback.fst a.morphism b.morphism) = X₃.ideal.comap (pullback.snd a.morphism b.morphism)
      rw [a.ideal_eq_comap, b.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcd]⟩
  have hfib₃ : ∀ z : X₃.variety.X, b.morphism z = b.morphism ξ₃ → z ⤳ ξ₃ → z = ξ₃ := by
    obtain ⟨hs, hm⟩ := h₃
    rw [R.sing_eq_preimage hGS b] at hs hm
    exact ((_root_.Desingularization.FunctorialResolution.generic_points_preimage_iff_of_flat _ _ b.morphism (R.unresolvedLocus X₂) ξ₃).1 ⟨hs, hm⟩).2
  obtain ⟨y₀, hy₀1, hy₀3⟩ := Scheme.Pullback.exists_preimage_pullback ξ₁ ξ₃ hab
  let φ₀ : c.morphism.fiber ξ₁ := (c.morphism.fiberHomeo ξ₁).symm ⟨y₀, hy₀1⟩
  have hφ₀ : c.morphism.fiberι ξ₁ φ₀ = y₀ := c.morphism.fiberι_fiberHomeo_symm ξ₁ _
  have hZ : IsIrreducible (irreducibleComponent φ₀) := isIrreducible_irreducibleComponent
  let η := hZ.genericPoint
  have hη : IsGenericPoint η (irreducibleComponent φ₀) :=
    hZ.isGenericPoint_genericPoint isClosed_irreducibleComponent
  let y : Y.variety.X := c.morphism.fiberι ξ₁ η
  have hcy : c.morphism y = ξ₁ := by
    have := (c.morphism.fiberHomeo ξ₁ η).2
    rw [Scheme.Hom.fiberHomeo_apply] at this
    exact this
  have hyy₀ : y ⤳ y₀ := by
    rw [← hφ₀]
    exact (hη.specializes mem_irreducibleComponent).map (c.morphism.fiberι ξ₁).continuous
  have hdy : d.morphism y = ξ₃ := by
    apply hfib₃
    · rw [← hab, ← hcy, ← Scheme.Hom.comp_apply d.morphism b.morphism y, ← Scheme.Hom.comp_apply c.morphism a.morphism y]
      exact congrArg (fun g : Y.variety.X ⟶ X₂.variety.X => g y) hcd.symm
    · rw [← hy₀3]
      exact hyy₀.map d.morphism.continuous
  have hfib : ∀ y' : Y.variety.X, c.morphism y' = c.morphism y → y' ⤳ y → y' = y := by
    intro y' hy' hsp
    rw [hcy] at hy'
    let φ' : c.morphism.fiber ξ₁ := (c.morphism.fiberHomeo ξ₁).symm ⟨y', hy'⟩
    have hφ' : c.morphism.fiberι ξ₁ φ' = y' := c.morphism.fiberι_fiberHomeo_symm ξ₁ _
    rw [← hφ'] at hsp ⊢
    have hsp' : φ' ⤳ η := (c.morphism.fiberι ξ₁).isEmbedding.isInducing.specializes_iff.mp hsp
    have hcl : closure {φ'} = irreducibleComponent φ₀ :=
      eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible
        (hη.symm ▸ hsp'.closure_subset)
    have : φ' = η := (show IsGenericPoint φ' (irreducibleComponent φ₀) from hcl).eq hη
    rw [this]
  have := c.smooth
  refine ⟨Y, c, d, y, ?_, hcy, hdy, hcd⟩
  show y ∈ R.unresolvedLocus Y ∧ ∀ x ∈ R.unresolvedLocus Y, x ⤳ y → x = y
  rw [R.sing_eq_preimage hGS c]
  exact (_root_.Desingularization.FunctorialResolution.generic_points_preimage_iff_of_flat _ _ c.morphism (R.unresolvedLocus X₁) y).2 ⟨by rw [hcy]; exact h₁, hfib⟩

end

section

theorem _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.genericSpansExist_of_goodSmooth_of_pullbacks (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GenericSpansExist.{u} :=
  fun _ _ _ p _ _ _ _ R => _root_.Desingularization.FunctorialResolution.SmoothDescent.genericSpansExistAt_of_goodSmooth hGS hIP p R

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericSpans
