import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Fiber
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.SmoothSpanExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.generic_points_preimage_iff_of_flat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u} := by
  intro X X' f _ S x'
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · intro y hy hsp
      obtain ⟨y', hy'sp, hfy'⟩ := (Flat.generalizingMap f) hsp
      have hy'S : y' ∈ f ⁻¹' S := by
        show f y' ∈ S
        rw [hfy']
        exact hy
      have := hmax y' hy'S hy'sp
      subst this
      exact hfy'.symm
    · intro y hfy hsp
      apply hmax y _ hsp
      show f y ∈ S
      rw [hfy]
      exact hx
  · rintro ⟨⟨hx, hmaxS⟩, hfib⟩
    refine ⟨hx, ?_⟩
    intro y hy hsp
    have hsp' : f y ⤳ f x' := hsp.map f.base.hom.continuous
    have hfy : f y = f x' := hmaxS (f y) hy hsp'
    exact hfib y hfy hsp

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.hom_to_uliftInt_eq {X : Scheme.{u}} (f g : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) : f = g := specULiftZIsTerminal.hom_ext f g

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.towerMap_isPullback {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) :
    IsPullback (R.map a i) ((R.T W).p i) ((R.T V).p i) a.f :=
  (Classical.choose_spec (R.func V W a) i).1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.towerMap_condition {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) : R.map a i ≫ (R.T V).p i = (R.T W).p i ≫ a.f :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.towerMap_isPullback R a i).w

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.smooth_towerMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) : Smooth (R.map a i) := by
  have := a.smooth
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.towerMap_isPullback R a i).flip ‹_›

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isReduced_towerLevel (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (i : ℕ) : IsReduced ((R.T V).Y i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isProper_towerProjection (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (i : ℕ) : IsProper ((R.T V).p i) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h i).2.2.2.1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.stageVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (i : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := (R.T V).Y i
  s := (R.T V).p i ≫ V.s
  reduced := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isReduced_towerLevel R V i
  separated := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isProper_towerProjection R V i
    have := V.separated
    infer_instance
  lft := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isProper_towerProjection R V i
    have := V.lft
    infer_instance
  qc := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isProper_towerProjection R V i
    have := V.qc
    infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isRegularLocalRing_towerMap_iff (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (z : (R.T W).Y j) :
    IsRegularLocalRing (((R.T W).Y j).presheaf.stalk z) ↔
      IsRegularLocalRing (((R.T V).Y j).presheaf.stalk (R.map a j z)) :=
  hRS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.stageVariety R V j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.stageVariety R W j) ⟨R.map a j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.smooth_towerMap R a j⟩ z

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.singularLocus_eq_preimage (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) :
    R.singularImage W = a.f ⁻¹' R.singularImage V := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨R.map a j z, fun h ↦ hz ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isRegularLocalRing_towerMap_iff R hRS a z).mpr h), ?_⟩
    show ((R.T V).p j) (R.map a j z) = a.f ((R.T W).p j z)
    rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.towerMap_condition, Scheme.Hom.comp_apply]
  · rintro ⟨z, hz, hzy⟩
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.towerMap_isPullback R a j
    obtain ⟨z₀, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback z y hzy
    refine ⟨hP.isoPullback.inv z₀, ?_, ?_⟩
    · intro hreg
      apply hz
      have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.isRegularLocalRing_towerMap_iff R hRS a (hP.isoPullback.inv z₀)).mp hreg
      rwa [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, h1] at this
    · rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_snd, h2]

end

end

section

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.spanIntVariety (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) {X₁ X₂ X₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom X₁ X₂) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom X₃ X₂) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} where
  X := pullback a.f b.f
  s := pullback.fst a.f b.f ≫ X₁.s
  reduced := by
    have := a.smooth
    have := X₃.reduced
    exact h _ _ (pullback.snd a.f b.f)
  separated := by
    have := b.smooth
    have : IsSeparated b.f := by
      have : IsSeparated (b.f ≫ X₂.s) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.hom_to_uliftInt_eq (b.f ≫ X₂.s) X₃.s]; exact X₃.separated
      exact IsSeparated.of_comp b.f X₂.s
    have := X₁.separated
    infer_instance
  lft := by
    have := b.smooth
    have := X₁.lft
    infer_instance
  qc := by
    have : QuasiCompact b.f := by
      have : QuasiCompact (b.f ≫ X₂.s) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.hom_to_uliftInt_eq (b.f ≫ X₂.s) X₃.s]; exact X₃.qc
      have := X₂.separated
      exact QuasiCompact.of_comp b.f X₂.s
    have := X₁.qc
    infer_instance

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.smooth_span_exists (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpansOfGenericPoints.{u} := by
  intro j R X₁ X₂ X₃ a b ξ₁ ξ₃ h₁ h₃ hab
  have ha := a.smooth
  have hb := b.smooth
  let Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.spanIntVariety h a b
  let c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X₁ := ⟨pullback.fst a.f b.f, MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) (IsPullback.of_hasPullback a.f b.f).flip hb⟩
  let d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X₃ := ⟨pullback.snd a.f b.f, MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Smooth) (IsPullback.of_hasPullback a.f b.f) ha⟩
  have hcd : c.f ≫ a.f = d.f ≫ b.f := pullback.condition
  have hfib₃ : ∀ z : X₃.X, b.f z = b.f ξ₃ → z ⤳ ξ₃ → z = ξ₃ := by
    obtain ⟨hs, hm⟩ := h₃
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.singularLocus_eq_preimage R hRS b] at hs hm
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.generic_points_preimage_iff_of_flat _ _ b.f (R.singularImage X₂) ξ₃).1 ⟨hs, hm⟩).2
  obtain ⟨y₀, hy₀1, hy₀3⟩ := Scheme.Pullback.exists_preimage_pullback ξ₁ ξ₃ hab
  let φ₀ : c.f.fiber ξ₁ := (c.f.fiberHomeo ξ₁).symm ⟨y₀, hy₀1⟩
  have hφ₀ : c.f.fiberι ξ₁ φ₀ = y₀ := c.f.fiberι_fiberHomeo_symm ξ₁ _
  have hZ : IsIrreducible (irreducibleComponent φ₀) := isIrreducible_irreducibleComponent
  let η := hZ.genericPoint
  have hη : IsGenericPoint η (irreducibleComponent φ₀) :=
    hZ.isGenericPoint_genericPoint isClosed_irreducibleComponent
  let y : Y.X := c.f.fiberι ξ₁ η
  have hcy : c.f y = ξ₁ := by
    have := (c.f.fiberHomeo ξ₁ η).2
    rw [Scheme.Hom.fiberHomeo_apply] at this
    exact this
  have hyy₀ : y ⤳ y₀ := by
    rw [← hφ₀]
    exact (hη.specializes mem_irreducibleComponent).map (c.f.fiberι ξ₁).continuous
  have hdy : d.f y = ξ₃ := by
    apply hfib₃
    · rw [← hab, ← hcy, ← Scheme.Hom.comp_apply d.f b.f y, ← Scheme.Hom.comp_apply c.f a.f y, hcd]
    · rw [← hy₀3]
      exact hyy₀.map d.f.continuous
  have hfib : ∀ y' : Y.X, c.f y' = c.f y → y' ⤳ y → y' = y := by
    intro y' hy' hsp
    rw [hcy] at hy'
    let φ' : c.f.fiber ξ₁ := (c.f.fiberHomeo ξ₁).symm ⟨y', hy'⟩
    have hφ' : c.f.fiberι ξ₁ φ' = y' := c.f.fiberι_fiberHomeo_symm ξ₁ _
    rw [← hφ'] at hsp ⊢
    have hsp' : φ' ⤳ η := (c.f.fiberι ξ₁).isEmbedding.isInducing.specializes_iff.mp hsp
    have hcl : closure {φ'} = irreducibleComponent φ₀ :=
      eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible
        (hη.symm ▸ hsp'.closure_subset)
    have : φ' = η := (show IsGenericPoint φ' (irreducibleComponent φ₀) from hcl).eq hη
    rw [this]
  have := c.smooth
  refine ⟨Y, c, d, y, ?_, hcy, hdy, hcd⟩
  show y ∈ R.singularImage Y ∧ ∀ x ∈ R.singularImage Y, x ⤳ y → x = y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.singularLocus_eq_preimage R hRS c]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.generic_points_preimage_iff_of_flat _ _ c.f (R.singularImage X₁) y).2 ⟨⟨by rw [hcy]; exact h₁.1, by rw [hcy]; exact h₁.2⟩, hfib⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpanTowers.SmoothSpanExistence
