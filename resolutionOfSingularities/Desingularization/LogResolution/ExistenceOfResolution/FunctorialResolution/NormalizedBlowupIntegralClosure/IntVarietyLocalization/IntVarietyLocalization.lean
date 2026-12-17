import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.IsomorphismLocusExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.FlatStalkIsomorphisms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

section

section

variable {X : Type*} [TopologicalSpace X]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.exists_generization_mem_irreducibleComponents [QuasiSober X] (z : X) : ∃ g : X, g ⤳ z ∧ closure {g} ∈ irreducibleComponents X := by
  obtain ⟨u, hu, hzu⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (closure {z}) isIrreducible_singleton.closure
  obtain ⟨g, hg⟩ := QuasiSober.sober hu.1 (isClosed_of_mem_irreducibleComponents u hu)
  refine ⟨g, hg.specializes (hzu (subset_closure rfl)), ?_⟩
  rw [hg.def]
  exact hu

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.eq_of_specializes_generic [T0Space X] {g h : X} (hg : closure {g} ∈ irreducibleComponents X) (hh : h ⤳ g) : h = g := by
  have h1 : closure {g} ⊆ closure {h} := specializes_iff_closure_subset.mp hh
  have h2 : closure {h} ⊆ closure {g} := hg.2 isIrreducible_singleton.closure h1
  have hgh : g ⤳ h := specializes_iff_closure_subset.mpr h2
  exact (hh.antisymm hgh).eq

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.closure_mem_irreducibleComponents_of_minimal [QuasiSober X] [T0Space X] {y : X} (hy : ∀ h : X, h ⤳ y → h = y) :
    closure {y} ∈ irreducibleComponents X := by
  obtain ⟨g, hgy, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.exists_generization_mem_irreducibleComponents y
  rw [← hy g hgy]
  exact hg

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.mem_of_dense_of_generic [NoetherianSpace X] {y : X} (hy : closure {y} ∈ irreducibleComponents X) {D : Set X}
    (hD : IsOpen D) (hd : Dense D) : y ∈ D := by
  obtain ⟨o, ho, hne, hoy⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hy
  obtain ⟨t, hto, htD⟩ := hd.inter_open_nonempty o ho hne
  have hyt : y ⤳ t := specializes_iff_mem_closure.mpr (hoy hto)
  exact hyt.mem_open hD htD

end

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.towerMap_isPullback_unique {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) :
    IsPullback (R.map a i) ((R.T W).p i) ((R.T V).p i) a.f ∧
      ∀ h : (R.T W).Y i ⟶ (R.T V).Y i, h ≫ (R.T V).p i = (R.T W).p i ≫ a.f → h = R.map a i :=
  ⟨(Classical.choose_spec (R.func V W a) i).1, (Classical.choose_spec (R.func V W a) i).2.1⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.localizationMap_isPullback {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) :
    IsPullback (R.localSchemeMap a w) (pullback.snd _ _) (pullback.snd _ _) (Spec.map (a.f.stalkMap w)) := by
  have outer := (IsPullback.of_hasPullback ((R.T W).p j) (W.X.fromSpecStalk w)).paste_horiz
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.towerMap_isPullback_unique R a j).1
  have h1 : R.localSchemeMap a w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ R.map a j := pullback.lift_fst _ _ _
  have h2 : Spec.map (a.f.stalkMap w) ≫ V.X.fromSpecStalk (a.f w) = W.X.fromSpecStalk w ≫ a.f :=
    Scheme.SpecMap_stalkMap_fromSpecStalk a.f
  rw [← h1, ← h2] at outer
  exact outer.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isAffineHom_localizationMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) : IsAffineHom (R.localSchemeMap a w) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.localizationMap_isPullback R a w).flip
    inferInstance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isReduced_tower (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsReduced ((R.T V).Y j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.2.1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isProper_tower_proj (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsProper ((R.T V).p j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.1

omit R in
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isNoetherian_intVariety (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsNoetherian V.X := by
  have := V.lft
  have := V.qc
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.s
  exact {}

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localNoetherianReduced : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.LocalNoetherianReduced.{u} := by
  intro j R W w
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isNoetherian_intVariety W
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isProper_tower_proj R W
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isReduced_tower R W
  have hp : IsProper (R.localSchemeToSpecStalk W w) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeToSpecStalk
    exact MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) inferInstance
  refine ⟨?_, ?_⟩
  · have : IsLocallyNoetherian (R.localScheme W w) := LocallyOfFiniteType.isLocallyNoetherian (R.localSchemeToSpecStalk W w)
    have : CompactSpace (R.localScheme W w) := QuasiCompact.compactSpace_of_compactSpace (R.localSchemeToSpecStalk W w)
    exact {}
  · have hst : ∀ z : R.localScheme W w, _root_.IsReduced ((R.localScheme W w).presheaf.stalk z) := by
      intro z
      have hi := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.StalkBaseChange.isIso_stalkMap_pullback_fst_fromSpecStalk _ _ ((R.T W).p j) w z
      let e := (asIso ((pullback.fst ((R.T W).p j) (W.X.fromSpecStalk w)).stalkMap z)).commRingCatIsoToRingEquiv
      exact isReduced_of_injective e.symm.toRingHom e.symm.injective
    exact isReduced_of_isReduced_stalk _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.localClosedFiberNowhereDense : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.LocalClosedFiberNowhereDense.{u} := by
  intro j R W w hw
  obtain ⟨Rg, hR, hT⟩ := R.ok W
  obtain ⟨-, -, -, hprop, hred, hdense, hiso⟩ := hT j
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isNoetherian_intVariety W
  have hYn : IsNoetherian ((R.T W).Y j) := by
    have : IsLocallyNoetherian ((R.T W).Y j) := LocallyOfFiniteType.isLocallyNoetherian ((R.T W).p j)
    have : CompactSpace ((R.T W).Y j) := QuasiCompact.compactSpace_of_compactSpace ((R.T W).p j)
    exact {}
  let fst := pullback.fst ((R.T W).p j) (W.X.fromSpecStalk w)
  let G : Set (R.localScheme W w) := fst ⁻¹' (((R.T W).p j ⁻¹ᵁ Rg : ((R.T W).Y j).Opens) : Set ((R.T W).Y j))
  have hGo : IsOpen G := ((R.T W).p j ⁻¹ᵁ Rg).2.preimage fst.continuous
  have hFG : R.localSchemeToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.X.presheaf.stalk w)} ⊆ Gᶜ := by
    intro z hz hzG
    have h1 : (R.T W).p j (fst z) = w := by
      have hc := congrArg (fun f => f.base z)
        (pullback.condition (f := (R.T W).p j) (g := W.X.fromSpecStalk w))
      simp only [Scheme.Hom.comp_base] at hc
      change (R.T W).p j (fst z) = W.X.fromSpecStalk w (R.localSchemeToSpecStalk W w z) at hc
      rw [hc, Set.mem_singleton_iff.mp hz, Scheme.fromSpecStalk_closedPoint]
    obtain ⟨⟨x, hx, hxw⟩, -⟩ := hw
    have hwR : w ∈ Rg := h1 ▸ hzG
    have hreg := (hR w).1 hwR
    subst hxw
    exact hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IsomorphismLocusExtension.isRegularLocalRing_stalk_of_isIso_restrict _ Rg hiso x hwR hreg)
  have hGd : Dense G := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨z, hzU⟩
    obtain ⟨g, hgz, hgc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.exists_generization_mem_irreducibleComponents z
    refine ⟨g, hgz.mem_open hU hzU, ?_⟩
    have hgen : GeneralizingMap fst := Flat.generalizingMap fst
    have hmin : ∀ h : (R.T W).Y j, h ⤳ fst g → h = fst g := by
      intro h hh
      obtain ⟨g', hg'g, hg'h⟩ := hgen hh
      rw [← hg'h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.eq_of_specializes_generic hgc hg'g]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.mem_of_dense_of_generic (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.closure_mem_irreducibleComponents_of_minimal hmin) ((R.T W).p j ⁻¹ᵁ Rg).2 hdense
  have hN : IsNowhereDense Gᶜ := by
    rw [(hGo.isClosed_compl).isNowhereDense_iff, interior_compl, hGd.closure_eq, Set.compl_univ]
  exact hN.mono hFG

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
