import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecAutStable
import Foliation.Curves.GaloisCharts.ResolutionPullbackLocalRings

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem isNonunitIn_image_stalk_iff {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] {E : Type u} [Field E] (e : S.functionField →+* E) (y : S)
    (a : S.presheaf.stalk y) :
    IsNonunitIn (e '' Curves.GaloisCharts.stalkImage y) (e ((stalkToFunctionField y).hom a)) ↔ ¬ IsUnit a := by
  have h1 : e '' Curves.GaloisCharts.stalkImage y = Set.range (e.comp (stalkToFunctionField y).hom) := by
    rw [Curves.GaloisCharts.stalkImage, ← Set.range_comp]; rfl
  rw [h1]
  exact Curves.GaloisCharts.isNonunitIn_range_of_injective_iff_not_isUnit _ (fun a b h => AffineCharts.stalkToFunctionField_injective y (e.injective h)) a

theorem ringDominates_of_map {S S' : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral S'] {E : Type u} [Field E]
    (q : S' ⟶ S) (hη : q (genericPoint S') = genericPoint S)
    (e : S.functionField →+* E) (e' : S'.functionField →+* E)
    (he : e'.comp (Curves.GaloisCharts.functionFieldMapOfGenericPoint q hη).hom = e) (y' : S') :
    RingDominates (e '' Curves.GaloisCharts.stalkImage (q y') : Set E) (e' '' Curves.GaloisCharts.stalkImage y') := by
  have key : ∀ a, e ((stalkToFunctionField (q y')).hom a) = e' ((stalkToFunctionField y').hom ((q.stalkMap y').hom a)) := by
    intro a
    have hT := Curves.GaloisCharts.stalkToFunctionField_comp_functionFieldMapOfGenericPoint_eq_stalkMap q hη y'
    have h2 := congrArg (fun g => e' (g.hom a)) hT
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    rw [← h2, ← he]
    rfl
  have hS : ∀ (x : S), Curves.GaloisCharts.stalkImage x = Set.range (stalkToFunctionField x).hom := fun _ => rfl
  have hS' : ∀ (x : S'), Curves.GaloisCharts.stalkImage x = Set.range (stalkToFunctionField x).hom := fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [hS, hS']
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨(q.stalkMap y').hom a, rfl⟩, (key a).symm⟩
  · intro z hz
    rw [hS] at hz
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hz
    refine (isNonunitIn_image_stalk_iff e (q y') a).trans ?_
    rw [key a, isNonunitIn_image_stalk_iff e' y' ((q.stalkMap y').hom a), isUnit_map_iff]

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

theorem exists_principalizedResolutionLocalRings_mem_stalk (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) :
    ∃ O ∈ principalizedResolutionLocalRings R P k D hD f, (O : Set E) = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  let eYk : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField →ₐ[k] E :=
    { principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP with commutes' := fun c => principalizedSpecFunctionFieldEmbedding_algebraMap R hR P k D hD f hf hP c }
  have hcoe : ((((principalizedSpecModel R hR P k D hD f hf hP).stalkSubalgebra y).map eYk : Subalgebra k E) : Set E) =
      principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y := by
    rw [Subalgebra.coe_map, principalizedSpecModel_pt]
    rfl
  exact ⟨_, (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP _).2 ⟨y, hcoe⟩, hcoe⟩

theorem mem_centre_iff_isNonunitIn (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) (a : D) :
    a ∈ (principalizedSpecToSpec R hR P k D hD f hf y).asIdeal ↔
      IsNonunitIn (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y) (a : E) := by
  set p := principalizedSpecToSpec R hR P k D hD f hf y
  haveI := p.isPrime
  letI : Algebra D ((Spec (.of D)).presheaf.stalk p) := StructureSheaf.stalkAlgebra D p
  haveI : IsLocalization.AtPrime ((Spec (.of D)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk D p
  have hg : principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP ((stalkToFunctionField y).hom ((principalizedSpecToSpec R hR P k D hD f hf).stalkMap y (algebraMap D _ a))) =
      (a : E) :=
    principalizedSpecStalkEmbedding_germ R hR P k D hD f hf hP y a trivial
  rw [← hg, isNonunitIn_image_stalk_iff, isUnit_map_iff, IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal a]
  exact ⟨fun h hn => hn h, fun h => Classical.byContradiction fun hn => h hn⟩

end

section
variable (k : Type u) [Field k] {E : Type u} [Field E] [Algebra k E] (D D' : Subalgebra k E) (hle : D ≤ D')

noncomputable abbrev specInclusion : Spec (.of D') ⟶ Spec (.of D) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)

theorem specInclusion_comp : specInclusion k D D' hle ≫ Curves.GaloisCharts.specStructureMap k D = Curves.GaloisCharts.specStructureMap k D' := by
  simp only [specInclusion, Curves.GaloisCharts.specStructureMap, ← Spec.map_comp]
  congr 1

theorem specInclusion_appTop (d : D) : (specInclusion k D D' hle).appTop ((Scheme.ΓSpecIso (.of D)).inv d) =
    (Scheme.ΓSpecIso (.of D')).inv (Subalgebra.inclusion hle d) :=
  (congrArg (fun g => g.hom d)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom))).symm

theorem iof_comap_specInclusion (f : D) : (principalIdealSheaf k D f).comap (specInclusion k D D' hle) = principalIdealSheaf k D' (Subalgebra.inclusion hle f) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_map_appLE (principalIdealSheaf k D f) (specInclusion k D D' hle)
    ⟨⊤, isAffineOpen_top _⟩ ⟨(specInclusion k D D' hle) ⁻¹ᵁ ⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h1
  refine h1.trans ?_
  rw [principalIdealSheaf, principalIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal_top, Scheme.IdealSheafData.ofIdealTop_ideal_top,
    Ideal.map_span, Set.image_singleton]
  congr 2
  exact specInclusion_appTop k D D' hle f

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (P : PrincipalizationRule.{u})
  (hP : IsGoodPrincipalizationRule P) (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E]
  (D D' : Subalgebra k E) (hD : D.FG) (hD' : D'.FG) (hle : D ≤ D') (f : D) (hf : f ≠ 0)
  (hf' : Subalgebra.inclusion hle f ≠ 0)
  [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D' hD').top]
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top] [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top]
include hR hP

theorem exists_blowup_comparison_of_etale (het : (Subalgebra.inclusion hle).toRingHom.Etale) :
    ∃ q2 : (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top ⟶ (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top,
      q2 ≫ principalizedSpecToSpec R hR.1 P k D hD f hf = principalizedSpecToSpec R hR.1 P k D' hD' _ hf' ≫ specInclusion k D D' hle ∧
      (∀ (y : (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top) (Q : Spec (.of D')),
        specInclusion k D D' hle Q = principalizedSpecToSpec R hR.1 P k D hD f hf y → ∃ y', q2 y' = y) ∧ Flat q2 := by
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D' hD'
  haveI hψet : Etale (specInclusion k D D' hle) := (HasRingHomProperty.Spec_iff (P := @Etale)).2 het
  have hpb : Hironaka.IsPullbackSeq (specInclusion k D D' hle) (specResolutionSeq R k D' hD') (specResolutionSeq R k D hD) :=
    hR.2.1 k _ _ (Curves.GaloisCharts.specStructureMap k D) (Curves.GaloisCharts.specStructureMap k D') (specInclusion k D D' hle) 0 (specInclusion_comp k D D' hle)
  obtain ⟨E1, hE1⟩ := Curves.GaloisCharts.exists_pullbackSeq_top_iso_pullback (specInclusion k D D' hle) _ _ hpb
  let q1 : (specResolutionSeq R k D' hD').top ⟶ (specResolutionSeq R k D hD).top :=
    E1.hom ≫ pullback.snd (specInclusion k D D' hle) (specResolutionSeq R k D hD).topMap
  haveI : Etale q1 := inferInstance
  have hq1 : q1 ≫ (specResolutionSeq R k D hD).topMap = (specResolutionSeq R k D' hD').topMap ≫ specInclusion k D D' hle := by
    simp only [q1, Category.assoc, ← pullback.condition, ← hE1]
  haveI := specResolutionSeq_smooth R hR.1 k D hD
  haveI := specResolutionSeq_isProper R hR.1 k D hD
  haveI := specResolutionSeq_smooth R hR.1 k D' hD'
  haveI := specResolutionSeq_isProper R hR.1 k D' hD'
  have hp : q1 ≫ ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) =
      (specResolutionSeq R k D' hD').topMap ≫ Curves.GaloisCharts.specStructureMap k D' := by
    rw [← Category.assoc, hq1, Category.assoc, specInclusion_comp]
  have hIeq : ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).comap q1 =
      (principalIdealSheaf k D' (Subalgebra.inclusion hle f)).comap (specResolutionSeq R k D' hD').topMap := by
    rw [← Scheme.IdealSheafData.comap_comp, hq1, Scheme.IdealSheafData.comap_comp, iof_comap_specInclusion]
  have hI' : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).comap q1) := by
    rw [hIeq]; exact specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR.1 k D' hD' _ hf'
  have hpb2 := hP.pullback_etale k (specResolutionSeq R k D hD).top (specResolutionSeq R k D' hD').top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D)
    ((specResolutionSeq R k D' hD').topMap ≫ Curves.GaloisCharts.specStructureMap k D') q1 hp _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR.1 k D hD f hf) hI'
  have key : ∀ (J : (specResolutionSeq R k D' hD').top.IdealSheafData) (hJ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J),
      J = (principalIdealSheaf k D' (Subalgebra.inclusion hle f)).comap (specResolutionSeq R k D' hD').topMap →
      IsPullbackOutput q1
        (P k (specResolutionSeq R k D' hD').top ((specResolutionSeq R k D' hD').topMap ≫ Curves.GaloisCharts.specStructureMap k D') J hJ)
        (principalizationOfResolvedSpec R hR.1 P k D hD f hf) →
      IsPullbackOutput q1 (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf') (principalizationOfResolvedSpec R hR.1 P k D hD f hf) := by
    rintro J hJ rfl h
    exact h
  obtain ⟨r, e, hr, -, -, -, hfst, -, -, -⟩ := key _ hI' hIeq hpb2
  have key2 : ∀ n : ℕ, n = (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.length →
      ∀ E2 : (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top ≅
        pullback q1 ((principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.structMap n),
      E2.hom ≫ pullback.fst q1 ((principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.structMap n) =
        (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.topMap →
      ∃ E2 : (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top ≅ pullback q1 (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap,
        E2.hom ≫ pullback.fst q1 (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap =
          (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.topMap := by
    rintro n rfl E2 hE2
    exact ⟨E2, hE2⟩
  obtain ⟨E2, hE2⟩ := key2 _ hr (e _ le_rfl) (hfst _ le_rfl)
  let q2 : (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top ⟶ (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top :=
    E2.hom ≫ pullback.snd q1 (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap
  have hq2 : q2 ≫ (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap = (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.topMap ≫ q1 := by
    simp only [q2, Category.assoc, ← pullback.condition, ← hE2]
  refine ⟨q2, ?_, ?_, inferInstance⟩
  · show q2 ≫ (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap =
      ((principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.topMap ≫ (specResolutionSeq R k D' hD').topMap) ≫ specInclusion k D D' hle
    rw [← Category.assoc, hq2, Category.assoc, hq1, Category.assoc]
  · intro y Q hQ
    obtain ⟨z1, -, hz1⟩ := Scheme.Pullback.exists_preimage_pullback (f := specInclusion k D D' hle)
      (g := (specResolutionSeq R k D hD).topMap) Q ((principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap y) hQ
    have hq1z : q1 (E1.inv z1) = (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap y := by
      have : (E1.inv ≫ q1) z1 = (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap y := by
        simp only [q1, Iso.inv_hom_id_assoc]; exact hz1
      simpa using this
    obtain ⟨z2, -, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := q1)
      (g := (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.topMap) (E1.inv z1) y hq1z
    refine ⟨E2.inv z2, ?_⟩
    have : (E2.inv ≫ q2) z2 = y := by simp only [q2, Iso.inv_hom_id_assoc]; exact hz2
    simpa using this

theorem principalizedSpecFunctionFieldEmbedding_comp_blowupComparison (q2 : (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top ⟶ (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top)
    (hq : q2 ≫ principalizedSpecToSpec R hR.1 P k D hD f hf = principalizedSpecToSpec R hR.1 P k D' hD' _ hf' ≫ specInclusion k D D' hle)
    (hη : q2 (genericPoint _) = genericPoint _) :
    (principalizedSpecFunctionFieldEmbedding R hR.1 P k D' hD' _ hf' hP).comp (Curves.GaloisCharts.functionFieldMapOfGenericPoint q2 hη).hom = principalizedSpecFunctionFieldEmbedding R hR.1 P k D hD f hf hP := by
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (q2 ⁻¹ᵁ (⊤ : (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top.Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  refine principalizedSpecFunctionFieldEmbedding_unique R hR.1 P k D hD f hf hP _ ?_
  intro d
  simp only [RingHom.comp_apply]
  rw [Curves.GaloisCharts.functionFieldMapOfGenericPoint_germ q2 hη ⊤]
  have h1 : q2.app ⊤ ((principalizedSpecToSpec R hR.1 P k D hD f hf).appTop ((Scheme.ΓSpecIso (.of D)).inv d)) =
      (principalizedSpecToSpec R hR.1 P k D' hD' _ hf').appTop ((Scheme.ΓSpecIso (.of D')).inv (Subalgebra.inclusion hle d)) := by
    have := congrArg (fun g => g.appTop.hom ((Scheme.ΓSpecIso (.of D)).inv d)) hq
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [specInclusion_appTop] at this
    exact this
  change principalizedSpecFunctionFieldEmbedding R hR.1 P k D' hD' _ hf' hP ((principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top.germToFunctionField ⊤
    (q2.app ⊤ ((principalizedSpecToSpec R hR.1 P k D hD f hf).appTop ((Scheme.ΓSpecIso (.of D)).inv d)))) = d
  rw [h1, principalizedSpecFunctionFieldEmbedding_germ]
  rfl

end

end Foliation.AllRanks.Global.Assembly
