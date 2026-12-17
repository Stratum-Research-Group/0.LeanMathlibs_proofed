import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecFirstClauses
import Foliation.Curves.GaloisCharts.ResolutionIsoOverSmoothLocusProof

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section
variable (k : Type u) [Field k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (f : D)

theorem not_mem_principalIdealSheaf_support_of_not_mem (x : Spec (.of D)) (hfP : f ∉ x.asIdeal) :
    x ∉ (principalIdealSheaf k D f).support := by
  intro h
  rw [Scheme.IdealSheafData.mem_support_iff] at h
  have h1 := h ⟨⊤, isAffineOpen_top _⟩
  rw [principalIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal_top, Scheme.mem_zeroLocus_iff] at h1
  have hb : x ∈ (Spec (.of D)).basicOpen ((Scheme.ΓSpecIso (.of D)).inv f) := by
    rw [basicOpen_eq_of_affine]
    exact hfP
  exact h1 _ (Ideal.subset_span rfl) hb

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

noncomputable abbrev principalizedSpecToSpec : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ⟶ Spec (.of D) :=
  (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap

noncomputable def principalizedSpecStalkEmbedding (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.stalk y →+* E :=
  (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).comp (stalkToFunctionField y).hom

theorem principalizedSpecStalkEmbedding_range (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) :
    Set.range (principalizedSpecStalkEmbedding R hR P k D hD f hf hP y) = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y := by
  rw [Curves.GaloisCharts.stalkImage, ← Set.range_comp]
  rfl

theorem principalizedSpecStalkEmbedding_germ (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) (d : D)
    (hx : principalizedSpecToSpec R hR P k D hD f hf y ∈ (⊤ : (Spec (.of D)).Opens)) :
    principalizedSpecStalkEmbedding R hR P k D hD f hf hP y ((principalizedSpecToSpec R hR P k D hD f hf).stalkMap y
      ((Spec (.of D)).presheaf.germ ⊤ (principalizedSpecToSpec R hR P k D hD f hf y) hx
        ((Scheme.ΓSpecIso (.of D)).inv d))) = (d : E) := by
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty ((principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ (⊤ : (Spec (.of D)).Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  rw [Scheme.Hom.germ_stalkMap_apply]
  have h := Curves.GaloisCharts.stalkToFunctionField_germ_eq_germToFunctionField ((principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ (⊤ : (Spec (.of D)).Opens)) y hx
    ((principalizedSpecToSpec R hR P k D hD f hf).app ⊤ ((Scheme.ΓSpecIso (.of D)).inv d))
  exact (congrArg (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP) h).trans (principalizedSpecFunctionFieldEmbedding_germ R hR P k D hD f hf hP d)

theorem locSet_subset_principalizedSpecStalkEmbedding_range (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) :
    localizationSet k D (principalizedSpecToSpec R hR P k D hD f hf y).asIdeal ⊆ Set.range (principalizedSpecStalkEmbedding R hR P k D hD f hf hP y) := by
  rintro z ⟨a, b, hb, rfl⟩
  set p := principalizedSpecToSpec R hR P k D hD f hf y
  haveI := p.isPrime
  letI : Algebra D ((Spec (.of D)).presheaf.stalk p) := StructureSheaf.stalkAlgebra D p
  haveI : IsLocalization.AtPrime ((Spec (.of D)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk D p
  have hu : IsUnit (algebraMap D ((Spec (.of D)).presheaf.stalk p) b) :=
    IsLocalization.map_units _ (⟨b, hb⟩ : p.asIdeal.primeCompl)
  obtain ⟨u, hu1⟩ := hu.exists_right_inv
  let g := (principalizedSpecStalkEmbedding R hR P k D hD f hf hP y).comp ((principalizedSpecToSpec R hR P k D hD f hf).stalkMap y).hom
  have hg : ∀ d : D, g (algebraMap D ((Spec (.of D)).presheaf.stalk p) d) = (d : E) :=
    fun d => principalizedSpecStalkEmbedding_germ R hR P k D hD f hf hP y d trivial
  refine ⟨((principalizedSpecToSpec R hR P k D hD f hf).stalkMap y).hom (algebraMap _ _ a * u), ?_⟩
  have h1 : g (algebraMap D _ b * u) = 1 := by rw [hu1, map_one]
  rw [map_mul, hg] at h1
  show g (algebraMap D _ a * u) = _
  rw [map_mul, hg, eq_inv_of_mul_eq_one_right h1, div_eq_mul_inv]

theorem principalizedSpecStalkEmbedding_range_subset_locSet (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hbij : Function.Bijective ((principalizedSpecToSpec R hR P k D hD f hf).stalkMap y).hom) :
    Set.range (principalizedSpecStalkEmbedding R hR P k D hD f hf hP y) ⊆ localizationSet k D (principalizedSpecToSpec R hR P k D hD f hf y).asIdeal := by
  rintro _ ⟨t, rfl⟩
  set p := principalizedSpecToSpec R hR P k D hD f hf y
  haveI := p.isPrime
  letI : Algebra D ((Spec (.of D)).presheaf.stalk p) := StructureSheaf.stalkAlgebra D p
  haveI : IsLocalization.AtPrime ((Spec (.of D)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk D p
  obtain ⟨s, rfl⟩ := hbij.2 t
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl s
  let g := (principalizedSpecStalkEmbedding R hR P k D hD f hf hP y).comp ((principalizedSpecToSpec R hR P k D hD f hf).stalkMap y).hom
  have hg : ∀ d : D, g (algebraMap D ((Spec (.of D)).presheaf.stalk p) d) = (d : E) :=
    fun d => principalizedSpecStalkEmbedding_germ R hR P k D hD f hf hP y d trivial
  have hb0 : ((b : D) : E) ≠ 0 := by
    intro h; apply b.2
    have : (b : D) = 0 := Subtype.val_injective h
    rw [this]; exact p.asIdeal.zero_mem
  have hs := IsLocalization.mk'_spec ((Spec (.of D)).presheaf.stalk p) a b
  have h2 := congrArg g hs
  rw [map_mul, hg, hg] at h2
  refine ⟨a, b, b.2, ?_⟩
  show g _ = _
  rw [eq_div_iff hb0]
  exact h2

theorem locSet_mem_principalizedResolutionLocalRings_of_smooth_off_divisor (Pr : Ideal D) (hP' : Pr.IsPrime) (hfP : f ∉ Pr)
    (hsm : ∃ g : D, g ∉ Pr ∧ Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k D (g : E)))
    (O₀ : Subalgebra k E) (hO₀ : (O₀ : Set E) = localizationSet k D Pr) :
    O₀ ∈ principalizedResolutionLocalRings R P k D hD f ∧
      ∀ O ∈ principalizedResolutionLocalRings R P k D hD f, RingDominates (O₀ : Set E) (O : Set E) → O = O₀ := by
  obtain ⟨g0, hg0, hsm0⟩ := hsm
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  have hp := Curves.GaloisCharts.mem_smoothLocus_of_awaySubalgebra_smooth k D hD Pr hP' g0 hg0 hsm0
  have hiso := specResolutionSeq_isIso_of_isLocallyGeneratedByNonZeroDivisor_over_smoothLocus R hR k D hD
  obtain ⟨y1, hy1⟩ := Curves.GaloisCharts.exists_preimage_of_mem_of_isIso_restrict (specResolutionSeq R k D hD).topMap _ hiso hp
  have hG := principalizationOfResolvedSpec_good R hR P k D hD f hf hP
  have hq : y1 ∈ ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).support.compl := by
    show y1 ∉ ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).support
    rw [Scheme.IdealSheafData.support_comap]
    show (specResolutionSeq R k D hD).topMap y1 ∉ (principalIdealSheaf k D f).support
    rw [hy1]
    exact not_mem_principalIdealSheaf_support_of_not_mem k D f _ hfP
  obtain ⟨y2, hy2⟩ := Curves.GaloisCharts.exists_preimage_of_mem_of_isIso_restrict (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap _ hG.isIso_restrict_compl_support hq
  subst hy2
  have hmem1 : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap y2 ∈
      (specResolutionSeq R k D hD).topMap ⁻¹ᵁ (Curves.GaloisCharts.specStructureMap k D).smoothLocus := by
    show (specResolutionSeq R k D hD).topMap ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap y2) ∈ (Curves.GaloisCharts.specStructureMap k D).smoothLocus
    rw [hy1]; exact hp
  have hb1 : Function.Bijective ((specResolutionSeq R k D hD).topMap.stalkMap ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap y2)).hom := by
    have h1 : IsIso (((specResolutionSeq R k D hD).topMap ∣_ (Curves.GaloisCharts.specStructureMap k D).smoothLocus).stalkMap ⟨_, hmem1⟩) :=
      ((isIso_iff_isIso_stalkMap _).mp hiso).2 _
    have h2 : IsIso ((specResolutionSeq R k D hD).topMap.stalkMap ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap y2)) :=
      ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (morphismRestrictStalkMap (specResolutionSeq R k D hD).topMap _ ⟨_, hmem1⟩)).mp h1
    exact (ConcreteCategory.isIso_iff_bijective _).mp h2
  have hmem2 : y2 ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ⁻¹ᵁ
      ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).support.compl := hq
  have hb2 : Function.Bijective ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap.stalkMap y2).hom := by
    have h1 : IsIso (((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ∣_
        ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).support.compl).stalkMap ⟨_, hmem2⟩) :=
      ((isIso_iff_isIso_stalkMap _).mp hG.isIso_restrict_compl_support).2 _
    have h2 : IsIso ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap.stalkMap y2) :=
      ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
        (morphismRestrictStalkMap (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap _ ⟨_, hmem2⟩)).mp h1
    exact (ConcreteCategory.isIso_iff_bijective _).mp h2
  have hb : Function.Bijective ((principalizedSpecToSpec R hR P k D hD f hf).stalkMap y2).hom := by
    rw [principalizedSpecToSpec, Scheme.Hom.stalkMap_comp]
    exact hb2.comp hb1
  have hPy : Pr = (principalizedSpecToSpec R hR P k D hD f hf y2).asIdeal := by
    show Pr = ((specResolutionSeq R k D hD).topMap ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap y2)).asIdeal
    rw [hy1]
  have hEq : (O₀ : Set E) = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y2 := by
    rw [hO₀, hPy, ← principalizedSpecStalkEmbedding_range]
    exact le_antisymm (locSet_subset_principalizedSpecStalkEmbedding_range R hR P k D hD f hf hP y2) (principalizedSpecStalkEmbedding_range_subset_locSet R hR P k D hD f hf hP y2 hb)
  have hmemb : O₀ ∈ principalizedResolutionLocalRings R P k D hD f := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O₀).2 ⟨y2, hEq⟩
  refine ⟨hmemb, fun O hO hdom => ?_⟩
  have hreg := isRegularLocalRing_of_mem_principalizedResolutionLocalRings R hR P k D hD f hf hP O hO
  obtain ⟨V, hVk, hV⟩ := Curves.GaloisCharts.exists_valuationSubring_dominates O hreg.toIsLocalRing
  exact eq_of_mem_principalizedResolutionLocalRings_of_dominates R hR P k D hD f hf hP V hVk O hO O₀ hmemb hV (Curves.GaloisCharts.ringDominates_trans_sets hdom hV)

end

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem resolvedLocalRingsIsoOffDivisor : ResolvedLocalRingsIsoOffDivisor.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD _ _ f hf _ Pr hPr hfP hsm O₀ hO₀
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact locSet_mem_principalizedResolutionLocalRings_of_smooth_off_divisor R hR.1 P k D hD f hf hP Pr hPr hfP hsm O₀ hO₀

end Foliation.AllRanks.Global.Assembly
