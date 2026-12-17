import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.NormalizedBlowupPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafSupport
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.StalkIdealOpenImmersion
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace FunctionFieldModels.PullbackIdeal

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem point_injective : Function.Injective M.point := LocalPoints.point_injective_of_valuationRingDominatesUniquePoint k (valuationRingDominatesUniquePoint k) M

theorem mem_point_iff {x : S} {z : K} : z ∈ M.point x ↔ ∃ t, stalkToField M x t = z := by
  rw [point_eq_stalkImage]; exact Iff.rfl

theorem image_span_eq_spanIn (x : S) (T : Set (S.presheaf.stalk x)) :
    stalkToField M x '' (Ideal.span T : Set (S.presheaf.stalk x)) = spanIn (M.point x) (stalkToField M x '' T) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Submodule.span (S.presheaf.stalk x) T := ht
    clear ht
    show stalkToField M x t ∈ Submodule.span (M.point x) (stalkToField M x '' T)
    induction ht' using Submodule.span_induction with
    | mem t h => exact Submodule.subset_span ⟨t, h, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul a t _ h =>
      rw [smul_eq_mul, map_mul]
      exact Submodule.smul_mem _ (⟨stalkToField M x a, (mem_point_iff M).2 ⟨a, rfl⟩⟩ : M.point x) h
  · intro z hz
    have hz' : z ∈ Submodule.span (M.point x) (stalkToField M x '' T) := hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem z h =>
      obtain ⟨t, ht, rfl⟩ := h
      exact ⟨t, Ideal.subset_span ht, rfl⟩
    | zero => exact ⟨0, Ideal.zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, hs, rfl⟩ := ha
      obtain ⟨t, ht, rfl⟩ := hb
      exact ⟨s + t, Ideal.add_mem _ hs ht, map_add _ _ _⟩
    | smul r z _ h =>
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨a, ha⟩ := (mem_point_iff M).1 r.2
      refine ⟨a * t, Ideal.mul_mem_left _ a ht, ?_⟩
      rw [map_mul, ha]; rfl

theorem stalkIdeal_eq_span_germ_image (I : S.IdealSheafData) (x : S) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I x = Ideal.span (⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
      (fun a => (S.presheaf.germ (U : S.Opens) x h).hom a) '' (I.ideal U : Set Γ(S, U))) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal
  simp only [Ideal.span, Submodule.span_iUnion]
  rfl

theorem idealOfSheaf_point (I : S.IdealSheafData) (x : S) :
    M.idealOfSheaf I (M.point x) = stalkToField M x '' (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.stalkIdeal I x : Set (S.presheaf.stalk x)) := by
  rw [stalkIdeal_eq_span_germ_image, image_span_eq_spanIn]
  simp only [Set.image_iUnion, Set.image_image]
  ext f
  constructor
  · rintro ⟨x', hx', hf⟩
    obtain rfl := point_injective M hx'
    exact hf
  · intro hf
    exact ⟨x, rfl, hf⟩

theorem eq_of_dominates_point_of_mem_spec (O : Subalgebra k K) (x y : S) (hO : O ∈ spec O) (hx : Dominates O (M.point x))
    (hy : Dominates O (M.point y)) : x = y :=
  dominatesUniquePoint_of_valuationRingDominatesUniquePoint k (valuationRingDominatesUniquePoint k) K S M O x y hO hx hy

theorem eventually_mem_point (x : S) (a : K) (ha : a ∈ M.point x) : ∀ᶠ y in nhds x, a ∈ M.point y := by
  obtain ⟨t, rfl⟩ := (mem_point_iff M).1 ha
  obtain ⟨U, hxU, b, rfl⟩ := S.presheaf.exists_germ_eq t
  filter_upwards [U.isOpen.mem_nhds hxU] with y hy
  refine (mem_point_iff M).2 ⟨(S.presheaf.germ U y hy).hom b, ?_⟩
  simp only [stalkToField, RingHom.comp_apply]
  rw [stalkToFunctionField_germ, stalkToFunctionField_germ]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro a ha
  exact Algebra.subset_adjoin (Or.inl ha)

end FunctionFieldModels.PullbackIdeal

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.PullbackIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

theorem isPrincipalAtIffStalkIdealIsPrincipal_of_specAxioms (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : IsPrincipalAtIffStalkIdealIsPrincipal k := by
  intro K _ _ S _ M I x
  unfold IsPrincipalAt
  rw [idealOfSheaf_point]
  constructor
  · rintro ⟨g, hg⟩
    have hgm : g ∈ spanIn (M.point x) {g} := Submodule.subset_span rfl
    rw [← hg] at hgm
    obtain ⟨t, -, rfl⟩ := hgm
    refine ⟨⟨t, ?_⟩⟩
    apply SetLike.coe_injective
    apply (stalkToField_injective M x).image_injective
    rw [hg]
    have := image_span_eq_spanIn M x {t}
    rw [Set.image_singleton] at this
    exact this.symm
  · rintro ⟨⟨t, ht⟩⟩
    refine ⟨stalkToField M x t, ?_⟩
    rw [ht]
    have := image_span_eq_spanIn M x {t}
    rw [Set.image_singleton] at this
    exact this

theorem idealOfSheafComapEqPullback_of_specAxioms (k : Type u) [CommRing k] [IsNoetherianRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : IdealOfSheafComapEqPullback k := by
  intro K _ _ S S' _ _ M M' f I hC hD w
  have hset : {g | ∃ R ∈ M.pointSpace, Dominates (M'.point w) R ∧ g ∈ M.idealOfSheaf I R} = M.idealOfSheaf I (M.point (f.base w)) := by
    ext g
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, hy, hg⟩
      obtain rfl := eq_of_dominates_point_of_mem_spec M (M'.point w) y (f.base w) (pointIsLocal k K S' M' w) hy (hD w)
      exact hg
    · intro hg
      exact ⟨_, ⟨_, rfl⟩, hD w, hg⟩
  unfold pullback
  rw [hset, idealOfSheaf_point, idealOfSheaf_point, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkVanishingIdeal.stalkIdeal_comap, Ideal.map, image_span_eq_spanIn, Set.image_image]
  congr 1
  apply Set.image_congr
  intro a _
  exact hC w a

theorem isOpenPreimageOfOpenSubspace_of_specAxioms (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : IsOpenPreimageOfOpenSubspace k := by
  intro K _ _ S _ M V hV
  obtain ⟨hVW, hV⟩ := hV
  rw [isOpen_iff_eventually]
  intro x hx
  obtain ⟨A, hA, hxA, hAV⟩ := hV _ hx
  obtain ⟨s, hs⟩ := hA.1
  have hAx : A ≤ M.point x := le_of_mem_spec hxA
  have hev : ∀ᶠ y in nhds x, ∀ a ∈ s, a ∈ M.point y := by
    rw [Finset.eventually_all]
    intro a ha
    exact eventually_mem_point M x a (hAx (hs ▸ Algebra.subset_adjoin ha))
  filter_upwards [hev] with y hy
  have hAy : A ≤ M.point y := by
    rw [← hs]
    exact Algebra.adjoin_le hy
  have hloc : IsLocalSubalgebra (M.point y) := hB.loc_iff.2 (LocalPoints.instIsLocalRingPoint M y)
  obtain ⟨R, ⟨hRA, hRd⟩, -⟩ := hB.centre hloc hAy
  obtain ⟨z, rfl⟩ := hVW (hAV hRA)
  obtain rfl := eq_of_dominates_point_of_mem_spec M (M.point y) z y (pointIsLocal k K S M y) hRd (LocalPoints.dominates_refl _)
  exact hAV hRA

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
