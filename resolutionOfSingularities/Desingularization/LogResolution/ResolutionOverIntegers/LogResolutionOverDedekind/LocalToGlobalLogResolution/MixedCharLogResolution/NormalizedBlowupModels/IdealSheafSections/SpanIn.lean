import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalVarietyOfIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
universe u
namespace LocalGenerators

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {X : Set K} {z : K} (hz : z ∈ X) : z ∈ spanIn R X :=
  Submodule.subset_span hz

theorem mul_mem_spanIn {R : Subalgebra k K} {X : Set K} {r z : K} (hr : r ∈ R) (hz : z ∈ spanIn R X) :
    r * z ∈ spanIn R X :=
  Submodule.smul_mem (Submodule.span R X) (⟨r, hr⟩ : R) hz

theorem add_mem_spanIn {R : Subalgebra k K} {X : Set K} {y z : K} (hy : y ∈ spanIn R X)
    (hz : z ∈ spanIn R X) : y + z ∈ spanIn R X :=
  Submodule.add_mem (Submodule.span R X) hy hz

theorem zero_mem_spanIn {R : Subalgebra k K} {X : Set K} : (0 : K) ∈ spanIn R X :=
  Submodule.zero_mem (Submodule.span R X)

theorem spanIn_subset_of_subset {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ spanIn R Y) : spanIn R X ⊆ spanIn R Y :=
  Submodule.span_le.2 h

theorem spanIn_mono_subalgebra {B R : Subalgebra k K} {X : Set K} (h : B ≤ R) : spanIn B X ⊆ spanIn R X := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact mem_spanIn_of_mem hx
  | zero => exact zero_mem_spanIn
  | add x y _ _ hx hy => exact add_mem_spanIn hx hy
  | smul r x _ hx => exact mul_mem_spanIn (h r.2) hx
end

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_affineOpens_mem_le {U : S.Opens} {x : S} (hx : x ∈ U) : ∃ W : S.affineOpens, x ∈ (W : S.Opens) ∧ (W : S.Opens) ≤ U := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  exact ⟨⟨W, hW⟩, hxW, hWU⟩

theorem ideal_ne_bot_of_genericPoint_mem (I : S.IdealSheafData) (hI : I ≠ ⊥) (V : S.affineOpens) (hV : genericPoint S ∈ (V : S.Opens)) :
    I.ideal V ≠ ⊥ := by
  intro h0
  apply hI
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  change I.ideal U = ⊥
  by_cases hU : genericPoint S ∈ (U : S.Opens)
  · obtain ⟨W, hW, hWle⟩ := exists_affineOpens_mem_le (U := (U : S.Opens) ⊓ (V : S.Opens)) ⟨hU, hV⟩
    have hWU : W ≤ U := fun z hz => (hWle hz).1
    have hWV : W ≤ V := fun z hz => (hWle hz).2
    have hW0 : I.ideal W = ⊥ := by rw [← I.map_ideal hWV, h0, Ideal.map_bot]
    rw [eq_bot_iff]
    intro a ha
    have hWU' : (W : S.Opens) ≤ (U : S.Opens) := hWU
    have h1 : (S.presheaf.map (homOfLE hWU').op).hom a = 0 := by
      have := I.ideal_le_comap_ideal hWU ha
      rw [Ideal.mem_comap, hW0, Ideal.mem_bot] at this
      exact this
    have h2 : (S.presheaf.germ (U : S.Opens) (genericPoint S) hU).hom a = 0 := by
      have := congrArg (S.presheaf.germ (W : S.Opens) (genericPoint S) hW).hom h1
      rw [map_zero] at this
      erw [TopCat.Presheaf.germ_res_apply] at this
      exact this
    rw [Ideal.mem_bot]
    exact germ_injective_of_isIntegral S _ hU (h2.trans (map_zero _).symm)
  · have hUV : U ≤ V := by
      intro z hz
      exact absurd (genericPoint_mem (U := (U : S.Opens)) hz) hU
    rw [← I.map_ideal hUV, h0, Ideal.map_bot]

theorem stalkToField_germ_mem_spanIn (I : S.IdealSheafData) (U V : S.affineOpens) (y : S) (hyU : y ∈ (U : S.Opens))
    (hyV : y ∈ (V : S.Opens)) (a : Γ(S, U)) (ha : a ∈ I.ideal U) :
    stalkToField M y ((S.presheaf.germ (U : S.Opens) y hyU).hom a) ∈
      spanIn (M.point y) (sectionsToField M V (genericPoint_mem hyV) '' (I.ideal V : Set Γ(S, (V : S.Opens)))) := by
  obtain ⟨W, hW, hWle⟩ := exists_affineOpens_mem_le (U := (U : S.Opens) ⊓ (V : S.Opens)) ⟨hyU, hyV⟩
  have hWU : W ≤ U := fun z hz => (hWle hz).1
  have hWV : W ≤ V := fun z hz => (hWle hz).2
  have hWU' : (W : S.Opens) ≤ (U : S.Opens) := hWU
  have h1 : (S.presheaf.map (homOfLE hWU').op).hom a ∈ I.ideal W := I.ideal_le_comap_ideal hWU ha
  rw [← I.map_ideal hWV] at h1
  have e : (S.presheaf.germ (U : S.Opens) y hyU).hom a =
      (S.presheaf.germ (W : S.Opens) y hW).hom ((S.presheaf.map (homOfLE hWU').op).hom a) := by
    erw [TopCat.Presheaf.germ_res_apply]
  rw [e]
  generalize (S.presheaf.map (homOfLE hWU').op).hom a = b at h1
  rw [Ideal.map, Ideal.span] at h1
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    have e2 : (S.presheaf.germ (W : S.Opens) y hW).hom ((S.presheaf.map (homOfLE hWV).op).hom c) =
        (S.presheaf.germ (V : S.Opens) y hyV).hom c := by
      erw [TopCat.Presheaf.germ_res_apply]
    rw [e2, stalkToField_germ]
    exact mem_spanIn_of_mem ⟨c, hc, rfl⟩
  | zero => rw [map_zero, map_zero]; exact zero_mem_spanIn
  | add x z _ _ hx hz => rw [map_add, map_add]; exact add_mem_spanIn hx hz
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul]
    exact mul_mem_spanIn ((mem_point_iff M).2 ⟨_, rfl⟩) hx
end LocalGenerators
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.CoherentIdealSheaf
