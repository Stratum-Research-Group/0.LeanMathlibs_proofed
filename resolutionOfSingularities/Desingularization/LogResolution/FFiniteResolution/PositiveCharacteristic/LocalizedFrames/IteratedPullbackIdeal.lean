import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RestrictionCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isLocalSubalgebra_of_mem (L : CommutativeAlgebraHypotheses k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX hR
  exact (L.base.spec_iff.1 hA).1

theorem eq_of_dominates_map (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R R₁ : Subalgebra k K}
    (hR : R ∈ X) (hR₁ : R₁ ∈ X) {S : Subalgebra k K'} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (h₁ : Dominates S (R.map i))
    (h₂ : Dominates S (R₁.map i)) : R = R₁ :=
  L.var.dom_eq hX hR hR₁ (isLocalSubalgebra_comap i hS) (dominates_comap_of_dominates_map i h₁) (dominates_comap_of_dominates_map i h₂)

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn S (spanIn R A) = spanIn S A :=
  congrArg (fun M : Submodule S K => (M : Set K)) (span_span_of_le h A)

theorem pullbackIdeal_apply_eq_spanIn_image (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    {S : Subalgebra k K'} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (h : Dominates S (R.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J S = spanIn S (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R₁, hR₁, hd, f, hf, rfl⟩
    rw [eq_of_dominates_map L i hX hR₁ hR hS hd h] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem pullback_pullbackIdeal_eq_spanIn_image (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'} (hX : IsNormalSeparatedVariety X)
    (hX' : IsNormalSeparatedVariety X') {R : Subalgebra k K} (hR : R ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ X')
    (hR'd : Dominates R' (R.map i)) {S : Subalgebra k K'} (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R') (J : IdealSheaf k K) :
    pullback X' (pullbackIdeal i X J) S = spanIn S (i '' J R) := by
  rw [L.idls.pull_at hX' hR' hS hSR', pullbackIdeal_apply_eq_spanIn_image L i hX hR (isLocalSubalgebra_of_mem L hX' hR') hR'd, spanIn_spanIn_of_le hSR'.1]

theorem map_mem_spanIn_image {x : Subalgebra k K} {S : Subalgebra k K'} (i : K →ₐ[k] K') (hxS : ∀ r ∈ x, i r ∈ S)
    {A : Set K} {f : K} (hf : f ∈ spanIn x A) : i f ∈ spanIn S (i '' A) := by
  have hf' : f ∈ Submodule.span x A := hf
  clear hf
  show i f ∈ Submodule.span S (i '' A)
  induction hf' using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    show i ((r : K) * a) ∈ _
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨i r, hxS r r.2⟩ : S) ha

theorem spanIn_eq_singleton_of_subset {S : Subalgebra k K} {A : Set K} {g : K} (h1 : A ⊆ spanIn S {g}) (h2 : g ∈ spanIn S A) :
    spanIn S A = spanIn S {g} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 h1
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h2)

theorem pullback_pullbackIdeal_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {X' : BirationalSpace k K'} (hX : IsNormalSeparatedVariety X)
    (hX' : IsNormalSeparatedVariety X') {J : IdealSheaf k K} {x R : Subalgebra k K} {g : K} (hR : R ∈ X) (hx : BirationalSubalgebras.IsLocalSubalgebra x)
    (hxR : Dominates x R) (hg : pullback X J x = spanIn x {g}) {S R' : Subalgebra k K'} {R₁ : Subalgebra k K}
    (hR₁ : R₁ ∈ X) (hR' : R' ∈ X') (hR'd : Dominates R' (R₁.map i)) (hS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR' : Dominates S R')
    (hSx : Dominates S (x.map i)) : pullback X' (pullbackIdeal i X J) S = spanIn S {i g} := by
  have e : R₁ = R := eq_of_dominates_map L i hX hR₁ hR hS (dominates_trans hSR' hR'd) (dominates_trans hSx (dominates_map i hxR))
  subst e
  rw [pullback_pullbackIdeal_eq_spanIn_image L i hX hX' hR₁ hR' hR'd hS hSR']
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hJ : pullback X J x = spanIn x (J R₁) := L.idls.pull_at hX hR₁ hx hxR
  apply spanIn_eq_singleton_of_subset
  · rintro _ ⟨f, hf, rfl⟩
    have : f ∈ spanIn x {g} := by rw [← hg, hJ]; exact Submodule.subset_span hf
    have := map_mem_spanIn_image i hxS this
    simpa using this
  · have : g ∈ spanIn x (J R₁) := by rw [← hJ, hg]; exact Submodule.subset_span rfl
    exact map_mem_spanIn_image i hxS this
end

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
