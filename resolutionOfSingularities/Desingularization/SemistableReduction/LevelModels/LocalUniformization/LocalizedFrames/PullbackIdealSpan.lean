import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.Dominance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isLocalSubalgebra_of_mem (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := L.var.pt hX hR
  exact (L.base.spec_iff.1 hA).1

theorem eq_of_dominates_map (L : AlgebraicLemmas vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R R₁ : Subalgebra vk.integer K}
    (hR : R ∈ X) (hR₁ : R₁ ∈ X) {S : Subalgebra vk.integer K'} (hS : CommutativeAlgebra.IsLocalSubalgebra S) (h₁ : Dominates S (R.map (i.restrictScalars vk.integer)))
    (h₂ : Dominates S (R₁.map (i.restrictScalars vk.integer))) : R = R₁ :=
  L.var.dom_eq hX hR hR₁ (isLocalSubalgebra_comap i hS) (dominates_comap i h₁) (dominates_comap i h₂)

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (A : Set K) : span S (span R A) = span S A :=
  congrArg (fun M : Submodule S K => (M : Set K)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_span_of_le h A)

theorem pullbackIdeal_apply_eq_span_image (L : AlgebraicLemmas vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X)
    {S : Subalgebra vk.integer K'} (hS : CommutativeAlgebra.IsLocalSubalgebra S) (h : Dominates S (R.map (i.restrictScalars vk.integer))) (J : IdealSheaf vk K) :
    pullbackIdeal i X J S = span S (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R₁, hR₁, hd, f, hf, rfl⟩
    rw [eq_of_dominates_map L i hX hR₁ hR hS hd h] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem pullback_pullbackIdeal_eq_span_image (L : AlgebraicLemmas vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} {X' : ModelSpace vk K'} (hX : IsSeparatedVariety X)
    (hX' : IsSeparatedVariety X') {R : Subalgebra vk.integer K} (hR : R ∈ X) {R' : Subalgebra vk.integer K'} (hR' : R' ∈ X')
    (hR'd : Dominates R' (R.map (i.restrictScalars vk.integer))) {S : Subalgebra vk.integer K'} (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hSR' : Dominates S R') (J : IdealSheaf vk K) :
    pullback X' (pullbackIdeal i X J) S = span S (i '' J R) := by
  rw [L.idls.pull_at hX' hR' hS hSR', pullbackIdeal_apply_eq_span_image L i hX hR (isLocalSubalgebra_of_mem L hX' hR') hR'd, span_span_of_le hSR'.1]

theorem map_mem_span_image {x : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (i : K →ₐ[k] K') (hxS : ∀ r ∈ x, i r ∈ S)
    {A : Set K} {f : K} (hf : f ∈ span x A) : i f ∈ span S (i '' A) := by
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

theorem span_eq_span_singleton {S : Subalgebra vk.integer K} {A : Set K} {g : K} (h1 : A ⊆ span S {g}) (h2 : g ∈ span S A) :
    span S A = span S {g} := by
  unfold span
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 h1
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h2)

theorem pullback_pullbackIdeal_eq_span_singleton (L : AlgebraicLemmas vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} {X' : ModelSpace vk K'} (hX : IsSeparatedVariety X)
    (hX' : IsSeparatedVariety X') {J : IdealSheaf vk K} {x R : Subalgebra vk.integer K} {g : K} (hR : R ∈ X) (hx : CommutativeAlgebra.IsLocalSubalgebra x)
    (hxR : Dominates x R) (hg : pullback X J x = span x {g}) {S R' : Subalgebra vk.integer K'} {R₁ : Subalgebra vk.integer K}
    (hR₁ : R₁ ∈ X) (hR' : R' ∈ X') (hR'd : Dominates R' (R₁.map (i.restrictScalars vk.integer))) (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hSR' : Dominates S R')
    (hSx : Dominates S (x.map (i.restrictScalars vk.integer))) : pullback X' (pullbackIdeal i X J) S = span S {i g} := by
  have e : R₁ = R := eq_of_dominates_map L i hX hR₁ hR hS (dominates_trans hSR' hR'd) (dominates_trans hSx (dominates_map i hxR))
  subst e
  rw [pullback_pullbackIdeal_eq_span_image L i hX hX' hR₁ hR' hR'd hS hSR']
  have hxS : ∀ r ∈ x, i r ∈ S := fun r hr => hSx.1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  have hJ : pullback X J x = span x (J R₁) := L.idls.pull_at hX hR₁ hx hxR
  apply span_eq_span_singleton
  · rintro _ ⟨f, hf, rfl⟩
    have : f ∈ span x {g} := by rw [← hg, hJ]; exact Submodule.subset_span hf
    have := map_mem_span_image i hxS this
    simpa using this
  · have : g ∈ span x (J R₁) := by rw [← hJ, hg]; exact Submodule.subset_span rfl
    exact map_mem_span_image i hxS this
end

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
