import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullExponentUpperSet
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def minimalMonomials (R : Subalgebra k K) {r : ℕ} (x : Fin r → K) (SI : Set K) : Set K :=
  {y | ∃ g ∈ SI, g ≠ 0 ∧ ∃ a ∈ minimalElements (exponentUpperSet R x g), y = monomial x a}

section
variable (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hm0 : MonomialIdealIntersectColonPrime k) (hm1 : MonomialExpansionMinimalExponents k) [FaithfulSMul k K]
  {j : ℕ} (F : EquivariantBoundaryVariety k K j) {W V : PointSpace k K} {I : IdealSheaf k K}
  (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hsnc : ∀ R ∈ V, IsSncAt (pullback F.X F.π) R) (hIV : IsCoherentIdeal V I)
include hB hV hI hM hm0 hm1 hW hVW hsnc hIV

theorem monomialHull_eq_spanIn_minimalMonomials {R : Subalgebra k K} (hR : R ∈ V) (C : LogCoordinates R (pullback F.X F.π R)) (hs : IsPositiveOrthant C)
    {A₀ A' : Subalgebra k K} (hA₀V : spec A₀ ⊆ V) (hA'₀ : spec A' ⊆ spec A₀) (hRA' : R ∈ spec A')
    {SI Sπ : Set K} (hSIA : SI ⊆ A₀) (hSI : ∀ R'' ∈ spec A₀, I R'' = spanIn R'' SI)
    (hSπ : ∀ R'' ∈ spec A₀, pullback F.X F.π R'' = spanIn R'' Sπ)
    (g1 : ∀ i, C.boundaryEquation i ∈ A') (g2 : ∀ g ∈ SI, g ∈ spanIn A' (minimalMonomials R C.boundaryEquation SI))
    (g3 : ∀ i, ∀ s ∈ Sπ, ∃ n : ℕ, s ^ n ∈ spanIn A' {C.boundaryEquation i})
    (n₀ : Fin C.r → ℕ) (g4 : monomial C.boundaryEquation n₀ ∈ spanIn A' Sπ)
    (g5 : ∀ S : Set (Fin C.r), ∀ a ∈ A', a ∈ boundaryStratumIdeal R C.boundaryEquation S → a ∈ spanIn A' (C.boundaryEquation '' S)) :
    ∀ R'' ∈ spec A', monomialHull (pullback F.X F.π) I R'' = spanIn R'' (minimalMonomials R C.boundaryEquation SI) := by
  intro R'' hR''
  have hR''₀ := hA'₀ hR''
  have hR''V := hA₀V hR''₀
  have hA'R'' : A' ≤ R'' := le_of_mem_spec hR''
  obtain ⟨C'', hs''⟩ := hsnc R'' hR''V
  have hxR'' : ∀ i, C.boundaryEquation i ∈ R'' := fun i => hA'R'' (g1 i)
  have hxMono : ∀ i, C.boundaryEquation i ∈ boundaryMonoid (pullback F.X F.π) R'' := by
    intro i
    refine ⟨hxR'' i, boundaryEquation_ne_zero C i, ?_⟩
    rw [hSπ R'' hR''₀]
    refine spanIn_subset_radicalIn fun s hs => ?_
    have hsR : s ∈ R'' := pullback_boundaryIdeal_subset F R'' (by rw [hSπ R'' hR''₀]; exact subset_spanIn R'' _ hs)
    obtain ⟨n, hn⟩ := g3 i s hs
    exact ⟨hsR, n, spanIn_subset_of_le hA'R'' _ hn⟩
  have hTMono : minimalMonomials R C.boundaryEquation SI ⊆ boundaryMonoid (pullback F.X F.π) R'' := by
    rintro _ ⟨g, -, -, a, -, rfl⟩
    exact monomial_mem_boundaryMonoid_of_forall_mem (pullback_boundaryIdeal_subset F R'') hxMono a
  have hmR'' := isMonomialIdealAt_monomialHull F hm1 hVW hsnc hIV hR''V
  apply subset_antisymm
  · have hNmono : spanIn R'' (minimalMonomials R C.boundaryEquation SI) =
        spanIn R'' (spanIn R'' (minimalMonomials R C.boundaryEquation SI) ∩ boundaryMonoid (pullback F.X F.π) R'') :=
      subset_antisymm (spanIn_mono fun y hy => ⟨subset_spanIn _ _ hy, hTMono hy⟩) (spanIn_subset_of_subset_spanIn fun y hy => hy.1)
    have hIsub : I R'' ⊆ spanIn R'' (minimalMonomials R C.boundaryEquation SI) := by
      rw [hSI R'' hR''₀]
      exact spanIn_subset_of_subset_spanIn fun g hg => spanIn_subset_of_le hA'R'' _ (g2 g hg)
    rw [monomialHull_eq_monomialHullInChart F hm1 hVW hIV hR''V C'' hs'']
    exact monomialHullInChart_subset_of_subset C'' hs'' hNmono hIsub
  · have e := hmR''.1
    unfold IsMonomialIdealAt at e
    rw [e]
    refine spanIn_mono fun y hy => ⟨?_, hTMono hy⟩
    obtain ⟨g, hg, hg0, a, ha, rfl⟩ := hy
    exact monomial_mem_monomialHull_of_mem_exponentUpperSet hB hV hI hM hm0 hm1 F hW hVW hsnc hIV hR C hs hA₀V hA'₀ hRA' hSIA hSI hSπ g1 n₀ g4 g5 hR''
      hg hg0 ha.1

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
