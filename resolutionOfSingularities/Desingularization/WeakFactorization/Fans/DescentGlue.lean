import Desingularization.WeakFactorization.Fans.DependentRelations
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

theorem descent_glue : DescentFromSteps := by
  unfold DescentFromSteps FanInvariantDescent
  intro hmono hlat hcen hex hconv hcirc hcod hmid m S hc hS
  have hS0 := hS
  obtain ⟨σ, hσ, -⟩ := hS
  obtain ⟨η₁, hη₁, -⟩ := exists_maximal_cone_superset hσ
  obtain ⟨η, hη, he⟩ := exists_cone_profile_eq_max ⟨η₁, hη₁⟩
  have key : ∀ S₁ : SimplicialFan (m + 1), StarSubdivisionChain S S₁ → HasStronglyConvexProjection S₁ →
      fanInvariantWithCount S₁ ≤ fanInvariantWithCount S →
      (∃ η' ∈ maximalCones S₁, coneInvariant η' = fanInvariant S₁ ∧ ∃ γ ∈ maximalIndependentSubsets η',
        projectionMultiplicity γ = maxSubsetMultiplicity η' ∧ (¬ ProjectionIndependent η' → IsCodefinite η' γ)) →
      ∃ S', StarSubdivisionChain S S' ∧ HasStronglyConvexProjection S' ∧
        fanInvariantWithCount S' < fanInvariantWithCount S := by
    rintro S₁ hch₁ hc₁ hle₁ ⟨η', hη', he', γ, hγ, hγm, hγc⟩
    rcases lt_or_eq_of_le hle₁ with hlt | heq
    · exact ⟨S₁, hch₁, hc₁, hlt⟩
    have hfe : fanInvariant S₁ = fanInvariant S :=
      le_antisymm (maxProfile_le_of_fanProfile_le heq.le) (maxProfile_le_of_fanProfile_le heq.ge)
    have h1 : 1 < projectionMultiplicity γ := by
      rw [hγm]; exact one_lt_maxWeight hS0 (he'.trans hfe)
    have hγi : ProjectionIndependent γ := projectionIndependent_of_projMultiplicity_pos (by omega)
    have hγη : γ ⊆ η' := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ).1
    obtain ⟨τ, hτγ, hτne, q, hq⟩ := hlat m γ hγi h1
    have hτi : ProjectionIndependent τ := hγi.mono hτγ
    have hη'c : η' ∈ S₁.cones := (mem_maximalCones_iff.mp hη').1
    have hτη : τ ⊆ η' := hτγ.trans hγη
    have hprim : ∀ u ∈ τ, IsPrimitive u := fun u hu => S₁.isPrimitive η' hη'c u (hτη hu)
    obtain ⟨v, hv⟩ := hcen m τ q hτne hτi hprim hq
    obtain ⟨S₂, hch₂, hc₂, hle₂, hη'₂, hcod₂⟩ :=
      hcod m S₁ τ η' hc₁ hη' hτη hτi (fun h => (hγc h).of_subset_right hτγ)
    have hη'c₂ : η' ∈ S₂.cones := (mem_maximalCones_iff.mp hη'₂).1
    have hτc₂ : τ ∈ S₂.cones := S₂.subset_mem η' hη'c₂ τ hτη
    obtain ⟨S₃, hS₃⟩ := hex (m + 1) S₂ τ v hτc₂ hτne hv.1 hv.2.1
    have hstar : IsStarSubdivision S₃ S₂ τ v := ⟨hτc₂, hτne, hv.1, hv.2.1, hS₃⟩
    obtain ⟨-, hstrict⟩ := hmid m S₂ S₃ τ q v hc₂ hτc₂ hτne hτi hcod₂ hq hv hstar
    have he₂ : coneInvariant η' = fanInvariant S₂ := coneProfile_eq_maxProfile_of_le hη'₂ he' hle₂
    have hlt₃ := hstrict ⟨η', hη'₂, he₂, γ, hγ, hτγ, hγm⟩
    have hch₃ : StarSubdivisionChain S₂ S₃ :=
      StarSubdivisionChain.step τ v hstar (good_centre_of_parallel hτne hq) (StarSubdivisionChain.refl S₃)
    exact ⟨S₃, (hch₁.trans hch₂).trans hch₃, hconv m S₂ S₃ τ v hstar hc₂,
      lt_of_lt_of_le hlt₃ (hle₂.trans hle₁)⟩
  by_cases hbig : ∃ θ ⊆ η, IsProjectedCircuit θ ∧ 2 < θ.card
  · obtain ⟨θ, hθη, hθ, hθc⟩ := hbig
    obtain ⟨S₁, v, hst, hle, hor⟩ := hcirc m S η θ hc hη he hθη hθ hθc
    have hch : StarSubdivisionChain S S₁ :=
      StarSubdivisionChain.step θ v hst (fun h => hθ.1 h.1) (StarSubdivisionChain.refl S₁)
    have hc₁ := hconv m S S₁ θ v hst hc
    rcases hor with hlt | hgood
    · exact ⟨S₁, hch, hc₁, hlt⟩
    · exact key S₁ hch hc₁ hle hgood
  · push Not at hbig
    have hpos : 0 < maxSubsetMultiplicity η := by
      have := one_lt_maxWeight hS0 he; omega
    obtain ⟨γ, hγ, hγm⟩ := exists_maxIndependent_projMultiplicity_eq hmono hpos
    refine key S (StarSubdivisionChain.refl S) hc le_rfl ⟨η, hη, he, γ, hγ, hγm, fun hdep => ?_⟩
    obtain ⟨θ, hθη, hθ⟩ := exists_circuit_subset_of_not_independent hdep
    have hγη : γ ⊆ η := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ).1
    exact isCodefinite_of_small_dependent hc (mem_maximalCones_iff.mp hη).1 hθη hθ.1 (hbig θ hθη hθ) hγη
      (Finset.mem_filter.mp hγ).2.1

end Desingularization.WeakFactorization.Fans
