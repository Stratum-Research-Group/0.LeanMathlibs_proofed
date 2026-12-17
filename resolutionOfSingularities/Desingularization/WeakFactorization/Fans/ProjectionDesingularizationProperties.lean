import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

def InRelativeInterior {d : ℕ} (τ : Finset (Fin d → ℤ)) (v : Fin d → ℤ) : Prop :=
  ∃ c : (Fin d → ℤ) → ℚ, (∀ u ∈ τ, 0 < c u) ∧ toRatVec v = ∑ u ∈ τ, c u • toRatVec u

noncomputable def starCones {d : ℕ} (C : Finset (Finset (Fin d → ℤ))) (τ : Finset (Fin d → ℤ)) (v : Fin d → ℤ) :
    Finset (Finset (Fin d → ℤ)) :=
  C.filter (fun σ => ¬ τ ⊆ σ) ∪ (C.filter (fun ρ => ¬ τ ⊆ ρ ∧ ρ ∪ τ ∈ C)).image (insert v)

def IsStarSubdivision {d : ℕ} (S' S : SimplicialFan d) (τ : Finset (Fin d → ℤ)) (v : Fin d → ℤ) : Prop :=
  τ ∈ S.cones ∧ τ.Nonempty ∧ IsPrimitive v ∧ InRelativeInterior τ v ∧ S'.cones = starCones S.cones τ v

variable {m : ℕ}

def IsProjectionIrregular (τ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  ¬ (ProjectionIndependent τ ∧ ∃ b : Module.Basis (Fin m) ℤ (Fin m → ℤ), (projImage τ : Set (Fin m → ℤ)) ⊆ Set.range b)

inductive StarSubdivisionChain : SimplicialFan (m + 1) → SimplicialFan (m + 1) → Prop
  | refl (S : SimplicialFan (m + 1)) : StarSubdivisionChain S S
  | step {S S₁ S₂ : SimplicialFan (m + 1)} (τ : Finset (Fin (m + 1) → ℤ)) (v : Fin (m + 1) → ℤ) :
      IsStarSubdivision S₁ S τ v → IsProjectionIrregular τ → StarSubdivisionChain S₁ S₂ → StarSubdivisionChain S S₂

theorem StarSubdivisionChain.trans {A B C : SimplicialFan (m + 1)} (h : StarSubdivisionChain A B) (h' : StarSubdivisionChain B C) : StarSubdivisionChain A C := by
  induction h with
  | refl _ => exact h'
  | step τ v hs hi _ ih => exact StarSubdivisionChain.step τ v hs hi (ih h')

def HasStronglyConvexProjection (S : SimplicialFan (m + 1)) : Prop :=
  ∀ σ ∈ S.cones, ∀ x ∈ rationalCone σ, ∀ y ∈ rationalCone σ, projRat x = - projRat y → x = 0 ∧ y = 0

def StarSubdivisionExists : Prop := ∀ (d : ℕ) (S : SimplicialFan d) (τ : Finset (Fin d → ℤ)) (v : Fin d → ℤ),
  τ ∈ S.cones → τ.Nonempty → IsPrimitive v → InRelativeInterior τ v → ∃ S' : SimplicialFan d, S'.cones = starCones S.cones τ v

def StarSubdivisionSupport : Prop := ∀ (d : ℕ) (S S' : SimplicialFan d) (τ : Finset (Fin d → ℤ)) (v : Fin d → ℤ),
  IsStarSubdivision S' S τ v → S'.support = S.support

def StarSubdivisionPreservesConvexProjection : Prop := ∀ (m : ℕ) (S S' : SimplicialFan (m + 1)) (τ : Finset (Fin (m + 1) → ℤ)) (v : Fin (m + 1) → ℤ),
  IsStarSubdivision S' S τ v → HasStronglyConvexProjection S → HasStronglyConvexProjection S'

def StarSubdivisionPreservesCobordism : Prop := ∀ (m : ℕ) (Δ Δ' : RegularFan m) (S S' : SimplicialFan (m + 1)) (τ : Finset (Fin (m + 1) → ℤ))
  (v : Fin (m + 1) → ℤ), IsStarSubdivision S' S τ v → IsProjectionIrregular τ → IsToricCobordism S Δ Δ' → IsToricCobordism S' Δ Δ'

def StarSubdivisionPreservesProjectiveCobordism : Prop := ∀ (m : ℕ) (Δ₀ : RegularFan m) (S S' : SimplicialFan (m + 1)) (τ : Finset (Fin (m + 1) → ℤ))
  (v : Fin (m + 1) → ℤ) (F : (Fin (m + 1) → ℚ) → ℚ), IsStarSubdivision S' S τ v → IsProjectiveToricCobordism S Δ₀ F →
  ∃ F' : (Fin (m + 1) → ℚ) → ℚ, IsProjectiveToricCobordism S' Δ₀ F'

def StarChainToProjectionNonsingular : Prop := ∀ (m : ℕ) (S : SimplicialFan (m + 1)), HasStronglyConvexProjection S → ∃ S', StarSubdivisionChain S S' ∧ ProjectionNonsingular S'

theorem hasProjectionDesingularization_of (h1 : StarSubdivisionPreservesCobordism) (h2 : StarSubdivisionPreservesProjectiveCobordism) (h3 : StarChainToProjectionNonsingular) : HasProjectionDesingularization := by
  intro m Δ₀ Δ Δ' S F hc hp
  obtain ⟨S', hch, hn⟩ := h3 m S hc.eq_zero_of_projRat_eq_neg
  suffices H : ∀ {A B : SimplicialFan (m + 1)}, StarSubdivisionChain A B → ∀ G : (Fin (m + 1) → ℚ) → ℚ,
      IsToricCobordism A Δ Δ' → IsProjectiveToricCobordism A Δ₀ G →
      ∃ G' : (Fin (m + 1) → ℚ) → ℚ, IsToricCobordism B Δ Δ' ∧ IsProjectiveToricCobordism B Δ₀ G' by
    obtain ⟨F', hc', hp'⟩ := H hch F hc hp
    exact ⟨S', F', hc', hp', hn⟩
  intro A B hAB
  induction hAB with
  | refl _ => intro G hc hp; exact ⟨G, hc, hp⟩
  | step τ v hs hi _ ih =>
    intro G hc hp
    obtain ⟨G', hp'⟩ := h2 _ _ _ _ _ _ G hs hp
    exact ih G' (h1 _ _ _ _ _ _ _ hs hi hc) hp'

def saturation {k : ℕ} (s : Finset (Fin k → ℤ)) : AddSubgroup (Fin k → ℤ) :=
  (Submodule.span ℚ (toRatVec '' (s : Set (Fin k → ℤ)))).toAddSubgroup.comap ((Int.castAddHom ℚ).compLeft (Fin k))

noncomputable def projectionMultiplicity (σ : Finset (Fin (m + 1) → ℤ)) : ℕ :=
  if ProjectionIndependent σ then (AddSubgroup.closure (projImage σ : Set (Fin m → ℤ))).relIndex (saturation (projImage σ)) else 0

def IsProjectedCircuit (θ : Finset (Fin (m + 1) → ℤ)) : Prop := ¬ ProjectionIndependent θ ∧ ∀ θ' ⊂ θ, ProjectionIndependent θ'

noncomputable def maximalCones (S : SimplicialFan (m + 1)) : Finset (Finset (Fin (m + 1) → ℤ)) :=
  S.cones.filter (fun η => ∀ η' ∈ S.cones, η ⊆ η' → η' = η)

noncomputable def maxSubsetMultiplicity (η : Finset (Fin (m + 1) → ℤ)) : ℕ := η.powerset.sup projectionMultiplicity

noncomputable def maximalIndependentSubsets (η : Finset (Fin (m + 1) → ℤ)) : Finset (Finset (Fin (m + 1) → ℤ)) :=
  η.powerset.filter (fun γ => ProjectionIndependent γ ∧ ∀ γ' ∈ η.powerset, γ ⊂ γ' → ¬ ProjectionIndependent γ')

noncomputable def maxMultiplicityCount (η : Finset (Fin (m + 1) → ℤ)) : ℕ := ((maximalIndependentSubsets η).filter (fun γ => projectionMultiplicity γ = maxSubsetMultiplicity η)).card

noncomputable def maxCircuitCard (η : Finset (Fin (m + 1) → ℤ)) : ℕ := (η.powerset.filter IsProjectedCircuit).sup Finset.card

noncomputable def coneInvariant (η : Finset (Fin (m + 1) → ℤ)) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  let b := if maxMultiplicityCount η ≤ 1 then 0 else 1
  let c := if b = 0 then 0 else maxCircuitCard η
  toLex (maxSubsetMultiplicity η, toLex (b, toLex (c, if c = 0 then 0 else maxMultiplicityCount η)))

noncomputable def fanInvariant (S : SimplicialFan (m + 1)) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  if h : ((maximalCones S).image coneInvariant).Nonempty then ((maximalCones S).image coneInvariant).max' h
  else toLex (0, toLex (0, toLex (0, 0)))

noncomputable def fanInvariantWithCount (S : SimplicialFan (m + 1)) : (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (fanInvariant S, ((maximalCones S).filter (fun η => coneInvariant η = fanInvariant S)).card)

def IsProjectedRelation (η : Finset (Fin (m + 1) → ℤ)) (r : (Fin (m + 1) → ℤ) → ℚ) : Prop :=
  (∃ u ∈ η, r u ≠ 0) ∧ ∑ u ∈ η, r u • toRatVec (primitivePart (projInt u)) = 0

def IsCodefinite (η τ : Finset (Fin (m + 1) → ℤ)) : Prop :=
  τ ⊆ η ∧ ProjectionIndependent τ ∧ ∀ r, IsProjectedRelation η r → ¬ ((∃ u ∈ τ, 0 < r u) ∧ ∃ u ∈ τ, r u < 0)

def InOpenParallelogram (τ : Finset (Fin (m + 1) → ℤ)) (q : Fin m → ℤ) : Prop :=
  ∃ a : (Fin (m + 1) → ℤ) → ℚ, (∀ u ∈ τ, 0 < a u ∧ a u < 1) ∧ toRatVec q = ∑ u ∈ τ, a u • toRatVec (primitivePart (projInt u))

def IsParallelogramCentre (τ : Finset (Fin (m + 1) → ℤ)) (q : Fin m → ℤ) (v : Fin (m + 1) → ℤ) : Prop :=
  IsPrimitive v ∧ InRelativeInterior τ v ∧ ∃ t : ℚ, 0 < t ∧ projRat (toRatVec v) = t • toRatVec q

def MultiplicityOneIsRegular : Prop := ∀ (m : ℕ) (σ : Finset (Fin (m + 1) → ℤ)), ProjectionIndependent σ → projectionMultiplicity σ ≤ 1 →
  ∃ b : Module.Basis (Fin m) ℤ (Fin m → ℤ), (projImage σ : Set (Fin m → ℤ)) ⊆ Set.range b

def MultiplicityMonotone : Prop := ∀ (m : ℕ) (γ γ' : Finset (Fin (m + 1) → ℤ)), γ ⊆ γ' → ProjectionIndependent γ' → projectionMultiplicity γ ≤ projectionMultiplicity γ'

def LatticePointInParallelogram : Prop := ∀ (m : ℕ) (γ : Finset (Fin (m + 1) → ℤ)), ProjectionIndependent γ → 1 < projectionMultiplicity γ →
  ∃ τ ⊆ γ, τ.Nonempty ∧ ∃ q, InOpenParallelogram τ q

def ParallelogramCentreExists : Prop := ∀ (m : ℕ) (τ : Finset (Fin (m + 1) → ℤ)) (q : Fin m → ℤ), τ.Nonempty → ProjectionIndependent τ →
  (∀ u ∈ τ, IsPrimitive u) → InOpenParallelogram τ q → ∃ v, IsParallelogramCentre τ q v

def MidpointStep : Prop := ∀ (m : ℕ) (S S' : SimplicialFan (m + 1)) (τ : Finset (Fin (m + 1) → ℤ)) (q : Fin m → ℤ)
  (v : Fin (m + 1) → ℤ), HasStronglyConvexProjection S → τ ∈ S.cones → τ.Nonempty → ProjectionIndependent τ →
  (∀ η ∈ S.cones, τ ⊆ η → ¬ ProjectionIndependent η → IsCodefinite η τ) → InOpenParallelogram τ q → IsParallelogramCentre τ q v → IsStarSubdivision S' S τ v →
  fanInvariantWithCount S' ≤ fanInvariantWithCount S ∧
    ((∃ η ∈ maximalCones S, coneInvariant η = fanInvariant S ∧ ∃ γ ∈ maximalIndependentSubsets η, τ ⊆ γ ∧ projectionMultiplicity γ = maxSubsetMultiplicity η) → fanInvariantWithCount S' < fanInvariantWithCount S)

def CircuitStep : Prop := ∀ (m : ℕ) (S : SimplicialFan (m + 1)) (η θ : Finset (Fin (m + 1) → ℤ)), HasStronglyConvexProjection S →
  η ∈ maximalCones S → coneInvariant η = fanInvariant S → θ ⊆ η → IsProjectedCircuit θ → 2 < θ.card →
  ∃ (S' : SimplicialFan (m + 1)) (v : Fin (m + 1) → ℤ), IsStarSubdivision S' S θ v ∧ fanInvariantWithCount S' ≤ fanInvariantWithCount S ∧
    (fanInvariantWithCount S' < fanInvariantWithCount S ∨ ∃ η' ∈ maximalCones S', coneInvariant η' = fanInvariant S' ∧
      ∃ γ ∈ maximalIndependentSubsets η', projectionMultiplicity γ = maxSubsetMultiplicity η' ∧ (¬ ProjectionIndependent η' → IsCodefinite η' γ))

def CodefiniteStep : Prop := ∀ (m : ℕ) (S : SimplicialFan (m + 1)) (τ η₀ : Finset (Fin (m + 1) → ℤ)), HasStronglyConvexProjection S →
  η₀ ∈ maximalCones S → τ ⊆ η₀ → ProjectionIndependent τ → (¬ ProjectionIndependent η₀ → IsCodefinite η₀ τ) →
  ∃ S', StarSubdivisionChain S S' ∧ HasStronglyConvexProjection S' ∧ fanInvariantWithCount S' ≤ fanInvariantWithCount S ∧ η₀ ∈ maximalCones S' ∧
    ∀ η ∈ S'.cones, τ ⊆ η → ¬ ProjectionIndependent η → IsCodefinite η τ

def FanInvariantDescent : Prop := ∀ (m : ℕ) (S : SimplicialFan (m + 1)), HasStronglyConvexProjection S → (∃ σ ∈ S.cones, ProjectionIndependent σ ∧ 1 < projectionMultiplicity σ) →
  ∃ S', StarSubdivisionChain S S' ∧ HasStronglyConvexProjection S' ∧ fanInvariantWithCount S' < fanInvariantWithCount S

def DescentFromSteps : Prop := MultiplicityMonotone → LatticePointInParallelogram → ParallelogramCentreExists → StarSubdivisionExists → StarSubdivisionPreservesConvexProjection → CircuitStep → CodefiniteStep →
  MidpointStep → FanInvariantDescent

theorem starChainToProjectionNonsingular_of (h1 : MultiplicityOneIsRegular) (h2 : FanInvariantDescent) : StarChainToProjectionNonsingular := by
  intro k S
  suffices H : ∀ x, ∀ S : SimplicialFan (k + 1), fanInvariantWithCount S = x → HasStronglyConvexProjection S →
      ∃ S', StarSubdivisionChain S S' ∧ ProjectionNonsingular S' from fun hS => H _ S rfl hS
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro S hx hS
    by_cases hex : ∃ σ ∈ S.cones, ProjectionIndependent σ ∧ 1 < projectionMultiplicity σ
    · obtain ⟨S', hc, hS', hlt⟩ := h2 k S hS hex
      obtain ⟨S'', hc', hn⟩ := ih _ (hx ▸ hlt) S' rfl hS'
      exact ⟨S'', hc.trans hc', hn⟩
    · refine ⟨S, StarSubdivisionChain.refl S, ?_⟩
      intro σ hσ hind
      push Not at hex
      exact h1 k σ hind (hex σ hσ hind)

theorem hasProjectionDesingularization_of_steps (hc : StarSubdivisionPreservesCobordism) (hp : StarSubdivisionPreservesProjectiveCobordism) (h1 : MultiplicityOneIsRegular) (hg : DescentFromSteps) (h2 : MultiplicityMonotone)
    (h3 : LatticePointInParallelogram) (h4 : ParallelogramCentreExists) (h5 : StarSubdivisionExists) (h6 : StarSubdivisionPreservesConvexProjection) (h7 : CircuitStep) (h8 : CodefiniteStep)
    (h9 : MidpointStep) : HasProjectionDesingularization := by
  exact hasProjectionDesingularization_of hc hp
    (starChainToProjectionNonsingular_of h1 (hg h2 h3 h4 h5 h6 h7 h8 h9))

end Desingularization.WeakFactorization.Fans
