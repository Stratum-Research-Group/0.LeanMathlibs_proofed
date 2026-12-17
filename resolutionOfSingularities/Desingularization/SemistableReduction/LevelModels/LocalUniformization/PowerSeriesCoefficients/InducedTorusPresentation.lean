import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedPresentationExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem inducesPresentation_inclusion_and_mapsCoeffsInto (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (p : LocalPresentation vk K) (p' : LocalPresentation vk K') (A : Subalgebra vk.integer K)
    (h : A ≤ ξ) : InducesPresentation ξ ρ p p' → MapsCoeffsInto p.τ A → p.T ∈ A →
    InducesPresentation A (ρ.comp (Subalgebra.inclusion h)) p p' ∧ MapsCoeffsInto p'.τ (residueImage ρ A) := by
  intro hind hkA hTA
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨hε, ⟨hT, hT'⟩, hI⟩ := hind
  have hkA' : MapsCoeffsInto τ A := hkA
  constructor
  · rw [inducesPresentation_mk_iff]
    refine ⟨hε, ⟨hTA, hT'⟩, fun f d => ?_⟩
    obtain ⟨_, e⟩ := hI (Subalgebra.inclusion h f) d
    exact ⟨hkA' f f.2 d, e⟩
  · intro y hy d
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    obtain ⟨hf, e⟩ := hI x d
    show coeff d (τ' (ρ x)) ∈ residueImage ρ A
    rw [e]
    exact Subalgebra.mem_map.mpr ⟨⟨_, hf⟩, hkA' x hx d, rfl⟩

theorem hasCoeffsIn_residueImageSet_of_inducesPresentation (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (p : LocalPresentation vk K) (p' : LocalPresentation vk K') (S : Set K) (f : ξ) :
    InducesPresentation ξ ρ p p' → HasCoeffsIn S (p.τ f) → HasCoeffsIn (residueImageSet ρ S) (p'.τ (ρ f)) := by
  intro hind hS
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨-, -, hI⟩ := hind
  intro d
  obtain ⟨hf, e⟩ := hI f d
  show coeff d (τ' (ρ f)) ∈ residueImageSet ρ S
  rw [e]
  exact ⟨⟨_, hf⟩, hS d, rfl⟩

theorem isTorusPresentation_of_inducesPresentation (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') {j : ℕ} (G : TorusGrading vk K j) (G' : TorusGrading vk K' j)
    (p : LocalPresentation vk K) (p' : LocalPresentation vk K') (hpc : ∀ l x, x ∈ G'.pc l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x) :
    InducesPresentation ξ ρ p p' → IsTorusPresentation G p → IsTorusPresentation G' p' := by
  intro hind htor
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨hε, ⟨hT, hT'⟩, hI⟩ := hind
  obtain ⟨hT1, hε1, hj, hrel⟩ := htor
  refine ⟨?_, fun i => (hε i).trans (hε1 i), hj, ?_⟩
  · show T' = 1
    rw [hT']
    have h1 : (⟨T, hT⟩ : ξ) = 1 := Subtype.ext hT1
    rw [h1, map_one]
  · intro l x hx
    obtain ⟨f, hf, rfl⟩ := (hpc l x).1 hx
    obtain ⟨Gf, hG1, hG2⟩ := hI.exists_mvPowerSeries_map_eq f
    have hξ : Gf * ∏ i : Fin N', (1 + X i) ^ (-l (Fin.cast hj i)).toNat =
        C f * ∏ i : Fin N', (1 + X i) ^ (l (Fin.cast hj i)).toNat :=
      map_val_injective ξ _ (by
        simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, hG1]
        exact hrel l f hf)
    have h2 := congrArg (map ρ.toRingHom) hξ
    simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, hG2] at h2
    exact h2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
