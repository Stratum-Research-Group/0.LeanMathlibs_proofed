import Desingularization.SemistableReduction.SeriesFamilies.InducedGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem induces_restrict_and_preservesCoeffs_residueImage (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') (A : Subalgebra k K)
    (h : A ≤ ξ) : Induces ξ ρ p p' → PreservesCoeffs p.τ A → p.T ∈ A →
    Induces A (ρ.comp (Subalgebra.inclusion h)) p p' ∧ PreservesCoeffs p'.τ (residueImage ρ A) := by
  intro hind hkA hTA
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [induces_mk_iff] at hind
  obtain ⟨hε, ⟨hT, hT'⟩, hI⟩ := hind
  have hkA' : PreservesCoeffs τ A := hkA
  refine ⟨?_, ?_⟩
  · rw [induces_mk_iff]
    refine ⟨hε, ⟨hTA, hT'⟩, fun f d => ?_⟩
    obtain ⟨_, e⟩ := hI (Subalgebra.inclusion h f) d
    exact ⟨hkA' f f.2 d, e⟩
  · intro y hy d
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    obtain ⟨hf, e⟩ := hI x d
    show coeff d (τ' (ρ x)) ∈ residueImage ρ A
    rw [e]
    exact Subalgebra.mem_map.mpr ⟨⟨_, hf⟩, hkA' x hx d, rfl⟩

theorem hasCoeffsIn_residueImageSet_of_induces (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') (S : Set K) (f : ξ) :
    Induces ξ ρ p p' → HasCoeffsIn S (p.τ f) → HasCoeffsIn (residueImageSet ρ S) (p'.τ (ρ f)) := by
  intro hind hS
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [induces_mk_iff] at hind
  obtain ⟨-, -, hI⟩ := hind
  intro d
  obtain ⟨hf, e⟩ := hI f d
  show coeff d (τ' (ρ f)) ∈ residueImageSet ρ S
  rw [e]
  exact ⟨⟨_, hf⟩, hS d, rfl⟩

theorem isTorusPresentation_of_induces (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (G' : Desingularization.LogRegularModels.TorusGrading k K' j)
    (p : LocalPresentation k K) (p' : LocalPresentation k K') (hpc : ∀ l x, x ∈ G'.pc l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x) :
    Induces ξ ρ p p' → IsTorusPresentation G p → IsTorusPresentation G' p' := by
  intro hind htor
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [induces_mk_iff] at hind
  obtain ⟨hε, ⟨hT, hT'⟩, hI⟩ := hind
  obtain ⟨hT1, hε1, hj, hrel⟩ := htor
  refine ⟨?_, fun i => (hε i).trans (hε1 i), hj, ?_⟩
  · show T' = 1
    rw [hT']
    have : (⟨T, hT⟩ : ξ) = 1 := Subtype.ext hT1
    rw [this, map_one]
  · intro l x hx
    obtain ⟨f, hf, rfl⟩ := (hpc l x).1 hx
    obtain ⟨Gf, hG1, hG2⟩ := hI.exists_map_val_eq_and_map_eq f
    have hξ : Gf * ∏ i : Fin N', (1 + X i) ^ (-l (Fin.cast hj i)).toNat =
        C f * ∏ i : Fin N', (1 + X i) ^ (l (Fin.cast hj i)).toNat :=
      map_val_injective ξ _ (by
        simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, hG1]
        exact hrel l f hf)
    have := congrArg (map ρ.toRingHom) hξ
    simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, hG2] at this
    exact this

end Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties
