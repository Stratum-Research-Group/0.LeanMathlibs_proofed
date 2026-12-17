import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueSeriesFractionField
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

def LiftsResidueTranscendenceBasis {k K : Type u} [Field k] [Field K] [Algebra k K] (ξ : Subalgebra k K) {d : ℕ} (W : Fin d → K) : Prop :=
  (∀ p : MvPolynomial (Fin d) k, p ≠ 0 → IsUnitIn ξ (MvPolynomial.aeval W p)) ∧
  ∀ f ∈ ξ, ∃ q : MvPolynomial (Option (Fin d)) k, q ≠ 0 ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonUnitsIn ξ

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z ξ : Subalgebra k K} [IsLocalRing z] {σ : Type}

def FixesBaseModMaximal (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) : Prop :=
  ∀ c : k, residueSeriesRingHom τ hτ (algebraMap k z c) = C (IsLocalRing.residue z (algebraMap k z c))

theorem isAlgebraicOverAdjoin_residueSeriesRingHom (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) (hle : z ≤ ξ)
    (Ψ : ξ →+* ResidueSeriesFractionField z σ)
    (hΨ1 : ∀ f : z, ∀ h : (f : K) ∈ ξ,
      Ψ ⟨f, h⟩ = algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f))
    (hΨ2 : ∀ x : ξ, Ψ x = 0 ↔ ¬ IsUnitIn ξ (x : K))
    (hk : FixesBaseModMaximal τ hτ) {d : ℕ} {W : Fin d → K} (hW : LiftsResidueTranscendenceBasis ξ W) {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ)
    (hs : ∀ j : Fin d, ∀ h : W j ∈ ξ, ∃ i, s i = Ψ ⟨W j, h⟩) (f : z) :
    IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f)) := by
  classical
  have hWm : ∀ j, W j ∈ ξ := fun j => by
    have := (hW.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)).1
    simpa using this
  let W' : Fin d → ξ := fun j => ⟨W j, hWm j⟩
  let ψ : k →+* ResidueSeriesFractionField z σ := Ψ.comp (algebraMap k ξ)
  let _ : Algebra k (ResidueSeriesFractionField z σ) := ψ.toAlgebra
  let Ψk : ξ →ₐ[k] ResidueSeriesFractionField z σ := { Ψ with commutes' := fun _ => rfl }
  let Wt : Fin d → ResidueSeriesFractionField z σ := fun j => Ψ (W' j)
  have hind : AlgebraicIndependent k Wt := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    have hu := hW.1 p hp0
    have e2 : MvPolynomial.aeval W p = ξ.val (MvPolynomial.aeval W' p) :=
      (MvPolynomial.comp_aeval_apply (f := W') ξ.val p).symm
    have e1 : MvPolynomial.aeval Wt p = Ψk (MvPolynomial.aeval W' p) :=
      (MvPolynomial.comp_aeval_apply (f := W') Ψk p).symm
    rw [e1] at hp
    exact (hΨ2 _).1 hp (by rw [e2] at hu; exact hu)
  obtain ⟨q, hq0, hq⟩ := hW.2 f (hle f.2)
  let f' : ξ := ⟨f, hle f.2⟩
  have hdep : ¬ AlgebraicIndependent k (fun o : Option (Fin d) => o.elim (Ψ f') Wt) := by
    intro hi
    rw [algebraicIndependent_iff] at hi
    apply hq0
    apply hi
    let g : Option (Fin d) → ξ := fun o => o.elim f' W'
    have e1 : MvPolynomial.aeval (fun o : Option (Fin d) => o.elim (Ψ f') Wt) q
        = Ψk (MvPolynomial.aeval g q) := by
      rw [MvPolynomial.comp_aeval_apply]
      have : (fun o : Option (Fin d) => o.elim (Ψ f') Wt) = fun i => Ψk (g i) := by
        funext o; cases o <;> rfl
      rw [this]
    have e2 : MvPolynomial.aeval (fun o => Option.elim o (f : K) W) q
        = ξ.val (MvPolynomial.aeval g q) := by
      rw [MvPolynomial.comp_aeval_apply]
      have : (fun o : Option (Fin d) => Option.elim o (f : K) W) = fun i => ξ.val (g i) := by
        funext o; cases o <;> rfl
      rw [this]
    rw [e1]
    refine (hΨ2 _).2 (fun hu => hq.2 ?_)
    rw [e2]; exact hu
  have halg : IsAlgebraic (Algebra.adjoin k (Set.range Wt)) (Ψ f') := by
    have := (hind.option_iff_transcendental (Ψ f')).not.mp hdep
    exact not_not.mp this
  have hsub : ∀ y ∈ Algebra.adjoin k (Set.range Wt),
      y ∈ Algebra.adjoin (IsLocalRing.ResidueField z) (Set.range s) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨i, hi⟩ := hs j (hWm j)
      rw [show Wt j = s i from hi.symm]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c =>
      show Ψ (algebraMap k ξ c) ∈ _
      have h1 : algebraMap k ξ c = ⟨((algebraMap k z c : z) : K), hle (algebraMap k z c).2⟩ := rfl
      rw [h1, hΨ1, hk c, MvPowerSeries.c_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let φ : Algebra.adjoin k (Set.range Wt) →+* Algebra.adjoin (IsLocalRing.ResidueField z) (Set.range s) :=
    { toFun := fun a => ⟨a, hsub a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have := isAlgebraic_of_injective_of_algebraMap_comp φ (fun a b h => Subtype.ext (congrArg Subtype.val h : _)) (fun _ => rfl) halg
  rw [← hΨ1 f (hle f.2)]
  exact this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
