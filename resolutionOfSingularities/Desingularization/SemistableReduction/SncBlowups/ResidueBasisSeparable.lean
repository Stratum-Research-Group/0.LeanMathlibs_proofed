import Desingularization.SemistableReduction.SncBlowups.ResidueImageLocal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem restrictedResidueMap_aeval_option (h : R ≤ ξ) {d : ℕ} (g : R) (WR : Fin d → R) (q : MvPolynomial (Option (Fin d)) k) :
    restrictTo ρ h (MvPolynomial.aeval (fun o => Option.elim o g WR) q) =
      MvPolynomial.aeval (fun o => Option.elim o (restrictTo ρ h g) (fun m => restrictTo ρ h (WR m))) q := by
  rw [restrictTo_aeval]
  congr 2
  funext o
  cases o <;> rfl

theorem coe_aeval_option_elim {d : ℕ} (g : R) (WR : Fin d → R) (q : MvPolynomial (Option (Fin d)) k) :
    ((MvPolynomial.aeval (fun o => Option.elim o g WR) q : R) : K) =
      MvPolynomial.aeval (fun o => Option.elim o (g : K) (fun m => (WR m : K))) q := by
  rw [coe_aeval]
  congr 2
  funext o
  cases o <;> rfl

theorem prod_orderEmbOfFin {M : Type*} [CommMonoid M] {n : ℕ} (s : Finset (Fin n)) (f : Fin n → M) :
    ∏ j, f (s.orderEmbOfFin rfl j) = ∏ i ∈ s, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.prod_map]
  rfl

theorem exists_orderEmbOfFin_eq {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) : ∃ j, s.orderEmbOfFin rfl j = i := by
  have : i ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  exact this

theorem isResidueBasis_residueImage_and_separable (hR : IsLocalSubalgebra R) (hρ : IsResidueMap ξ ρ) (h : R ≤ ξ) {d : ℕ} (WR : Fin d → R)
    (hres : Desingularization.LogRegularModels.IsResidueTranscendenceBasis R (fun m => (WR m : K)))
    (hsep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o f (fun m => (WR m : K))) q ∈ Desingularization.LogRegularModels.nonUnits R ∧
      Desingularization.LogRegularModels.IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f (fun m => (WR m : K))) (MvPolynomial.pderiv none q))) :
    Desingularization.LogRegularModels.IsResidueTranscendenceBasis (residueImage ρ R) (fun m => restrictTo ρ h (WR m)) ∧
    ∀ f ∈ residueImage ρ R, ∃ q : MvPolynomial (Option (Fin d)) k,
      MvPolynomial.aeval (fun o => Option.elim o f (fun m => restrictTo ρ h (WR m))) q ∈ Desingularization.LogRegularModels.nonUnits (residueImage ρ R) ∧
      Desingularization.LogRegularModels.IsUnitIn (residueImage ρ R) (MvPolynomial.aeval (fun o => Option.elim o f (fun m => restrictTo ρ h (WR m)))
        (MvPolynomial.pderiv none q)) := by
  refine ⟨⟨fun p hp => ?_, fun f hf => ?_⟩, fun f hf => ?_⟩
  · have h1 := hres.1 p hp
    rw [← restrictTo_aeval]
    apply isUnitIn_restrictTo hρ h
    rw [coe_aeval]
    exact h1
  · obtain ⟨g, rfl⟩ := (mem_residueImage_iff h).1 hf
    obtain ⟨q, hq0, hq⟩ := hres.2 g g.2
    refine ⟨q, hq0, ?_⟩
    rw [← restrictedResidueMap_aeval_option]
    apply restrictTo_mem_nonUnits hR hρ h
    rw [coe_aeval_option_elim]
    exact hq
  · obtain ⟨g, rfl⟩ := (mem_residueImage_iff h).1 hf
    obtain ⟨q, hq, hq'⟩ := hsep g g.2
    refine ⟨q, ?_, ?_⟩
    · rw [← restrictedResidueMap_aeval_option]
      apply restrictTo_mem_nonUnits hR hρ h
      rw [coe_aeval_option_elim]
      exact hq
    · rw [← restrictedResidueMap_aeval_option]
      apply isUnitIn_restrictTo hρ h
      rw [coe_aeval_option_elim]
      exact hq'

end Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
