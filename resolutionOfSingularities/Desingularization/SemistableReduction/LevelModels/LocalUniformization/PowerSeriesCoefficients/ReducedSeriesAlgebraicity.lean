import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueSeriesFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {R S L A ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing L] [CommRing A] [Algebra A L]

lemma isAlgebraic_of_aeval_eq_zero_of_coeff_ne_zero (Ψ : S →+* L) (θ0 : R →+* A) (h0 : ∀ c, algebraMap A L (θ0 c) = Ψ (algebraMap R S c))
    (W : ι → S) (w : ι → A) (hw : ∀ j, algebraMap A L (w j) = Ψ (W j)) (f : S)
    (Q : MvPolynomial (Option ι) R) (hQ : Ψ (MvPolynomial.aeval (fun o : Option ι => o.elim f W) Q) = 0) (n : ℕ)
    (hn : Ψ (MvPolynomial.aeval W ((MvPolynomial.optionEquivLeft R ι Q).coeff n)) ≠ 0) :
    IsAlgebraic A (Ψ f) := by
  have hθ : ∀ p : MvPolynomial ι R,
      algebraMap A L (MvPolynomial.eval₂Hom θ0 w p) = Ψ (MvPolynomial.aeval W p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C, h0]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', hw]
  have hroot : ∀ Q : MvPolynomial (Option ι) R,
      Polynomial.eval₂ ((algebraMap A L).comp (MvPolynomial.eval₂Hom θ0 w)) (Ψ f)
        (MvPolynomial.optionEquivLeft R ι Q) = Ψ (MvPolynomial.aeval (fun o : Option ι => o.elim f W) Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C, MvPolynomial.aeval_C, RingHom.comp_apply, hθ,
        MvPolynomial.aeval_C]
    | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add, map_add]
    | mul_X p o hp =>
      rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, map_mul, MvPolynomial.aeval_X]
      congr 1
      cases o with
      | none => rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X, Option.elim_none]
      | some j =>
        rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C, RingHom.comp_apply, hθ,
          MvPolynomial.aeval_X, Option.elim_some]
  refine ⟨(MvPolynomial.optionEquivLeft R ι Q).map (MvPolynomial.eval₂Hom θ0 w), fun h => hn ?_, ?_⟩
  · rw [← hθ, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hroot, hQ]

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {z ξ : Subalgebra vk.integer K} [IsLocalRing z] {σ : Type}

lemma reducedSeriesRingHom_algebraMap (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : MapsCoeffsInto τ (z : Set K)) (c : vk.integer) :
    reducedSeriesRingHom τ hτ (algebraMap vk.integer z c) = C (IsLocalRing.residue z (algebraMap vk.integer z c)) := by
  rw [reducedSeriesRingHom_apply, ← reduceModMaximal_C]
  congr 1
  show τ (algebraMap k K (c : k)) = _
  rw [τ.commutes, MvPowerSeries.algebraMap_apply]
  rfl

lemma exists_map_integer_eq_of_valuation_coeff_le_one {ι : Type} (p : MvPolynomial ι k) (h : ∀ m, vk (p.coeff m) ≤ 1) :
    ∃ P : MvPolynomial ι vk.integer, MvPolynomial.map (algebraMap vk.integer k) P = p := by
  classical
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (⟨p.coeff m, h m⟩ : vk.integer), ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  exact p.support_sum_monomial_coeff

lemma aeval_map_integer_coe {ι : Type} (x : ι → ξ) (P : MvPolynomial ι vk.integer) :
    MvPolynomial.aeval (fun i => (x i : K)) (MvPolynomial.map (algebraMap vk.integer k) P) =
      ((MvPolynomial.aeval x P : ξ) : K) := by
  rw [MvPolynomial.aeval_map_algebraMap]
  exact (MvPolynomial.comp_aeval_apply (f := x) ξ.val P).symm

theorem isAlgebraicOverAdjoin_reducedSeriesRingHom (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : MapsCoeffsInto τ (z : Set K)) (hle : z ≤ ξ)
    (Ψ : ξ →+* ResidueSeriesFractionField z σ)
    (hΨ1 : ∀ f : z, ∀ h : (f : K) ∈ ξ,
      Ψ ⟨f, h⟩ = algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reducedSeriesRingHom τ hτ f))
    (hΨ2 : ∀ x : ξ, Ψ x = 0 ↔ ¬ IsUnitIn ξ (x : K))
    {d : ℕ} {W : Fin d → K} (hW : IsResidueTranscendenceBasis ξ W) {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ)
    (hs : ∀ j : Fin d, ∀ h : W j ∈ ξ, ∃ i, s i = Ψ ⟨W j, h⟩) (f : z) :
    IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reducedSeriesRingHom τ hτ f)) := by
  classical
  have hWm : ∀ j, W j ∈ ξ := fun j => by
    have := (hW.1 (MvPolynomial.X j) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.isPrimitive_X j)).1
    simpa using this
  let W' : Fin d → ξ := fun j => ⟨W j, hWm j⟩
  let f' : ξ := ⟨f, hle f.2⟩
  let A := Algebra.adjoin (IsLocalRing.ResidueField z) (Set.range s)
  have hc : ∀ c : vk.integer, (Ψ.comp (algebraMap vk.integer ξ)) c ∈ A := by
    intro c
    show Ψ (algebraMap vk.integer ξ c) ∈ A
    have h1 : algebraMap vk.integer ξ c =
        ⟨((algebraMap vk.integer z c : z) : K), hle (algebraMap vk.integer z c).2⟩ := rfl
    rw [h1, hΨ1, reducedSeriesRingHom_algebraMap, MvPowerSeries.c_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ _
  have hWA : ∀ j, Ψ (W' j) ∈ A := fun j => by
    obtain ⟨i, hi⟩ := hs j (hWm j)
    rw [show Ψ (W' j) = s i from hi.symm]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨q, hqP, hq⟩ := hW.2 f (hle f.2)
  obtain ⟨Q, hQ⟩ := exists_map_integer_eq_of_valuation_coeff_le_one q hqP.1
  obtain ⟨m0, hm0⟩ := hqP.2
  let g : Option (Fin d) → ξ := fun o => o.elim f' W'
  have hP : IsPrimitive vk (MvPolynomial.map (algebraMap vk.integer k)
      ((MvPolynomial.optionEquivLeft vk.integer (Fin d) Q).coeff (m0 none))) := by
    refine ⟨fun m => ?_, m0.some, ?_⟩
    · rw [MvPolynomial.coeff_map]
      exact (MvPolynomial.coeff m ((MvPolynomial.optionEquivLeft vk.integer (Fin d) Q).coeff (m0 none))).2
    · rw [MvPolynomial.coeff_map, MvPolynomial.optionEquivLeft_coeff_some_coeff_none,
        ← MvPolynomial.coeff_map, hQ]
      exact hm0
  have hu := hW.1 _ hP
  rw [show W = fun j => ((W' j : ξ) : K) from rfl, aeval_map_integer_coe W'] at hu
  have hz : Ψ (MvPolynomial.aeval g Q) = 0 := by
    refine (hΨ2 _).2 (fun hu => hq.2 ?_)
    have hfun : (fun o : Option (Fin d) => Option.elim o (f : K) W) = fun o => ((g o : ξ) : K) := by
      funext o; cases o <;> rfl
    rw [hfun, ← hQ, aeval_map_integer_coe g Q]
    exact hu
  rw [← hΨ1 f (hle f.2)]
  exact isAlgebraic_of_aeval_eq_zero_of_coeff_ne_zero Ψ ((Ψ.comp (algebraMap vk.integer ξ)).codRestrict A hc) (fun _ => rfl)
    W' (fun j => ⟨Ψ (W' j), hWA j⟩) (fun _ => rfl) f' Q hz (m0 none) (fun h => (hΨ2 _).1 h hu)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
