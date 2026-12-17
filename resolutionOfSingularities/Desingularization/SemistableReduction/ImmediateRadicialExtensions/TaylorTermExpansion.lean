import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TwistedDerivationsOfSeparable
open MvPowerSeries MvPowerSeries.WithPiTopology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [Field P] [Algebra k P] {n : ℕ}

theorem coeff_eq_finsum_taylorTerm (τ : Fin n → K)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i) (g : K) (m : ℕ) :
    PowerSeries.coeff m (χ g) =
      ∑ᶠ d : Fin n →₀ ℕ, PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
  classical
  letI : UniformSpace P := ⊥
  haveI : DiscreteUniformity P := ⟨rfl⟩
  haveI : DiscreteTopology P := ⟨rfl⟩
  let δ' : Fin n → MvPowerSeries Unit P := δ
  have hE : HasEval δ' := ⟨fun i => isTopologicallyNilpotent_of_constantCoeff_zero
    (hδ i), by simp⟩
  let A := MvPowerSeries.aeval (R := MvPowerSeries Unit P) hE
  let Mp : MvPowerSeries (Fin n) K →+* MvPowerSeries (Fin n) (MvPowerSeries Unit P) :=
    MvPowerSeries.map (φ : K →+* PowerSeries P)
  let ψr : K →+* PowerSeries P := A.toRingHom.comp (Mp.comp (T : K →+* MvPowerSeries (Fin n) K))
  have hψr : ∀ g, ψr g = A (Mp (T g)) := fun _ => rfl
  have hcoef : ∀ g m, PowerSeries.coeff m (ψr g) =
      ∑ᶠ d : Fin n →₀ ℕ, PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e) := by
    intro g m
    have h1 := (hasSum_aeval hE (Mp (T g))).map (coeff (Finsupp.single () m))
      (continuous_coeff P _)
    have hfin := Summable.hasFiniteSupport_of_discreteTopology _ h1.summable
    rw [hψr]
    change MvPowerSeries.coeff (Finsupp.single () m) _ = _
    rw [← h1.tsum_eq, tsum_eq_finsum hfin]
    apply finsum_congr
    intro d
    simp only [Function.comp_apply, smul_eq_mul, Mp, MvPowerSeries.coeff_map]
    rfl
  let ψ : K →ₐ[k] PowerSeries P :=
    { ψr with
      commutes' := by
        intro c
        change A (Mp (T (algebraMap k K c))) = _
        rw [T.commutes, MvPowerSeries.algebraMap_apply]
        simp only [Mp, MvPowerSeries.map_C]
        rw [← MvPolynomial.coe_C, MvPowerSeries.aeval_coe, MvPolynomial.aeval_C]
        simp }
  have hψ : ∀ g, ψ g = ψr g := fun _ => rfl
  have hψτ : ∀ i, ψ (τ i) = φ (τ i) + δ i := by
    intro i
    rw [hψ, hψr, hT1, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add,
      ← MvPolynomial.coe_C, ← MvPolynomial.coe_X, MvPowerSeries.aeval_coe, MvPowerSeries.aeval_coe,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl
  have hψ0 : ∀ g, PowerSeries.constantCoeff (ψ g) = PowerSeries.constantCoeff (φ g) := by
    intro g
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hψ, hcoef,
      finsum_eq_single _ (0 : Fin n →₀ ℕ)]
    · simp [hT0]
    · intro d hd
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra h; push Not at h; exact hd (Finsupp.ext h)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, Finsupp.prod, map_prod,
        Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi), mul_zero]
      rw [map_pow, hδ, zero_pow hi]
  have heq : χ = ψ := algHom_ext_of_isSeparable_adjoin _ hsep τ rfl χ ψ (fun g => by rw [hχ0, hψ0])
    (fun i => by rw [hχτ, hψτ])
  rw [heq, hψ, hcoef]

theorem finite_support_coeff_taylorTerm (x : (Fin n →₀ ℕ) → PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0) (m : ℕ) :
    (Function.support fun d : Fin n →₀ ℕ =>
      PowerSeries.coeff m (x d * d.prod fun i e => δ i ^ e)).Finite := by
  letI : UniformSpace P := ⊥
  haveI : DiscreteUniformity P := ⟨rfl⟩
  haveI : DiscreteTopology P := ⟨rfl⟩
  let δ' : Fin n → MvPowerSeries Unit P := δ
  have hE : HasEval δ' := ⟨fun i => isTopologicallyNilpotent_of_constantCoeff_zero (hδ i), by simp⟩
  let F : MvPowerSeries (Fin n) (MvPowerSeries Unit P) := x
  have h1 := (hasSum_aeval hE F).map (coeff (Finsupp.single () m)) (continuous_coeff P _)
  exact Summable.hasFiniteSupport_of_discreteTopology _ h1.summable

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs
