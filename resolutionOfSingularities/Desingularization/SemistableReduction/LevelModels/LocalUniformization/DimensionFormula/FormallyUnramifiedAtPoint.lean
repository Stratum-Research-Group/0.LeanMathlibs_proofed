import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SeparabilityByDerivative
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts IsLocalRing
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_map_integer_eq_of_coeff_le_one {σ : Type*} (P : MvPolynomial σ k) (h : ∀ n, vk (P.coeff n) ≤ 1) :
    ∃ P' : MvPolynomial σ vk.integer, MvPolynomial.map (algebraMap vk.integer k) P' = P := by
  refine ⟨∑ n ∈ P.support, MvPolynomial.monomial n (⟨P.coeff n, h n⟩ : vk.integer), ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  exact P.support_sum_monomial_coeff

set_option maxHeartbeats 1000000 in
theorem formallyUnramified_of_isPoint (hB : SpecLocalizationProperties vk) {P R : Subalgebra vk.integer K} (hPR : P ≤ R) (hR : IsPoint R)
    {G0 : Set K} (hG0P : G0 ⊆ P) (hG0 : G0 ⊆ nonunitsIn R) (hmax : nonunitsIn R ⊆ span R G0)
    {d : ℕ} {W : Fin d → K} (hW : ∀ i, W i ∈ P)
    (hsep : ∀ f ∈ R, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonunitsIn R ∧
      IsUnitIn R (MvPolynomial.aeval (fun o => Option.elim o f W) (MvPolynomial.pderiv none q))) :
    @Algebra.FormallyUnramified P R _ _ (Subalgebra.inclusion hPR).toRingHom.toAlgebra := by
  classical
  let _ : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  have : IsScalarTower vk.integer P R := IsScalarTower.of_algebraMap_eq fun c => rfl
  obtain ⟨hloc, -, -, -, -, -, hEssFiniteType⟩ := hB.pt hR
  have : IsLocalRing R := hB.loc_iff.1 hloc
  set q : Ideal P := (maximalIdeal R).comap (algebraMap P R) with hqdef
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have memq : ∀ b : P, b ∈ q ↔ ¬ IsUnitIn R (b : K) := by
    intro b
    rw [hqdef, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    rfl
  have hunit : ∀ y : q.primeCompl, IsUnit (algebraMap P R y) := by
    intro y
    have h1 : ¬ (y : P) ∈ q := y.2
    rw [memq, not_not] at h1
    rw [← hB.isU_iff]; exact h1
  let _ : Algebra (Localization.AtPrime q) R :=
    (IsLocalization.lift (M := q.primeCompl) (S := Localization.AtPrime q) hunit).toAlgebra
  have : IsScalarTower P (Localization.AtPrime q) R :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hunit x).symm)
  have : IsScalarTower vk.integer (Localization.AtPrime q) R := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply vk.integer P (Localization.AtPrime q), ← IsScalarTower.algebraMap_apply]
    rfl
  have : IsLocalHom (algebraMap (Localization.AtPrime q) R) := by
    constructor
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have h1 : algebraMap (Localization.AtPrime q) R (IsLocalization.mk' (Localization.AtPrime q) a s) =
        algebraMap P R a * ↑(hunit s).unit⁻¹ := IsLocalization.lift_mk' hunit a s
    rw [h1] at hz
    have ha : IsUnit (algebraMap P R a) := by
      have := hz.mul (hunit s).unit.isUnit
      rwa [mul_assoc, Units.inv_mul, mul_one] at this
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro hq
    have hq' : a ∈ q := hq
    rw [hqdef, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hq'
    exact hq' ha
  have hEFT' : Algebra.EssFiniteType (Localization.AtPrime q) R := Algebra.EssFiniteType.of_comp vk.integer _ _
  have hmap : (maximalIdeal (Localization.AtPrime q)).map (algebraMap (Localization.AtPrime q) R) =
      maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact ((mem_maximalIdeal z).1 hz) (IsLocalHom.map_nonunit z hu)
    · intro x hx
      have hxN : (x : K) ∈ nonunitsIn R := ⟨x.2, fun hU => ((mem_maximalIdeal x).1 hx) ((hB.isU_iff x).1 hU)⟩
      have h1 := hmax hxN
      rw [mem_span_iff (fun g hg => hPR (hG0P hg)) x.2] at h1
      refine (Ideal.span_le.2 ?_) h1
      intro z hz
      have hzP : (z : K) ∈ P := hG0P hz
      have hz' : z = algebraMap (Localization.AtPrime q) R (algebraMap P (Localization.AtPrime q) ⟨z, hzP⟩) := by
        rw [← IsScalarTower.algebraMap_apply]; rfl
      rw [hz']
      apply Ideal.mem_map_of_mem
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q, memq]
      exact (hG0 hz).2
  have : Algebra.IsSeparable (ResidueField (Localization.AtPrime q)) (ResidueField R) := by
    constructor
    intro z
    obtain ⟨f, rfl⟩ := residue_surjective z
    obtain ⟨Q, hQo, hQ, hQ'⟩ := hsep (f : K) f.2
    obtain ⟨Q, rfl⟩ := exists_map_integer_eq_of_coeff_le_one Q hQo
    rw [MvPolynomial.aeval_map_algebraMap] at hQ
    rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] at hQ'
    let w : Fin d → ResidueField (Localization.AtPrime q) := fun i =>
      residue _ (algebraMap P (Localization.AtPrime q) ⟨W i, hW i⟩)
    let WR : Fin d → R := fun i => ⟨W i, hPR (hW i)⟩
    have coe_eq : ∀ Q' : MvPolynomial (Option (Fin d)) vk.integer,
        ((MvPolynomial.aeval (fun o => Option.elim o f WR) Q' : R) : K) =
          MvPolynomial.aeval (fun o => Option.elim o (f : K) W) Q' := by
      intro Q'
      rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
      congr 2; funext o; cases o <;> rfl
    have key : ∀ Q' : MvPolynomial (Option (Fin d)) vk.integer,
        Polynomial.aeval (residue R f) (MvPolynomial.aeval
          (fun o => Option.elim o (Polynomial.X : Polynomial (ResidueField (Localization.AtPrime q)))
            fun i => Polynomial.C (w i)) Q') =
          residue R (MvPolynomial.aeval (fun o => Option.elim o f WR) Q') := by
      intro Q'
      let φ : Polynomial (ResidueField (Localization.AtPrime q)) →ₐ[vk.integer] ResidueField R :=
        (Polynomial.aeval (residue R f)).restrictScalars vk.integer
      let ψ : R →ₐ[vk.integer] ResidueField R := Ideal.Quotient.mkₐ vk.integer (maximalIdeal R)
      change φ _ = ψ _
      rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
      congr 2; funext o
      cases o with
      | none => simp [φ, ψ]; rfl
      | some i =>
        simp only [Option.elim, φ, AlgHom.coe_restrictScalars', Polynomial.aeval_C, w]
        rw [ResidueField.algebraMap_residue, ← IsScalarTower.algebraMap_apply]
        rfl
    have hg := key Q
    rw [(residue_eq_zero_iff (MvPolynomial.aeval (fun o => Option.elim o f WR) Q)).2 (by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff, coe_eq]; exact hQ.2)] at hg
    have hg' := key (MvPolynomial.pderiv none Q)
    rw [← derivative_aeval_option_elim] at hg'
    refine isSeparable_of_aeval_derivative_ne_zero _ hg ?_
    rw [hg']
    intro h0
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff, coe_eq] at h0
    exact h0 hQ'
  have : Algebra.FormallyUnramified (Localization.AtPrime q) R :=
    Algebra.FormallyUnramified.of_map_maximalIdeal hmap
  have : Algebra.FormallyUnramified P (Localization.AtPrime q) :=
    Algebra.FormallyUnramified.of_isLocalization q.primeCompl
  exact Algebra.FormallyUnramified.comp P (Localization.AtPrime q) R

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
