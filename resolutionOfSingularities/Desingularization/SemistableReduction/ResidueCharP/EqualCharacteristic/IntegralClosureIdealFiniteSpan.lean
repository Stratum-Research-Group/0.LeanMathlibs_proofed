import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ReesAlgebra
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
noncomputable section
open scoped BigOperators Polynomial
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdealFinite
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Polynomial
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

attribute [local instance] Polynomial.algebra

local instance (priority := high) instAlgebraIntegerRatFunc : Algebra vk.integer (RatFunc K) := Algebra.ofSubsemiring vk.integer

theorem exists_finite_span_eq_span_integralClosureIdeal (hB : SpecLocalizationProperties vk) (hR : Desingularization.SemistableReduction.FiniteNormalization.NormalizationIsFG vk (RatFunc K))
    (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1)
    {A : Subalgebra vk.integer K} (hA : IsAffineChart A) {S : Set K} (hSf : S.Finite) (hSA : S ⊆ A) (hS0 : ∃ s ∈ S, s ≠ 0) :
    ∃ T' : Set K, T'.Finite ∧ span A T' = span A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A S) := by
  obtain ⟨t0f, ht0⟩ := hA.1
  set t0 : Set K := (t0f : Set K)
  have ht : Algebra.adjoin vk.integer t0 = A := ht0
  have hfg := hR (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) (reesAlgebra_fg t0f.finite_toSet hSf) (fractionFieldEq_reesAlgebra hB hA ht hSA hS0)
  obtain ⟨Gf, hG⟩ := hfg
  have hGint : ∀ g ∈ (Gf : Set (RatFunc K)), ∃ p : K[X], g = polynomialToRatFunc K p ∧ ∀ d, p.coeff d ∈ A := fun g hg => by
    have hgN : g ∈ normalization (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) := by rw [← hG]; exact Algebra.subset_adjoin hg
    obtain ⟨p, hp, -, hpA⟩ := exists_polynomial_of_isIntegral_reesAlgebra hB hA ht hSA ((Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral k vk (RatFunc K) _ g).1 hgN)
    exact ⟨p, hp, hpA⟩
  choose! pg hpg using hGint
  refine ⟨(fun g => (pg g).coeff 1) '' (Gf : Set (RatFunc K)), (Gf.finite_toSet.image _), ?_⟩
  apply subset_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    apply Submodule.subset_span
    rw [mem_integralClosureIdeal_iff_isIntegral_reesAlgebra hB hA ht hSA]
    have hgN : polynomialToRatFunc K (pg g) ∈ normalization (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.reesAlgebra vk t0 S) := by
      rw [← (hpg g hg).1, ← hG]; exact Algebra.subset_adjoin hg
    have h1 := polynomialToRatFunc_monomial_coeff_mem_normalization hB hΛ hA ht hSA hgN 1
    have e : monomial 1 ((pg g).coeff 1) = C ((pg g).coeff 1) * X := by
      rw [C_mul_X_eq_monomial]
    rw [e] at h1
    exact (Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral k vk (RatFunc K) _ _).1 h1
  · refine Submodule.span_le.2 fun f hf => ?_
    have hfN : polynomialToRatFunc K (C f * X) ∈ Algebra.adjoin vk.integer (Gf : Set (RatFunc K)) := by
      rw [hG]; exact (Desingularization.SemistableReduction.LevelSubrings.memNormalizeIffIsIntegral k vk (RatFunc K) _ _).2 ((mem_integralClosureIdeal_iff_isIntegral_reesAlgebra hB hA ht hSA).1 hf)
    have key : ∀ y ∈ Algebra.adjoin vk.integer (Gf : Set (RatFunc K)), ∃ p : K[X], y = polynomialToRatFunc K p ∧ p.coeff 0 ∈ A ∧
        p.coeff 1 ∈ span A ((fun g => (pg g).coeff 1) '' (Gf : Set (RatFunc K))) := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem x hx => exact ⟨pg x, (hpg x hx).1, (hpg x hx).2 0, Submodule.subset_span ⟨x, hx, rfl⟩⟩
      | algebraMap r =>
        refine ⟨C (algebraMap vk.integer K r), algebraMap_integer_eq_polynomialToRatFunc_C r, by simpa using A.algebraMap_mem r, ?_⟩
        simp only [coeff_C, one_ne_zero, if_false]; exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        obtain ⟨p, rfl, hp0, hp1⟩ := hx
        obtain ⟨q, rfl, hq0, hq1⟩ := hy
        exact ⟨p + q, (map_add _ _ _).symm, by rw [coeff_add]; exact A.add_mem hp0 hq0,
          by rw [coeff_add]; exact Submodule.add_mem _ hp1 hq1⟩
      | mul x y _ _ hx hy =>
        obtain ⟨p, rfl, hp0, hp1⟩ := hx
        obtain ⟨q, rfl, hq0, hq1⟩ := hy
        refine ⟨p * q, (map_mul _ _ _).symm, by rw [mul_coeff_zero]; exact A.mul_mem hp0 hq0, ?_⟩
        rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ReesAlgebras.mul_coeff_one]
        exact Submodule.add_mem _ (mul_mem_span hp0 hq1) (by rw [mul_comm]; exact mul_mem_span hq0 hp1)
    obtain ⟨p, hp, -, hp1⟩ := key _ hfN
    have e : C f * X = p := IsFractionRing.injective K[X] (RatFunc K) hp
    have : p.coeff 1 = f := by rw [← e]; simp
    rw [← this]; exact hp1

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.IntegralClosureIdealFinite
