import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.PolynomialReesDataFromSmoothness
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ArtinianFractionRings
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGenerationOverPerfectFields
namespace Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.PolynomialReesDatum
universe u

section

open scoped nonZeroDivisors

noncomputable section

variable {A : Type u} [CommRing A] {r : ℕ}

private theorem unit_mul_monomialVariable_mem (𝔞 𝔠 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {a c : A} (ha : a ∈ 𝔞) (hc : c ∈ 𝔠)
    (D : Fin r) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * (∏ _D : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d))) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d := by
  have h : (∏ _D : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d))) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D =
      ∏ D' : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d)) * (if D' = D then _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D else 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ D, if_pos (Finset.mem_univ D)]
  rw [mul_assoc, h]
  refine Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal hc) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule _ _ _ fun D' _ => ?_)
  by_cases hD : D' = D
  · rw [if_pos hD, hD]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mul_variable_mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal (Ideal.pow_mem_pow ha _))
  · rw [if_neg hD, mul_one]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal (Ideal.pow_mem_pow ha _))

private theorem unit_mem_weightedMonomialSubmodule (𝔞 𝔠 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {a c : A} (ha : a ∈ 𝔞) (hc : c ∈ 𝔠) :
    algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * (∏ _D : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d))) ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d :=
  Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal hc)
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule _ _ _ fun _ _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal (Ideal.pow_mem_pow ha _)))

private theorem exists_pow_mul_mem_pow {E : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} {u : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hu : u ∈ E) (hμ : ∀ D, u * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ∈ E)
    (h : MvPolynomial (Fin r) A) :
    ∃ N : ℕ, ∀ M, N ≤ M → u ^ M * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) h ∈ E ^ M := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun M _ => ?_⟩
    have h1 : u ^ M * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.C a) = a • u ^ M := by
      rw [Algebra.smul_def, mul_comm, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [h1]
    exact Submodule.smul_mem _ a (Submodule.pow_mem_pow E hu M)
  | add p q hp hq =>
    refine hp.elim fun N₁ h₁ => hq.elim fun N₂ h₂ => ⟨max N₁ N₂, fun M hM => ?_⟩
    rw [map_add, mul_add]
    exact Submodule.add_mem _ (h₁ M (le_of_max_le_left hM)) (h₂ M (le_of_max_le_right hM))
  | mul_X p D hp =>
    refine hp.elim fun N h₁ => ⟨N + 1, fun M hM => ?_⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have e : u ^ (M' + 1) * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (p * MvPolynomial.X D) =
        (u ^ M' * algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p) * (u * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D) := by
      rw [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable]; ring
    rw [e, pow_succ]
    exact Submodule.mul_mem_mul (h₁ M' (by omega)) (hμ D)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.reesDatum_polynomial (k : Type u) [Field k] [PerfectField k] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d)
    (ha : ∃ x ∈ 𝔞, x ∈ A⁰) (hb : ∃ x ∈ 𝔟, x ∈ A⁰) (hs : ∃ x ∈ IS, x ∈ A⁰) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * IS ^ 1) 𝔞 𝔡 d) IS := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsArtinianRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.isArtinianRing_fractionRing_mvPolynomial A r
  have : IsReduced (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
    isReduced_localizationPreserves (nonZeroDivisors (MvPolynomial (Fin r) A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) inferInstance
  have hFG := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_of_perfectField k A (𝔟 ^ 1 * IS ^ 1) 𝔞 IS 𝔡 d Q hQ
  refine ha.elim fun a ha => hb.elim fun b hb => hs.elim fun g hg => ?_
  have hbg : b * g ∈ 𝔟 ^ 1 * IS ^ 1 := by rw [pow_one, pow_one]; exact Ideal.mul_mem_mul hb.1 hg.1
  have hnz : b * g * ∏ _D : Fin r, a ^ (2 * d) ∈ A⁰ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hb.2 hg.2) (Submonoid.prod_mem _ fun _ _ => Submonoid.pow_mem _ ha.2 _)
  have hu_eq : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (b * g) * (∏ _D : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d))) =
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.C (b * g * ∏ _D : Fin r, a ^ (2 * d))) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp only [map_mul, map_prod]
  have hu_unit : IsUnit (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (b * g) * (∏ _D : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d)))) := by
    rw [hu_eq]
    exact IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (⟨_, _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.constant_mem_nonZeroDivisors hnz⟩ : (MvPolynomial (Fin r) A)⁰)
  refine ⟨inferInstance, inferInstance, hQ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg _ _ _ _, ⟨_, unit_mem_weightedMonomialSubmodule 𝔞 _ 𝔡 d ha.1 hbg, hu_unit⟩,
    ⟨g, hg.1, IsArtinianRing.isUnit_of_mem_nonZeroDivisors (_root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.algebraMap_mem_nonZeroDivisors hg.2)⟩, hFG.1, hFG.2, fun y => ?_⟩
  have hPM := exists_pow_mul_mem_pow (unit_mem_weightedMonomialSubmodule 𝔞 _ 𝔡 d ha.1 hbg) (unit_mul_monomialVariable_mem 𝔞 _ 𝔡 d ha.1 hbg)
  obtain ⟨⟨f, g'⟩, hy⟩ := IsLocalization.surj (MvPolynomial (Fin r) A)⁰ y
  refine (hPM f).elim fun N₁ h₁ => (hPM g').elim fun N₂ h₂ => ?_
  refine ⟨max N₁ N₂, _, _, h₁ _ (le_max_left _ _), h₂ _ (le_max_right _ _),
    (hu_unit.pow _).mul (IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) g'), ?_⟩
  simp only at hy
  rw [← hy]; ring

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.span_units_eq_of_field {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (hK : ∀ x : K, x ≠ 0 → IsUnit x)
    (N : Submodule A K) : Submodule.span A {x | x ∈ N ∧ IsUnit x} = N := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => hx.1) fun x hx => ?_
  by_cases h : x = 0
  · rw [h]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨hx, hK x h⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.isUnit_of_ne_zero_monomialFractionField [IsDomain A] (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hx : x ≠ 0) : IsUnit x :=
  isUnit_iff_ne_zero.2 hx

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.PolynomialReesDatum
