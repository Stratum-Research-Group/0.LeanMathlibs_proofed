import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGenerationOverPerfectFields
import Desingularization.FunctorialResolution.SubmodulePowers.PieceCharts
namespace Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.PolynomialReesDataFromSmoothness
universe u

open Polynomial
open scoped nonZeroDivisors

section

variable {A : Type u} [CommRing A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.constant_mem_nonZeroDivisors {a : A} (ha : a ∈ A⁰) : (MvPolynomial.C a : MvPolynomial (Fin r) A) ∈ (MvPolynomial (Fin r) A)⁰ := by
  refine mem_nonZeroDivisors_iff_right.2 fun p hp => ?_
  ext m
  have h := congrArg (MvPolynomial.coeff m) hp
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply, mul_comm] at h
  rw [MvPolynomial.coeff_zero_apply]
  exact (mem_nonZeroDivisors_iff_right.1 ha) _ h

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.algebraMap_mem_nonZeroDivisors {a : A} (ha : a ∈ A⁰) : algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)⁰ := by
  rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), MvPolynomial.algebraMap_eq]
  exact (IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (⟨_, _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.constant_mem_nonZeroDivisors ha⟩ : (MvPolynomial (Fin r) A)⁰)).mem_nonZeroDivisors

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.exists_nonZeroDivisor_mem_weightedMonomialSubmodule (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {a b s : A} (ha : a ∈ 𝔞) (ha' : a ∈ A⁰)
    (hb : b ∈ 𝔟) (hb' : b ∈ A⁰) (hs : s ∈ IS) (hs' : s ∈ A⁰) :
    ∃ x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * IS ^ 1) 𝔞 𝔡 d, x ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)⁰ := by
  refine ⟨algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (b * s) * ∏ _D : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (a ^ (2 * d)), ?_, ?_⟩
  · have hbs : b * s ∈ 𝔟 ^ 1 * IS ^ 1 := by rw [pow_one, pow_one]; exact Ideal.mul_mem_mul hb hs
    exact Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal hbs)
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule _ _ _ fun _ _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal (Ideal.pow_mem_pow ha _)))
  · exact Submonoid.mul_mem _ (_root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.algebraMap_mem_nonZeroDivisors (Submonoid.mul_mem _ hb' hs'))
      (Submonoid.prod_mem _ fun _ _ => _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.algebraMap_mem_nonZeroDivisors (Submonoid.pow_mem _ ha' _))

end

section

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_weighted_rees_data_of_smooth (hSm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataExists.{u} := by
  intro k _ _ A _ _ _ _ r 𝔞 𝔟 IS 𝔡 d
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hE := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.exists_normalized A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * IS ^ 1) 𝔞 𝔡 d) IS
  refine hE.elim fun Q hQ => ?_
  have hFG := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_of_perfectField k A (𝔟 ^ 1 * IS ^ 1) 𝔞 IS 𝔡 d Q hQ
  refine ⟨Q, hQ, hFG.1, hFG.2, ?_, ?_, ?_⟩
  · intro n n' m₁ m₂ h₁ h₂
    have hT := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.chart_exceptional_principal A 𝔟 𝔞 IS 𝔡 d 1 1 le_rfl le_rfl Q hQ n n' m₁ m₂ h₁ h₂
    refine ⟨hT.1, ?_⟩
    rw [hQ.1]; exact hT.2
  · intro hd hgood n n' m₁ m₂ h₁ h₂
    have h0 := hSm k A 𝔟 𝔞 IS 𝔡 d 1 1 le_rfl le_rfl hd hgood Q hQ n n' m₁ m₂ h₁ h₂
    let instC : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    let := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    show Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂))
    convert h0 using 1
    refine Algebra.algebra_ext _ _ (fun p => ?_)
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      Polynomial.aeval_algebraMap_apply, IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂)]
    rfl
  · intro h𝔞 h𝔟 hIS
    refine h𝔞.elim fun a ha => h𝔟.elim fun b hb => hIS.elim fun s hs => ?_
    exact _root_.Desingularization.FunctorialResolution.GoodSetups.pieceChart_of_isIntegralClosureReesData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) Q _ IS hQ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg _ _ _ _)
      (_root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.exists_nonZeroDivisor_mem_weightedMonomialSubmodule 𝔞 𝔟 IS 𝔡 d ha.1 ha.2 hb.1 hb.2 hs.1 hs.2) ⟨s, hs.1, _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.algebraMap_mem_nonZeroDivisors hs.2⟩

end

end Desingularization.FunctorialResolution.GoodSetups.MonomialNonZeroDivisors.PolynomialReesDataFromSmoothness
