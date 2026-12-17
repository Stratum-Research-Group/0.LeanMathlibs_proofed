import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.KaehlerRank.PolynomialWeightSplitting
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FlatFractionRingMaps
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.BaseChangeOfWeightedCentres
namespace Desingularization.FunctorialResolution.GoodSetups.PolynomialBaseChange
universe u

section

open MvPolynomial
open scoped nonZeroDivisors

section

theorem _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mem_nonZeroDivisors_of_flat {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] {e : A} (he : e ∈ A⁰) :
    algebraMap A B e ∈ B⁰ := by
  have hreg : IsSMulRegular B e := Module.Flat.isSMulRegular_of_nonZeroDivisors he
  refine mem_nonZeroDivisors_iff_right.mpr fun y hy => hreg ?_
  show e • y = e • (0 : B)
  rw [smul_zero, Algebra.smul_def, mul_comm]
  exact hy

end

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_baseChange_monomialFractionField : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataBaseChange.{u} := by
  intro k _ A B _ _ _ _ _ _ _ _ _ r
  refine (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.exists_fractionRing_map_of_flat A B r).elim fun φ hφ => ⟨φ, hφ, fun a x hx => ?_, fun 𝔞 𝔟 IS 𝔡 d Q QB hQ hQB => ?_⟩
  · have h1 : ∀ p, φ (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p) =
        algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (MvPolynomial.map (algebraMap A B) p) := fun p =>
      RingHom.congr_fun hφ p
    refine (_root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_le_monomialMultiples a hx).elim fun e he => he.2.elim fun c hc => ?_
    have h := congrArg φ hc
    rw [map_mul, h1, h1, map_C, map_monomial] at h
    exact _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_weightSubmodule_of_mul_eq_monomial (_root_.Desingularization.FunctorialResolution.KaehlerRank.algebraMap_mem_nonZeroDivisors_of_flat he.1) h
  · have hI : (𝔟 ^ 1 * IS ^ 1).map (algebraMap A B) =
        (𝔟.map (algebraMap A B)) ^ 1 * (IS.map (algebraMap A B)) ^ 1 := by
      rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]
    have hQB' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData QB (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule ((𝔟 ^ 1 * IS ^ 1).map (algebraMap A B)) (𝔞.map (algebraMap A B))
        (fun D => (𝔡 D).map (algebraMap A B)) d) (IS.map (algebraMap A B)) := by
      rw [hI]; exact hQB
    refine ⟨RingHom.ext fun a => ?_, by rw [hQB.1, hQ.1],
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.smooth_baseChange k A B (𝔟 ^ 1 * IS ^ 1) 𝔞 IS 𝔡 d φ hφ Q QB hQ hQB'⟩
    show φ (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a) = algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (algebraMap A B a)
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r),
      IsScalarTower.algebraMap_apply B (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r), MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq]
    exact (RingHom.congr_fun hφ (C a)).trans
      (congrArg (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)) (map_C _ _))

end

end Desingularization.FunctorialResolution.GoodSetups.PolynomialBaseChange
