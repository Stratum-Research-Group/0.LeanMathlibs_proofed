import Desingularization.SemistableReduction.WeightedGaussCompletion.LiftedFactorization
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {S : SimpleRootSetup K} {γ : S.compositum ≃+* S.compositum} (hγ : IsResiduallyTrivialIsometry S γ)

noncomputable def IsResiduallyTrivialIsometry.conjPoly (P : S.compositumClosure[X]) : K[X] :=
  (P.map hγ.extension.toRingHom).map S.compositumClosure.subtype

namespace IsResiduallyTrivialIsometry
include hγ

theorem coeff_conjPoly (P : S.compositumClosure[X]) (i : ℕ) : (hγ.conjPoly P).coeff i = (hγ.extension (P.coeff i) : K) := by
  simp [conjPoly, coeff_map]

theorem coeffNormLe_conjPoly {P : S.compositumClosure[X]} (hP : CoeffNormLe (P.map S.compositumClosure.subtype) 1) : CoeffNormLe (hγ.conjPoly P) 1 := fun i => by
  rw [coeff_conjPoly, hγ.norm_extension]
  have h := hP i
  rwa [coeff_map] at h

theorem residuePolynomial_conjPoly_of_norm_sub_lt_one {P : S.compositumClosure[X]} (hP : CoeffNormLe (P.map S.compositumClosure.subtype) 1)
    (hres : ∀ i, ‖(hγ.extension (P.coeff i) : K) - P.coeff i‖ < 1) :
    residuePolynomial (hγ.conjPoly P) = residuePolynomial (P.map S.compositumClosure.subtype) := by
  refine residuePolynomial_eq_of_residue_coeff_eq fun i => ?_
  have h1 := hP i
  rw [coeff_map] at h1
  rw [coeff_conjPoly, coeff_map]
  exact (residue_eq_residue_iff (by rw [hγ.norm_extension]; exact h1) h1).2 (hres i)

theorem residuePolynomial_conjPoly_of_mem_baseClosure {P : S.compositumClosure[X]} (hP : CoeffNormLe (P.map S.compositumClosure.subtype) 1) (hc : ∀ i, (P.coeff i : K) ∈ S.baseClosure) :
    residuePolynomial (hγ.conjPoly P) = residuePolynomial (P.map S.compositumClosure.subtype) :=
  hγ.residuePolynomial_conjPoly_of_norm_sub_lt_one hP fun i => hγ.norm_extension_sub_lt_one_of_mem_baseClosure _ (hc i) (by have h := hP i; rwa [coeff_map] at h)

theorem conjPoly_mul (P Q : S.compositumClosure[X]) : hγ.conjPoly (P * Q) = hγ.conjPoly P * hγ.conjPoly Q := by
  simp only [conjPoly, Polynomial.map_mul]

theorem monic_conjPoly {P : S.compositumClosure[X]} (hP : P.Monic) : (hγ.conjPoly P).Monic := (hP.map _).map _

theorem derivative_conjPoly (P : S.compositumClosure[X]) : derivative (hγ.conjPoly P) = hγ.conjPoly (derivative P) := by
  simp only [conjPoly, derivative_map]

theorem coeffsMem_baseClosure_conjPoly {P : S.compositumClosure[X]} (hc : ∀ i, (P.coeff i : K) ∈ S.baseClosure) : CoeffsMem S.baseClosure (hγ.conjPoly P) := fun i => by
  rw [coeff_conjPoly]
  exact hγ.extension_mem_baseClosure _ (hc i)

theorem eval_conjPoly (P : S.compositumClosure[X]) (t : K) : (hγ.conjPoly P).eval t = aeval t (P.map hγ.extension.toRingHom) := by
  rw [conjPoly, eval_map_subtype_eq_aeval]

end IsResiduallyTrivialIsometry

namespace SimpleRootSetup
variable (S : SimpleRootSetup K)

theorem monic_liftedDefiningPoly : S.liftedDefiningPoly.Monic := monic_of_monic_map_subtype S.compositumClosure (S.map_liftedDefiningPoly ▸ S.chartGerm)
theorem coeffNormLe_liftedDefiningPoly : CoeffNormLe (S.liftedDefiningPoly.map S.compositumClosure.subtype) 1 := S.map_liftedDefiningPoly ▸ S.g1
theorem coeffNormLe_derivative_liftedDefiningPoly : CoeffNormLe ((derivative S.liftedDefiningPoly).map S.compositumClosure.subtype) 1 := by
  rw [← derivative_map, S.map_liftedDefiningPoly]
  exact coeffNormLe_derivative S.g1
theorem derivative_liftedDefiningPoly_coeff_mem_baseClosure (n : ℕ) : ((derivative S.liftedDefiningPoly).coeff n : K) ∈ S.baseClosure := by
  rw [coeff_derivative, Subfield.coe_mul]
  refine S.baseClosure.mul_mem (S.liftedDefiningPoly_coeff_mem_baseClosure _) ?_
  have h : (((n : S.compositumClosure) + 1 : S.compositumClosure) : K) = ((n + 1 : ℕ) : K) := by push_cast; rfl
  rw [h]
  exact natCast_mem S.baseClosure _
theorem coeffNormLe_liftedCofactor : CoeffNormLe (S.liftedCofactor.map S.compositumClosure.subtype) 1 := S.map_liftedCofactor ▸ S.isUnramifiedFactorization_compositumClosure.2.2.2.2.2.2.2.1
theorem coeffNormLe_liftedClosureCofactor : CoeffNormLe (S.liftedClosureCofactor.map S.compositumClosure.subtype) 1 := S.map_liftedClosureCofactor ▸ S.isUnramifiedFactorization_baseClosure.2.2.2.2.2.2.2.1

theorem isClosed_baseClosureAdjoinRoot : IsClosed (S.baseClosureAdjoinRoot : Set K) :=
  isClosed_sup_closure_singleton S.baseClosure (isClosed_topologicalClosure _) S.isUnramifiedFactorization_baseClosure.1 S.isUnramifiedFactorization_baseClosure.2.2.1 S.isIntegral_residue_root_baseClosure.1 S.isUnramifiedFactorization_baseClosure.2.1 S.isUnramifiedFactorization_baseClosure.2.2.2.2.1
    S.norm_root_le_one rfl

theorem norm_cofactor_eval_root_eq_one : ‖S.cofactor.eval S.θ‖ = 1 ∧ ‖(derivative S.rootFactor).eval S.θ‖ = 1 :=
  norm_eval_eq_one_and_norm_derivative_eval_eq_one S.isUnramifiedFactorization_compositumClosure.2.2.2.2.2.2.2.2 S.isUnramifiedFactorization_compositumClosure.2.2.2.1 S.isUnramifiedFactorization_compositumClosure.2.2.2.2.2.2.2.1 S.norm_root_le_one
    S.isUnramifiedFactorization_compositumClosure.2.2.2.2.1 S.gd

theorem norm_closureCofactor_eval_root_eq_one : ‖S.closureCofactor.eval S.θ‖ = 1 ∧ ‖(derivative S.closureRootFactor).eval S.θ‖ = 1 :=
  norm_eval_eq_one_and_norm_derivative_eval_eq_one S.isUnramifiedFactorization_baseClosure.2.2.2.2.2.2.2.2 S.isUnramifiedFactorization_baseClosure.2.2.2.1 S.isUnramifiedFactorization_baseClosure.2.2.2.2.2.2.2.1 S.norm_root_le_one
    S.isUnramifiedFactorization_baseClosure.2.2.2.2.1 S.gd

end SimpleRootSetup

namespace IsResiduallyTrivialIsometry
include hγ

theorem eval_conjPoly_factor_eq_zero {P Q : S.compositumClosure[X]} (hPQ : S.liftedDefiningPoly = P * Q) (hQ : CoeffNormLe (Q.map S.compositumClosure.subtype) 1)
    (hred : residuePolynomial (hγ.conjPoly Q) = residuePolynomial (Q.map S.compositumClosure.subtype)) (hQu : ‖(Q.map S.compositumClosure.subtype).eval S.θ‖ = 1)
    {θ' : K} (h1' : ‖θ'‖ ≤ 1) (hres : residue θ' = residue S.θ) (h0 : (hγ.conjPoly S.liftedDefiningPoly).eval θ' = 0) :
    (hγ.conjPoly P).eval θ' = 0 := by
  rw [hPQ, conjPoly_mul, eval_mul] at h0
  refine (mul_eq_zero.1 h0).resolve_right fun hz => ?_
  have h := residue_eval (hγ.coeffNormLe_conjPoly hQ) h1'
  rw [hz, residue_zero, hred, hres, ← residue_eval hQ S.norm_root_le_one] at h
  exact (residue_ne_zero_iff_norm_eq_one (norm_eval_le_one hQ S.norm_root_le_one)).2 hQu h.symm

theorem exists_conj_root_near_root (hst : ∀ i, ‖(hγ.extension (S.liftedCofactor.coeff i) : K) - S.liftedCofactor.coeff i‖ < 1) :
    ∃ θ' : K, θ' ∈ S.baseClosureAdjoinRoot ∧ ‖θ' - S.θ‖ < 1 ∧ (hγ.conjPoly S.liftedRootFactor).eval θ' = 0 ∧ (hγ.conjPoly S.liftedClosureRootFactor).eval θ' = 0 := by
  set G := hγ.conjPoly S.liftedDefiningPoly
  have hGm : G.Monic := hγ.monic_conjPoly S.monic_liftedDefiningPoly
  have hGK1 : CoeffsMem S.baseClosureAdjoinRoot G := fun i => S.baseClosure_le_baseClosureAdjoinRoot (hγ.coeffsMem_baseClosure_conjPoly S.liftedDefiningPoly_coeff_mem_baseClosure i)
  have hG1 : CoeffNormLe G 1 := hγ.coeffNormLe_conjPoly S.coeffNormLe_liftedDefiningPoly
  have hredG : residuePolynomial G = residuePolynomial S.g := by rw [hγ.residuePolynomial_conjPoly_of_mem_baseClosure S.coeffNormLe_liftedDefiningPoly S.liftedDefiningPoly_coeff_mem_baseClosure, S.map_liftedDefiningPoly]
  have hredG' : residuePolynomial (derivative G) = residuePolynomial (derivative S.g) := by
    rw [hγ.derivative_conjPoly, hγ.residuePolynomial_conjPoly_of_mem_baseClosure S.coeffNormLe_derivative_liftedDefiningPoly S.derivative_liftedDefiningPoly_coeff_mem_baseClosure, ← derivative_map, S.map_liftedDefiningPoly]
  have e0 : ‖G.eval S.θ‖ < 1 := by
    have h := residue_eval hG1 S.norm_root_le_one
    rw [hredG, ← residue_eval S.g1 S.norm_root_le_one, S.g0, residue_zero] at h
    exact (residue_eq_zero_iff (norm_eval_le_one hG1 S.norm_root_le_one)).1 h
  have e1 : ‖(derivative G).eval S.θ‖ = 1 := by
    have h := residue_eval (coeffNormLe_derivative hG1) S.norm_root_le_one
    rw [hredG', ← residue_eval (coeffNormLe_derivative S.g1) S.norm_root_le_one] at h
    have hne : residue ((derivative S.g).eval S.θ) ≠ 0 :=
      (residue_ne_zero_iff_norm_eq_one (norm_eval_le_one (coeffNormLe_derivative S.g1) S.norm_root_le_one)).2 S.gd
    rw [← h] at hne
    exact (residue_ne_zero_iff_norm_eq_one (norm_eval_le_one (coeffNormLe_derivative hG1) S.norm_root_le_one)).1 hne
  obtain ⟨θ', hθ'K1, hθ'0, hθ't⟩ := exists_root_near_of_simple_residue_root S.baseClosureAdjoinRoot S.isClosed_baseClosureAdjoinRoot hGm hGK1 hG1 S.root_mem_baseClosureAdjoinRoot S.norm_root_le_one e0 e1
  have h1' : ‖θ'‖ ≤ 1 := by
    have hdec : θ' = (θ' - S.θ) + S.θ := by ring
    rw [hdec]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hθ't.le S.norm_root_le_one)
  have hres : residue θ' = residue S.θ := (residue_eq_residue_iff h1' S.norm_root_le_one).2 hθ't
  refine ⟨θ', hθ'K1, hθ't, ?_, ?_⟩
  · refine hγ.eval_conjPoly_factor_eq_zero S.liftedDefiningPoly_eq_mul S.coeffNormLe_liftedCofactor (hγ.residuePolynomial_conjPoly_of_norm_sub_lt_one S.coeffNormLe_liftedCofactor hst) ?_ h1' hres hθ'0
    rw [S.map_liftedCofactor]
    exact S.norm_cofactor_eval_root_eq_one.1
  · refine hγ.eval_conjPoly_factor_eq_zero S.liftedDefiningPoly_eq_closureRootFactor_mul S.coeffNormLe_liftedClosureCofactor (hγ.residuePolynomial_conjPoly_of_mem_baseClosure S.coeffNormLe_liftedClosureCofactor S.liftedClosureCofactor_coeff_mem_baseClosure) ?_ h1' hres hθ'0
    rw [S.map_liftedClosureCofactor]
    exact S.norm_closureCofactor_eval_root_eq_one.1

end IsResiduallyTrivialIsometry

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
