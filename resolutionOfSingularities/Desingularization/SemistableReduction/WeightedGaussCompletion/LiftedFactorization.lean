import Desingularization.SemistableReduction.WeightedGaussCompletion.ResiduallyTrivialIsometry
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem exists_map_subtype_eq_of_coeffsMem (H : Subfield K) {F : K[X]} (hF : CoeffsMem H F) : ∃ FH : H[X], FH.map H.subtype = F := by
  obtain ⟨FH, h⟩ := mem_lifts_of_coeffsMem hF
  rw [coe_mapRingHom] at h
  exact ⟨FH, h⟩

theorem monic_of_monic_map_subtype (H : Subfield K) {FH : H[X]} (h : (FH.map H.subtype).Monic) : FH.Monic := by
  rw [Monic, leadingCoeff_map_of_injective H.subtype_injective] at h
  exact H.subtype_injective (h.trans (map_one _).symm)

variable [CompleteSpace K]

namespace SimpleRootSetup
variable (S : SimpleRootSetup K)

noncomputable def liftedDefiningPoly : S.compositumClosure[X] := Classical.choose (exists_map_subtype_eq_of_coeffsMem S.compositumClosure S.coeffsMem_compositumClosure_definingPoly)
noncomputable def liftedRootFactor : S.compositumClosure[X] := Classical.choose (exists_map_subtype_eq_of_coeffsMem S.compositumClosure S.isUnramifiedFactorization_compositumClosure.2.2.1)
noncomputable def liftedCofactor : S.compositumClosure[X] := Classical.choose (exists_map_subtype_eq_of_coeffsMem S.compositumClosure S.isUnramifiedFactorization_compositumClosure.2.2.2.2.2.2.1)
noncomputable def liftedClosureRootFactor : S.compositumClosure[X] := Classical.choose (exists_map_subtype_eq_of_coeffsMem S.compositumClosure (fun i => S.baseClosure_le_compositumClosure (S.isUnramifiedFactorization_baseClosure.2.2.1 i)))
noncomputable def liftedClosureCofactor : S.compositumClosure[X] :=
  Classical.choose (exists_map_subtype_eq_of_coeffsMem S.compositumClosure (fun i => S.baseClosure_le_compositumClosure (S.isUnramifiedFactorization_baseClosure.2.2.2.2.2.2.1 i)))

theorem map_liftedDefiningPoly : S.liftedDefiningPoly.map S.compositumClosure.subtype = S.g := Classical.choose_spec (exists_map_subtype_eq_of_coeffsMem S.compositumClosure S.coeffsMem_compositumClosure_definingPoly)
theorem map_liftedRootFactor : S.liftedRootFactor.map S.compositumClosure.subtype = S.rootFactor := Classical.choose_spec (exists_map_subtype_eq_of_coeffsMem S.compositumClosure S.isUnramifiedFactorization_compositumClosure.2.2.1)
theorem map_liftedCofactor : S.liftedCofactor.map S.compositumClosure.subtype = S.cofactor :=
  Classical.choose_spec (exists_map_subtype_eq_of_coeffsMem S.compositumClosure S.isUnramifiedFactorization_compositumClosure.2.2.2.2.2.2.1)
theorem map_liftedClosureRootFactor : S.liftedClosureRootFactor.map S.compositumClosure.subtype = S.closureRootFactor :=
  Classical.choose_spec (exists_map_subtype_eq_of_coeffsMem S.compositumClosure (fun i => S.baseClosure_le_compositumClosure (S.isUnramifiedFactorization_baseClosure.2.2.1 i)))
theorem map_liftedClosureCofactor : S.liftedClosureCofactor.map S.compositumClosure.subtype = S.closureCofactor :=
  Classical.choose_spec (exists_map_subtype_eq_of_coeffsMem S.compositumClosure (fun i => S.baseClosure_le_compositumClosure (S.isUnramifiedFactorization_baseClosure.2.2.2.2.2.2.1 i)))

theorem liftedDefiningPoly_eq_mul : S.liftedDefiningPoly = S.liftedRootFactor * S.liftedCofactor := by
  apply map_injective S.compositumClosure.subtype Subtype.val_injective
  rw [Polynomial.map_mul, map_liftedDefiningPoly, map_liftedRootFactor, map_liftedCofactor]
  exact S.isUnramifiedFactorization_compositumClosure.2.2.2.2.2.2.2.2

theorem liftedDefiningPoly_eq_closureRootFactor_mul : S.liftedDefiningPoly = S.liftedClosureRootFactor * S.liftedClosureCofactor := by
  apply map_injective S.compositumClosure.subtype Subtype.val_injective
  rw [Polynomial.map_mul, map_liftedDefiningPoly, map_liftedClosureRootFactor, map_liftedClosureCofactor]
  exact S.isUnramifiedFactorization_baseClosure.2.2.2.2.2.2.2.2

theorem liftedDefiningPoly_coeff_mem_baseClosure (i : ℕ) : (S.liftedDefiningPoly.coeff i : K) ∈ S.baseClosure := by
  have h := S.gH i
  rw [← S.map_liftedDefiningPoly, coeff_map] at h
  exact h

theorem liftedClosureRootFactor_coeff_mem_baseClosure (i : ℕ) : (S.liftedClosureRootFactor.coeff i : K) ∈ S.baseClosure := by
  have h := S.isUnramifiedFactorization_baseClosure.2.2.1 i
  rw [← S.map_liftedClosureRootFactor, coeff_map] at h
  exact h

theorem liftedClosureCofactor_coeff_mem_baseClosure (i : ℕ) : (S.liftedClosureCofactor.coeff i : K) ∈ S.baseClosure := by
  have h := S.isUnramifiedFactorization_baseClosure.2.2.2.2.2.2.1 i
  rw [← S.map_liftedClosureCofactor, coeff_map] at h
  exact h

end SimpleRootSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
