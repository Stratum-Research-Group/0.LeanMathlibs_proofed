import Desingularization.SemistableReduction.WeightedGaussCompletion.IsometricExtension
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

theorem setOf_monic_dvd_finite {k : Type u} [Field k] (f : k[X]) (hf : f ≠ 0) :
    {d : k[X] | d.Monic ∧ d ∣ f}.Finite := by
  classical
  have hsub : {d : k[X] | d.Monic ∧ d ∣ f} ⊆
      (fun s : Multiset k[X] => s.prod) '' ((UniqueFactorizationMonoid.normalizedFactors f).powerset.toFinset :
        Set (Multiset k[X])) := by
    rintro d ⟨hm, hd⟩
    have hd0 : d ≠ 0 := hm.ne_zero
    refine ⟨UniqueFactorizationMonoid.normalizedFactors d, ?_, ?_⟩
    · rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
      exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hd0 hf).1 hd
    · show (UniqueFactorizationMonoid.normalizedFactors d).prod = d
      rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hd0, hm.normalize_eq_self]
  exact (Set.Finite.image _ (Finset.finite_toSet _)).subset hsub

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem SimpleRootSetup.monic_cofactor (S : SimpleRootSetup K) : S.cofactor.Monic :=
  Monic.of_mul_monic_left S.isUnramifiedFactorization_compositumClosure.1 (S.isUnramifiedFactorization_compositumClosure.2.2.2.2.2.2.2.2 ▸ S.chartGerm)

theorem SimpleRootSetup.monic_liftedCofactor (S : SimpleRootSetup K) : S.liftedCofactor.Monic := monic_of_monic_map_subtype S.compositumClosure (S.map_liftedCofactor ▸ S.monic_cofactor)

theorem SimpleRootSetup.coeffNormLe_liftedRootFactor (S : SimpleRootSetup K) : CoeffNormLe (S.liftedRootFactor.map S.compositumClosure.subtype) 1 := S.map_liftedRootFactor ▸ S.isUnramifiedFactorization_compositumClosure.2.2.2.1

namespace IsResiduallyTrivialIsometry
variable {S : SimpleRootSetup K} {γ : S.compositum ≃+* S.compositum} (hγ : IsResiduallyTrivialIsometry S γ)

noncomputable def reducedConjCofactor : (Desingularization.NonarchimedeanAnalysis.NormResidueField K)[X] := residuePolynomial (hγ.conjPoly S.liftedCofactor)

include hγ in
theorem reducedConjCofactor_monic_dvd : hγ.reducedConjCofactor ∈ {d : (Desingularization.NonarchimedeanAnalysis.NormResidueField K)[X] | d.Monic ∧ d ∣ residuePolynomial S.g} := by
  refine ⟨(residuePolynomial_monic_of_monic (hγ.monic_conjPoly S.monic_liftedCofactor)).1, ⟨residuePolynomial (hγ.conjPoly S.liftedRootFactor), ?_⟩⟩
  rw [← S.map_liftedDefiningPoly, ← hγ.residuePolynomial_conjPoly_of_mem_baseClosure S.coeffNormLe_liftedDefiningPoly S.liftedDefiningPoly_coeff_mem_baseClosure, S.liftedDefiningPoly_eq_mul, hγ.conjPoly_mul,
    residuePolynomial_mul (hγ.coeffNormLe_conjPoly S.coeffNormLe_liftedRootFactor) (hγ.coeffNormLe_conjPoly S.coeffNormLe_liftedCofactor), mul_comm]; rfl

theorem extension_trans_symm {γ' : S.compositum ≃+* S.compositum} (hγ' : IsResiduallyTrivialIsometry S γ') (hδ : IsResiduallyTrivialIsometry S (γ.trans γ'.symm)) :
    hδ.extension = hγ.extension.trans hγ'.extension.symm := by
  have h := topologicalClosure_ext_of_continuous S.compositum hδ.continuous_extension (hγ'.continuous_extension_symm.comp hγ.continuous_extension) fun a => by
    apply Subtype.ext
    change (hδ.extension _ : K) = (hγ'.extension.symm (hγ.extension _) : K)
    rw [hδ.extension_inclusion]
    have e : hγ.extension (Subfield.inclusion (le_topologicalClosure S.compositum) a) = Subfield.inclusion (le_topologicalClosure S.compositum) (γ a) :=
      Subtype.ext (hγ.extension_inclusion a)
    rw [e, hγ'.extension_symm_inclusion_compositum]; rfl
  exact RingEquiv.ext fun z => congrFun h z

theorem norm_extension_sub_lt_one_of_reducedConjCofactor_eq {γ' : S.compositum ≃+* S.compositum} (hγ' : IsResiduallyTrivialIsometry S γ') (hδ : IsResiduallyTrivialIsometry S (γ.trans γ'.symm))
    (h : hγ.reducedConjCofactor = hγ'.reducedConjCofactor) : ∀ i, ‖(hδ.extension (S.liftedCofactor.coeff i) : K) - S.liftedCofactor.coeff i‖ < 1 := by
  intro i
  have hc : ‖(S.liftedCofactor.coeff i : K)‖ ≤ 1 := by have := S.coeffNormLe_liftedCofactor i; rwa [coeff_map] at this
  have e := congrArg (fun P => P.coeff i) h
  simp only [reducedConjCofactor, coeff_residuePolynomial, coeff_conjPoly] at e
  have h1 := (residue_eq_residue_iff (by rw [hγ.norm_extension]; exact hc) (by rw [hγ'.norm_extension]; exact hc)).1 e
  rw [hγ.extension_trans_symm hγ' hδ, RingEquiv.trans_apply]
  have : (hγ'.extension.symm (hγ.extension (S.liftedCofactor.coeff i)) : K) - S.liftedCofactor.coeff i =
      (hγ'.extension.symm (hγ.extension (S.liftedCofactor.coeff i) - hγ'.extension (S.liftedCofactor.coeff i)) : K) := by
    rw [map_sub, RingEquiv.symm_apply_apply, Subfield.coe_sub]
  rw [this, hγ'.norm_extension_symm, Subfield.coe_sub]; exact h1

end IsResiduallyTrivialIsometry

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
