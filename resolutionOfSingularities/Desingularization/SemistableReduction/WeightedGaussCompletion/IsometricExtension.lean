import Desingularization.SemistableReduction.WeightedGaussCompletion.ConjugatePolynomial
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {S : SimpleRootSetup K} {γ : S.compositum ≃+* S.compositum} (hγ : IsResiduallyTrivialIsometry S γ)

namespace IsResiduallyTrivialIsometry
include hγ

theorem coeffsMem_conjPoly (P : S.compositumClosure[X]) : CoeffsMem S.compositumClosure (hγ.conjPoly P) := fun i => by rw [coeff_conjPoly]; exact Subtype.prop _

theorem exists_isometric_extension (hst : ∀ i, ‖(hγ.extension (S.liftedCofactor.coeff i) : K) - S.liftedCofactor.coeff i‖ < 1) :
    ∃ σ : S.compositumClosureAdjoinRoot ≃+* S.compositumClosureAdjoinRoot, (∀ z, ‖(σ z : K)‖ = ‖(z : K)‖) ∧
      (∀ (z : S.compositumClosureAdjoinRoot) (hz : (z : K) ∈ S.compositum), (σ z : K) = γ ⟨z, hz⟩) ∧
      (∀ z : S.compositumClosureAdjoinRoot, (z : K) ∈ S.baseClosureAdjoinRoot → (σ z : K) ∈ S.baseClosureAdjoinRoot ∧ (σ.symm z : K) ∈ S.baseClosureAdjoinRoot) ∧
      (∀ z : S.compositumClosureAdjoinRoot, (z : K) ∈ S.baseClosureAdjoinRoot → ‖(z : K)‖ ≤ 1 → ‖(σ z : K) - z‖ < 1) := by
  obtain ⟨θ', hθ'K1, hθ't, hr, hrc⟩ := hγ.exists_conj_root_near_root hst
  have h1' : ‖θ'‖ ≤ 1 := by
    have : θ' = (θ' - S.θ) + S.θ := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hθ't.le S.norm_root_le_one)
  have hres : residue θ' = residue S.θ := (residue_eq_residue_iff h1' S.norm_root_le_one).2 hθ't
  have hμm : S.liftedRootFactor.Monic := monic_of_monic_map_subtype S.compositumClosure (S.map_liftedRootFactor ▸ S.isUnramifiedFactorization_compositumClosure.1)
  have hμd : S.liftedRootFactor.natDegree = (minpoly (residueSubfield S.compositumClosure) (residue S.θ)).natDegree := by
    rw [← S.isUnramifiedFactorization_compositumClosure.2.1, ← S.map_liftedRootFactor, natDegree_map]
  have hcjd : (hγ.conjPoly S.liftedRootFactor).natDegree = (minpoly (residueSubfield S.compositumClosure) (residue S.θ)).natDegree := by
    rw [← hμd, IsResiduallyTrivialIsometry.conjPoly, natDegree_map, natDegree_map_eq_of_injective hγ.extension.injective]
  have hmem : S.θ ∈ S.compositumClosure ⊔ Subfield.closure {θ'} :=
    mem_sup_closure_of_residue_eq S.compositumClosure (isClosed_topologicalClosure _) S.isIntegral_residue_root_compositumClosure.1 S.isUnramifiedFactorization_compositumClosure.1 S.isUnramifiedFactorization_compositumClosure.2.2.1 S.isUnramifiedFactorization_compositumClosure.2.2.2.1
      S.isUnramifiedFactorization_compositumClosure.2.2.2.2.1 S.norm_cofactor_eval_root_eq_one.2 (hγ.monic_conjPoly hμm) (hγ.coeffsMem_conjPoly _) hr hcjd S.norm_root_le_one h1' hres
  have X : ConjugateRootData S.compositumClosure S.θ θ' S.liftedRootFactor hγ.extension :=
    { int := S.isIntegral_residue_root_compositumClosure.1, mon := hμm, deg := hμd
      root := by rw [← eval_map_subtype_eq_aeval, S.map_liftedRootFactor]; exact S.isUnramifiedFactorization_compositumClosure.2.2.2.2.1
      root' := by rw [← hγ.eval_conjPoly]; exact hr
      le1 := S.norm_root_le_one, le1' := h1', res' := hres, iso := hγ.norm_extension
      mem' := S.baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot hθ'K1, mem := hmem }
  have hrepKc : ∀ z ∈ S.baseClosureAdjoinRoot, ∃ FH : S.compositumClosure[X], (∀ i, (FH.coeff i : K) ∈ S.baseClosure) ∧
      (FH.map S.compositumClosure.subtype).degree < (minpoly (residueSubfield S.baseClosure) (residue S.θ)).natDegree ∧
      aeval S.θ FH = z := by
    intro z hz
    obtain ⟨F, hFH, hFd, hFe⟩ := exists_eval_eq_of_mem_adjoin_root S.baseClosure S.isUnramifiedFactorization_baseClosure.1 S.isUnramifiedFactorization_baseClosure.2.2.1 S.isUnramifiedFactorization_baseClosure.2.2.2.2.1 z hz
    obtain ⟨FH, hFH'⟩ := exists_map_subtype_eq_of_coeffsMem S.compositumClosure (fun i => S.baseClosure_le_compositumClosure (hFH i))
    refine ⟨FH, fun i => ?_, ?_, ?_⟩
    · have := hFH i; rw [← hFH', coeff_map] at this; exact this
    · rw [hFH', ← S.isUnramifiedFactorization_baseClosure.2.1]; exact hFd
    · rw [← eval_map_subtype_eq_aeval, hFH', hFe]
  refine ⟨X.automorphism, X.norm_automorphism, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩, fun z hz hz1 => ?_⟩
  · have e := X.automorphism_apply z (C ⟨z, S.compositum_le_compositumClosure hz⟩) (by rw [aeval_C]; rfl)
    rw [e, Polynomial.map_C, aeval_C]
    exact hγ.extension_inclusion ⟨z, hz⟩
  · obtain ⟨FH, hFc, -, hFe⟩ := hrepKc z hz
    rw [X.automorphism_apply z FH hFe, ← hγ.eval_conjPoly]
    exact eval_mem_of_coeffsMem (fun i => S.baseClosure_le_baseClosureAdjoinRoot (hγ.coeffsMem_baseClosure_conjPoly hFc i)) hθ'K1
  · set σ := X.automorphism
    set R : Subfield K := ((S.baseClosureAdjoinRoot.comap S.compositumClosureAdjoinRoot.subtype).map σ.toRingHom).map S.compositumClosureAdjoinRoot.subtype
    have hmemR : ∀ w : S.compositumClosureAdjoinRoot, (w : K) ∈ S.baseClosureAdjoinRoot → (σ w : K) ∈ R := fun w hw =>
      Subfield.mem_map.2 ⟨σ w, Subfield.mem_map.2 ⟨w, hw, rfl⟩, rfl⟩
    have hKcR : S.baseClosure ≤ R := fun c hc => by
      set e := hγ.extension.symm ⟨c, S.baseClosure_le_compositumClosure hc⟩
      have heKc : (e : K) ∈ S.baseClosure := hγ.extension_symm_mem_baseClosure _ hc
      have h := hmemR ⟨e, S.compositumClosure_le_compositumClosureAdjoinRoot e.2⟩ (S.baseClosure_le_baseClosureAdjoinRoot heKc)
      rwa [X.automorphism_apply _ (C e) (by rw [aeval_C]; rfl), Polynomial.map_C, aeval_C,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h
    have hθ'R : θ' ∈ R := by
      have h := hmemR ⟨S.θ, S.baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot S.root_mem_baseClosureAdjoinRoot⟩ S.root_mem_baseClosureAdjoinRoot
      rwa [X.automorphism_apply _ Polynomial.X (by rw [aeval_X]), Polynomial.map_X, aeval_X] at h
    have hμcm : S.liftedClosureRootFactor.Monic := monic_of_monic_map_subtype S.compositumClosure (S.map_liftedClosureRootFactor ▸ S.isUnramifiedFactorization_baseClosure.1)
    have hcjc : (hγ.conjPoly S.liftedClosureRootFactor).natDegree = (minpoly (residueSubfield S.baseClosure) (residue S.θ)).natDegree := by
      rw [← S.isUnramifiedFactorization_baseClosure.2.1, ← S.map_liftedClosureRootFactor, IsResiduallyTrivialIsometry.conjPoly, natDegree_map, natDegree_map, natDegree_map]
    have hθc : S.θ ∈ S.baseClosure ⊔ Subfield.closure {θ'} :=
      mem_sup_closure_of_residue_eq S.baseClosure (isClosed_topologicalClosure _) S.isIntegral_residue_root_baseClosure.1 S.isUnramifiedFactorization_baseClosure.1 S.isUnramifiedFactorization_baseClosure.2.2.1 S.isUnramifiedFactorization_baseClosure.2.2.2.1
        S.isUnramifiedFactorization_baseClosure.2.2.2.2.1 S.norm_closureCofactor_eval_root_eq_one.2 (hγ.monic_conjPoly hμcm) (hγ.coeffsMem_baseClosure_conjPoly S.liftedClosureRootFactor_coeff_mem_baseClosure) hrc hcjc S.norm_root_le_one h1' hres
    have h2 : S.baseClosure ⊔ Subfield.closure {θ'} ≤ R :=
      sup_le hKcR (Subfield.closure_le.2 (Set.singleton_subset_iff.2 hθ'R))
    have h3 : S.baseClosureAdjoinRoot ≤ R := sup_le hKcR (Subfield.closure_le.2 (Set.singleton_subset_iff.2 (h2 hθc)))
    obtain ⟨y, hy, hyz⟩ := Subfield.mem_map.1 (h3 hz)
    obtain ⟨w, hw, rfl⟩ := Subfield.mem_map.1 hy
    have : σ.symm z = w := by
      rw [RingEquiv.symm_apply_eq]; exact Subtype.ext hyz.symm
    rw [this]; exact hw
  · obtain ⟨FH, hFc, hFd, hFe⟩ := hrepKc z hz
    have hsm : CoeffNormLe (FH.map S.compositumClosure.subtype) 1 := fun i => by
      have := norm_coeff_le_norm_eval S.baseClosure S.isIntegral_residue_root_baseClosure.1 S.norm_root_le_one rfl (F := FH.map S.compositumClosure.subtype)
        (fun j => by rw [coeff_map]; exact hFc j) hFd i
      rw [eval_map_subtype_eq_aeval, hFe] at this; exact this.trans hz1
    have hσz : (X.automorphism z : K) = (hγ.conjPoly FH).eval θ' := by rw [X.automorphism_apply z FH hFe, hγ.eval_conjPoly]
    have hn : ‖(X.automorphism z : K)‖ ≤ 1 := by rw [X.norm_automorphism]; exact hz1
    rw [← residue_eq_residue_iff hn hz1, hσz, residue_eval (hγ.coeffNormLe_conjPoly hsm) h1', hγ.residuePolynomial_conjPoly_of_mem_baseClosure hsm hFc, hres,
      ← residue_eval hsm S.norm_root_le_one, eval_map_subtype_eq_aeval, hFe]

end IsResiduallyTrivialIsometry

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
