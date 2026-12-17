import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MonomialSpanningFamilies
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace StableFields

theorem map_sum_smul_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (a : Fin n → R) (T : Matrix (Fin n) (Fin n) R) :
    (∑ i : Fin n, a i • T ^ (i : ℕ)).map φ = ∑ i : Fin n, φ (a i) • (T.map φ) ^ (i : ℕ) := by
  have h := map_sum φ.mapMatrix (fun i : Fin n => a i • T ^ (i : ℕ)) Finset.univ
  rw [RingHom.mapMatrix_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, ← Matrix.map_pow]
  ext j k; simp [Matrix.map_apply]

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem mem_adjoin_and_residue_isRoot_of_norm_eq_one [CompleteSpace Ω] [IsAlgClosed Ω] (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hs1 : ∀ i, ‖s i‖ ≤ 1)
    {t : Ω} {G : Polynomial (MvPolynomial (Fin e) K₀)} (hGm : G.Monic) (hn0 : 0 < G.natDegree)
    (ht : (G.map (MvPolynomial.aeval s).toRingHom).eval t = 0)
    (hγ : LinearIndependent (adjoinClosure K₀ s) (fun k : Fin G.natDegree => t ^ (k : ℕ)))
    (hti : IsIntegral (adjoinClosure K₀ s) t) {cG : ℕ} (hcG : ∀ k, (G.coeff k).totalDegree ≤ cG) {m : ℕ}
    (y : Ω) (hy : y ∈ Submodule.span K₀ (Set.range (monomialSpanningFamily s t m G.natDegree))) (hy1 : ‖y‖ = 1) :
    y ∈ (adjoinClosure K₀ s)⟮t⟯ ∧ ∃ g : Polynomial (MvPolynomial (Fin e) (residueSubfield K₀)), g.Monic ∧
      g.eval₂ (MvPolynomial.aeval (residueVector s)).toRingHom (residue y) = 0 ∧
      ∀ i, (g.coeff i).totalDegree ≤ (g.natDegree - i) * (m + G.natDegree * cG) := by
  classical
  set n := G.natDegree with hn
  set Kc := adjoinClosure K₀ s
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₀).1 hy
  set a : Fin n → MvPolynomial (Fin e) K₀ :=
    fun i => ∑ I : exponentsTotalDegreeLE e m, MvPolynomial.monomial (I : Fin e →₀ ℕ) (c (I, i))
  have ha_deg : ∀ i, (a i).totalDegree ≤ m := by
    intro i
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun I _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (mem_exponentsTotalDegreeLE.1 I.2)
  set φ : MvPolynomial (Fin e) K₀ →+* Ω := (MvPolynomial.aeval s).toRingHom
  have hy' : y = ∑ i : Fin n, φ (a i) * t ^ (i : ℕ) := by
    rw [← hc, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [φ, a, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.aeval_monomial, smul_eq_coe_mul (K₀ := K₀), monomialSpanningFamily, Finsupp.prod]
    change _ = (c (I, i) : Ω) * _ * _
    ring
  set γ : Fin n → Ω := fun k => t ^ (k : ℕ)
  set T := companionMatrix G n
  set A := ∑ i : Fin n, a i • T ^ (i : ℕ)
  have hT : (T.map φ) *ᵥ γ = t • γ := companionMatrix_mulVec_powers_eq_smul φ hGm rfl t ht
  have hA : (A.map φ) *ᵥ γ = y • γ := by
    rw [map_sum_smul_pow, sum_mulVec, hy', Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, pow_mulVec_eq_pow_smul_of_mulVec_eq_smul _ γ t hT, smul_smul]
  set A₀ := A.map (evalAdjoinClosure K₀ s)
  have hAA : A₀.map (algebraMap Kc Ω) = A.map φ := by
    rw [Matrix.map_map]; congr 1; exact congrArg DFunLike.coe (algebraMap_comp_evalAdjoinClosure (K₀ := K₀) (s := s))
  have hymem : y ∈ Kc⟮t⟯ := by
    rw [hy']
    refine sum_mem fun i _ => mul_mem ?_ (pow_mem (mem_adjoin_simple_self Kc t) _)
    have : φ (a i) = algebraMap Kc Ω (evalAdjoinClosure K₀ s (a i)) := (coe_evalAdjoinClosure (a i)).symm
    rw [this]; exact IntermediateField.algebraMap_mem (Kc⟮t⟯) _
  haveI := IntermediateField.adjoin.finiteDimensional hti
  have hyi : IsIntegral Kc y := by
    have : IsIntegral Kc (⟨y, hymem⟩ : Kc⟮t⟯) := Algebra.IsIntegral.isIntegral _
    exact (isIntegral_algHom_iff (Kc⟮t⟯).val Subtype.val_injective).2 this
  letI := nontriviallyNormedFieldSubfield Kc (exists_one_lt_norm_mem_adjoinClosure honto)
  haveI : CompleteSpace Kc := isClosed_adjoinClosure.completeSpace_coe
  haveI : IsUltrametricDist Kc := ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : Ω) b c⟩
  have hcoef1 := norm_charpoly_coeff_le_one_of_mulVec_eq_smul (K := Kc) A₀ γ hγ y hyi hy1.le (by rw [hAA]; exact hA)
  rw [hAA, Matrix.charpoly_map] at hcoef1
  set χ := A.charpoly
  have hχ1 : ∀ i, HasCoeffsNormLeOne K₀ (χ.coeff i) := by
    intro i I
    have := hcoef1 i
    rw [coeff_map] at this
    exact (PowerSpanApproximation.norm_coeff_le_norm_aeval hG _ I).trans this
  have hCH : (χ.map φ).eval y = 0 := by
    have h0 := aeval_mulVec_of_mulVec_eq_smul (R := Ω) (A.map φ) γ y hA (A.map φ).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at h0
    have := congrFun h0 ⟨0, hn0⟩
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, γ, pow_zero, mul_one] at this
    rw [coe_aeval_eq_eval] at this
    exact this.symm
  have hχm : χ.Monic := Matrix.charpoly_monic A
  have hχn : χ.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hχdeg : ∀ i, (χ.coeff i).totalDegree ≤ (n - i) * (m + n * cG) :=
    totalDegree_charpoly_coeff_le A (fun j k => totalDegree_sum_smul_pow_le T (totalDegree_companionMatrix_le G n cG hcG) a ha_deg j k)
  have hev : y ^ n + ∑ i : Fin n, φ (χ.coeff i) * y ^ (i : ℕ) = 0 := by
    rw [← hCH, eval_eq_sum_range, hχm.natDegree_map, hχn, Finset.sum_range_succ, coeff_map,
      ← hχn, hχm.coeff_natDegree, map_one, one_mul, hχn, add_comm]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => φ (χ.coeff i) * y ^ i) n]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_map]
  have hyp : ∀ k : ℕ, ‖y ^ k‖ ≤ 1 := fun k => by rw [norm_pow, hy1, one_pow]
  have hφ1 : ∀ i, ‖φ (χ.coeff i)‖ ≤ 1 := fun i => norm_aeval_le_one_of_hasCoeffsNormLeOne K₀ hs1 (hχ1 i)
  have hterm : ∀ i : Fin n, ‖φ (χ.coeff i) * y ^ (i : ℕ)‖ ≤ 1 := fun i => by
    rw [norm_mul]; exact mul_le_one₀ (hφ1 i) (norm_nonneg _) (hyp i)
  refine ⟨hymem, X ^ n + ∑ i : Fin n, C (reduction K₀ (χ.coeff i)) * X ^ (i : ℕ), monic_X_pow_add_sum_C_mul_X_pow n _, ?_, ?_⟩
  · rw [eval₂_eq_eval_map, eval_map_X_pow_add_sum_C_mul_X_pow]
    have h1 := congrArg residue hev
    rw [residue_zero, residue_add (hyp n) (norm_sum_le_one _ _ fun i _ => hterm i), residue_pow hy1.le,
      residue_sum _ _ fun i _ => hterm i] at h1
    rw [← h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul (hφ1 i) (hyp i), residue_pow hy1.le]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ]
    rw [residue_aeval K₀ hs1 (hχ1 i)]; rfl
  · intro i
    rw [natDegree_X_pow_add_sum_C_mul_X_pow_eq, coeff_X_pow_add_sum_C_mul_X_pow]
    by_cases hin : i = n
    · subst hin; simp
    · rw [if_neg hin, zero_add]
      split_ifs with hlt
      · exact (totalDegree_reduction_le K₀ _).trans (hχdeg i)
      · simp

end StableFields
end Desingularization.SemistableReduction.AlgClosedValuedFields
