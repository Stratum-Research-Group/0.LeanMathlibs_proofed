import Desingularization.SemistableReduction.WeightedGaussCompletion.ConjugateRootData
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {HH : Subfield K} {θ θ' : K} {μH : HH[X]} {E : HH ≃+* HH}

theorem aeval_mem_sup_closure_singleton (HH : Subfield K) (t : K) (P : HH[X]) : aeval t P ∈ HH ⊔ Subfield.closure {t} := by
  rw [← eval_map_subtype_eq_aeval, eval_eq_sum_range]
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ ?_ _)
  · rw [coeff_map]; exact le_sup_left (a := HH) (P.coeff i).2
  · exact le_sup_right (a := HH) (Subfield.subset_closure (Set.mem_singleton t))

theorem ConjugateRootData.exists_degree_lt_aeval_eq (X : ConjugateRootData HH θ θ' μH E) {z : K} (hz : z ∈ HH ⊔ Subfield.closure {θ}) :
    ∃ P : HH[X], P.degree < μH.natDegree ∧ aeval θ P = z := by
  obtain ⟨F, hFH, hFd, hFe⟩ := exists_eval_eq_of_mem_adjoin_root HH (μ := μH.map HH.subtype) (X.mon.map _)
    (coeffsMem_map_subfield_subtype HH μH) (by rw [eval_map_subtype_eq_aeval]; exact X.root) z hz
  obtain ⟨P, hP⟩ := mem_lifts_of_coeffsMem hFH
  rw [coe_mapRingHom] at hP
  refine ⟨P, ?_, ?_⟩
  · rw [← hP, degree_map] at hFd; rwa [natDegree_map] at hFd
  · rw [← eval_map_subtype_eq_aeval, hP, hFe]

theorem ConjugateRootData.evalConjHom_mem_sup (X : ConjugateRootData HH θ θ' μH E) (P : HH[X]) :
    X.evalConjHom P ∈ HH ⊔ Subfield.closure {θ} := by
  rw [X.evalConjHom_apply, ← eval_map_subtype_eq_aeval, eval_eq_sum_range]
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ X.mem' _)
  rw [coeff_map]; exact le_sup_left (a := HH) (Subtype.prop _)

noncomputable def ConjugateRootData.automorphismFun (X : ConjugateRootData HH θ θ' μH E) :
    (HH ⊔ Subfield.closure {θ} : Subfield K) → (HH ⊔ Subfield.closure {θ} : Subfield K) :=
  fun z => ⟨X.evalConjHom (Classical.choose (X.exists_degree_lt_aeval_eq z.2)), X.evalConjHom_mem_sup _⟩

theorem ConjugateRootData.automorphismFun_mk_aeval (X : ConjugateRootData HH θ θ' μH E) (P : HH[X]) (hz) :
    X.automorphismFun ⟨aeval θ P, hz⟩ = ⟨X.evalConjHom P, X.evalConjHom_mem_sup P⟩ := by
  apply Subtype.ext
  exact X.evalConjHom_eq_of_aeval_eq ((Classical.choose_spec (X.exists_degree_lt_aeval_eq hz)).2)

theorem ConjugateRootData.automorphismFun_eq_evalConjHom (X : ConjugateRootData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K))
    (P : HH[X]) (hP : aeval θ P = (z : K)) : (X.automorphismFun z : K) = X.evalConjHom P := by
  obtain ⟨z, hz⟩ := z
  simp only at hP; subst hP
  rw [X.automorphismFun_mk_aeval]

noncomputable def ConjugateRootData.automorphismHom (X : ConjugateRootData HH θ θ' μH E) :
    (HH ⊔ Subfield.closure {θ} : Subfield K) →+* (HH ⊔ Subfield.closure {θ} : Subfield K) where
  toFun := X.automorphismFun
  map_one' := Subtype.ext (by rw [X.automorphismFun_eq_evalConjHom 1 1 (by simp)]; simp)
  map_mul' z w := by
    obtain ⟨P, -, hP⟩ := X.exists_degree_lt_aeval_eq z.2
    obtain ⟨Q, -, hQ⟩ := X.exists_degree_lt_aeval_eq w.2
    apply Subtype.ext
    rw [X.automorphismFun_eq_evalConjHom (z * w) (P * Q) (by rw [map_mul, hP, hQ]; rfl), Subfield.coe_mul,
      X.automorphismFun_eq_evalConjHom z P hP, X.automorphismFun_eq_evalConjHom w Q hQ, map_mul]
  map_zero' := Subtype.ext (by rw [X.automorphismFun_eq_evalConjHom 0 0 (by simp)]; simp)
  map_add' z w := by
    obtain ⟨P, -, hP⟩ := X.exists_degree_lt_aeval_eq z.2
    obtain ⟨Q, -, hQ⟩ := X.exists_degree_lt_aeval_eq w.2
    apply Subtype.ext
    rw [X.automorphismFun_eq_evalConjHom (z + w) (P + Q) (by rw [map_add, hP, hQ]; rfl), Subfield.coe_add,
      X.automorphismFun_eq_evalConjHom z P hP, X.automorphismFun_eq_evalConjHom w Q hQ, map_add]

theorem ConjugateRootData.automorphismHom_apply (X : ConjugateRootData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K)) (P : HH[X]) (hP : aeval θ P = (z : K)) :
    (X.automorphismHom z : K) = aeval θ' (P.map E.toRingHom) := X.automorphismFun_eq_evalConjHom z P hP

theorem ConjugateRootData.norm_automorphismHom (X : ConjugateRootData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K)) : ‖(X.automorphismHom z : K)‖ = ‖(z : K)‖ := by
  obtain ⟨P, hPd, hP⟩ := X.exists_degree_lt_aeval_eq z.2
  rw [X.automorphismHom_apply z P hP]
  have hd' : (P.map E.toRingHom).degree < μH.natDegree := by
    rw [degree_map_eq_of_injective E.toRingHom.injective]; exact hPd
  apply le_antisymm
  · rw [← eval_map_subtype_eq_aeval, eval_eq_sum_range_of_degree_lt (by rw [degree_map]; exact hd')]
    refine norm_sum_le_of_norm_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow, coeff_map, coeff_map]
    calc ‖((E.toRingHom (P.coeff i) : HH) : K)‖ * ‖θ'‖ ^ i ≤ ‖((E.toRingHom (P.coeff i) : HH) : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) X.le1') (norm_nonneg _)
      _ = ‖(P.coeff i : K)‖ := by rw [mul_one]; exact X.iso _
      _ ≤ ‖(z : K)‖ := by rw [← hP]; exact X.norm_coeff_le_norm_aeval_root hPd i
  · rw [← hP, ← eval_map_subtype_eq_aeval, eval_eq_sum_range_of_degree_lt (by rw [degree_map]; exact hPd)]
    refine norm_sum_le_of_norm_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow, coeff_map]
    calc ‖(P.coeff i : K)‖ * ‖θ‖ ^ i ≤ ‖(P.coeff i : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) X.le1) (norm_nonneg _)
      _ = ‖((E.toRingHom (P.coeff i) : HH) : K)‖ := by rw [mul_one]; exact (X.iso _).symm
      _ ≤ _ := by
        have := X.norm_coeff_le_norm_aeval_conjRoot hd' i
        rwa [coeff_map] at this

theorem ConjugateRootData.automorphismHom_surjective (X : ConjugateRootData HH θ θ' μH E) : Function.Surjective X.automorphismHom := by
  set H1 := HH ⊔ Subfield.closure {θ}
  set R : Subfield K := X.automorphismHom.fieldRange.map H1.subtype
  have hmemR : ∀ P : HH[X], aeval θ' (P.map E.toRingHom) ∈ R := fun P => by
    refine Subfield.mem_map.2 ⟨X.automorphismHom ⟨aeval θ P, aeval_mem_sup_closure_singleton HH θ P⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, ?_⟩
    exact X.automorphismHom_apply _ P rfl
  have hHH : HH ≤ R := fun c hc => by
    have := hmemR (C (E.symm ⟨c, hc⟩))
    rwa [Polynomial.map_C, aeval_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at this
  have hθ' : θ' ∈ R := by
    have := hmemR (Polynomial.X : HH[X])
    rwa [Polynomial.map_X, aeval_X] at this
  have h1 : HH ⊔ Subfield.closure {θ'} ≤ R :=
    sup_le hHH (Subfield.closure_le.2 (Set.singleton_subset_iff.2 hθ'))
  have h2 : H1 ≤ R := sup_le hHH (Subfield.closure_le.2 (Set.singleton_subset_iff.2 (h1 X.mem)))
  intro w
  obtain ⟨y, hy, hyw⟩ := Subfield.mem_map.1 (h2 w.2)
  obtain ⟨z, rfl⟩ := RingHom.mem_fieldRange.1 hy
  exact ⟨z, Subtype.ext hyw⟩

noncomputable def ConjugateRootData.automorphism (X : ConjugateRootData HH θ θ' μH E) :
    (HH ⊔ Subfield.closure {θ} : Subfield K) ≃+* (HH ⊔ Subfield.closure {θ} : Subfield K) :=
  RingEquiv.ofBijective X.automorphismHom ⟨X.automorphismHom.injective, X.automorphismHom_surjective⟩

theorem ConjugateRootData.automorphism_apply (X : ConjugateRootData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K))
    (P : HH[X]) (hP : aeval θ P = (z : K)) : (X.automorphism z : K) = aeval θ' (P.map E.toRingHom) :=
  X.automorphismHom_apply z P hP

theorem ConjugateRootData.norm_automorphism (X : ConjugateRootData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K)) :
    ‖(X.automorphism z : K)‖ = ‖(z : K)‖ := X.norm_automorphismHom z

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
