import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ExtensionData
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {HH : Subfield K} {θ θ' : K} {μH : HH[X]} {E : HH ≃+* HH}

theorem aeval_mem_sup (HH : Subfield K) (t : K) (P : HH[X]) : aeval t P ∈ HH ⊔ Subfield.closure {t} := by
  rw [← eval_map_sub, eval_eq_sum_range]
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ ?_ _)
  · rw [coeff_map]; exact le_sup_left (a := HH) (P.coeff i).2
  · exact le_sup_right (a := HH) (Subfield.subset_closure (Set.mem_singleton t))

theorem ExtensionData.exists_representative (X : ExtensionData HH θ θ' μH E) {z : K} (hz : z ∈ HH ⊔ Subfield.closure {θ}) :
    ∃ P : HH[X], P.degree < μH.natDegree ∧ aeval θ P = z := by
  obtain ⟨F, hFH, hFd, hFe⟩ := repr_of_root HH (μ := μH.map HH.subtype) (X.mon.map _)
    (map_sub_mem_cohomology HH μH) (by rw [eval_map_sub]; exact X.root) z hz
  obtain ⟨P, hP⟩ := mem_of_lifts hFH
  rw [coe_mapRingHom] at hP
  refine ⟨P, ?_, ?_⟩
  · rw [← hP, degree_map] at hFd; rwa [natDegree_map] at hFd
  · rw [← eval_map_sub, hP, hFe]

theorem ExtensionData.lift_mem (X : ExtensionData HH θ θ' μH E) (P : HH[X]) :
    X.fieldHom P ∈ HH ⊔ Subfield.closure {θ} := by
  rw [X.lift_apply, ← eval_map_sub, eval_eq_sum_range]
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ X.mem' _)
  rw [coeff_map]; exact le_sup_left (a := HH) (Subtype.prop _)

noncomputable def ExtensionData.automorphism (X : ExtensionData HH θ θ' μH E) :
    (HH ⊔ Subfield.closure {θ} : Subfield K) → (HH ⊔ Subfield.closure {θ} : Subfield K) :=
  fun z => ⟨X.fieldHom (Classical.choose (X.exists_representative z.2)), X.lift_mem _⟩

theorem ExtensionData.automorphism_spec (X : ExtensionData HH θ θ' μH E) (P : HH[X]) (hz) :
    X.automorphism ⟨aeval θ P, hz⟩ = ⟨X.fieldHom P, X.lift_mem P⟩ := by
  apply Subtype.ext
  exact X.lift_congr ((Classical.choose_spec (X.exists_representative hz)).2)

theorem ExtensionData.automorphism_residue_spec (X : ExtensionData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K))
    (P : HH[X]) (hP : aeval θ P = (z : K)) : (X.automorphism z : K) = X.fieldHom P := by
  obtain ⟨z, hz⟩ := z
  simp only at hP; subst hP
  rw [X.automorphism_spec]

noncomputable def ExtensionData.automorphismHom (X : ExtensionData HH θ θ' μH E) :
    (HH ⊔ Subfield.closure {θ} : Subfield K) →+* (HH ⊔ Subfield.closure {θ} : Subfield K) where
  toFun := X.automorphism
  map_one' := Subtype.ext (by rw [X.automorphism_residue_spec 1 1 (by simp)]; simp)
  map_mul' z w := by
    obtain ⟨P, -, hP⟩ := X.exists_representative z.2
    obtain ⟨Q, -, hQ⟩ := X.exists_representative w.2
    apply Subtype.ext
    rw [X.automorphism_residue_spec (z * w) (P * Q) (by rw [map_mul, hP, hQ]; rfl), Subfield.coe_mul,
      X.automorphism_residue_spec z P hP, X.automorphism_residue_spec w Q hQ, map_mul]
  map_zero' := Subtype.ext (by rw [X.automorphism_residue_spec 0 0 (by simp)]; simp)
  map_add' z w := by
    obtain ⟨P, -, hP⟩ := X.exists_representative z.2
    obtain ⟨Q, -, hQ⟩ := X.exists_representative w.2
    apply Subtype.ext
    rw [X.automorphism_residue_spec (z + w) (P + Q) (by rw [map_add, hP, hQ]; rfl), Subfield.coe_add,
      X.automorphism_residue_spec z P hP, X.automorphism_residue_spec w Q hQ, map_add]

theorem ExtensionData.automorphismHom_apply (X : ExtensionData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K)) (P : HH[X]) (hP : aeval θ P = (z : K)) :
    (X.automorphismHom z : K) = aeval θ' (P.map E.toRingHom) := X.automorphism_residue_spec z P hP

theorem ExtensionData.norm_automorphismHom (X : ExtensionData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K)) : ‖(X.automorphismHom z : K)‖ = ‖(z : K)‖ := by
  obtain ⟨P, hPd, hP⟩ := X.exists_representative z.2
  rw [X.automorphismHom_apply z P hP]
  have hd' : (P.map E.toRingHom).degree < μH.natDegree := by
    rw [degree_map_eq_of_injective E.toRingHom.injective]; exact hPd
  apply le_antisymm
  · rw [← eval_map_sub, eval_eq_sum_of_degree_lt (by rw [degree_map]; exact hd')]
    refine Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.norm_sum_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow, coeff_map, coeff_map]
    calc ‖((E.toRingHom (P.coeff i) : HH) : K)‖ * ‖θ'‖ ^ i ≤ ‖((E.toRingHom (P.coeff i) : HH) : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) X.le1') (norm_nonneg _)
      _ = ‖(P.coeff i : K)‖ := by rw [mul_one]; exact X.iso _
      _ ≤ ‖(z : K)‖ := by rw [← hP]; exact X.norm_le_one hPd i
  · rw [← hP, ← eval_map_sub, eval_eq_sum_of_degree_lt (by rw [degree_map]; exact hPd)]
    refine Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.norm_sum_le _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul, norm_pow, coeff_map]
    calc ‖(P.coeff i : K)‖ * ‖θ‖ ^ i ≤ ‖(P.coeff i : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) X.le1) (norm_nonneg _)
      _ = ‖((E.toRingHom (P.coeff i) : HH) : K)‖ := by rw [mul_one]; exact (X.iso _).symm
      _ ≤ _ := by
        have := X.norm_sub_le hd' i
        rwa [coeff_map] at this

theorem ExtensionData.automorphismHom_surjective (X : ExtensionData HH θ θ' μH E) : Function.Surjective X.automorphismHom := by
  set H1 := HH ⊔ Subfield.closure {θ}
  set R : Subfield K := X.automorphismHom.fieldRange.map H1.subtype
  have hmemR : ∀ P : HH[X], aeval θ' (P.map E.toRingHom) ∈ R := fun P => by
    refine Subfield.mem_map.2 ⟨X.automorphismHom ⟨aeval θ P, aeval_mem_sup HH θ P⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩, ?_⟩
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

noncomputable def ExtensionData.automorphismEquiv (X : ExtensionData HH θ θ' μH E) :
    (HH ⊔ Subfield.closure {θ} : Subfield K) ≃+* (HH ⊔ Subfield.closure {θ} : Subfield K) :=
  RingEquiv.ofBijective X.automorphismHom ⟨X.automorphismHom.injective, X.automorphismHom_surjective⟩

theorem ExtensionData.extendedAutomorphism_apply (X : ExtensionData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K))
    (P : HH[X]) (hP : aeval θ P = (z : K)) : (X.automorphismEquiv z : K) = aeval θ' (P.map E.toRingHom) :=
  X.automorphismHom_apply z P hP

theorem ExtensionData.norm_extendedAutomorphism (X : ExtensionData HH θ θ' μH E) (z : (HH ⊔ Subfield.closure {θ} : Subfield K)) :
    ‖(X.automorphismEquiv z : K)‖ = ‖(z : K)‖ := X.norm_automorphismHom z

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
