import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ShiftedMonomialProducts
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood

section
variable {j : ℕ} {P : Type u} [NormedField P]

noncomputable def taylor : GlobalFrames.series j P →+* MvPowerSeries (Fin j) (GlobalFrames.series j P) :=
  curve.comp (shift : GlobalFrames.series j P →ₐ[P] MvPowerSeries (Fin j ⊕ Fin j) P).toRingHom

lemma coeff_coeff_taylor (f : GlobalFrames.series j P) (K I : Fin j →₀ ℕ) :
    coeff I (coeff K (taylor f)) = (∏ s, (((I s + K s).choose (K s) : ℕ) : P)) * coeff (I + K) f := by
  show coeff I (coeff K (curve (shift f))) = _
  rw [coeff_coeff_curry, coeff_shift]

lemma constantCoeff_taylor (f : GlobalFrames.series j P) : constantCoeff (taylor f) = f := by
  ext I; rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_taylor]; simp

lemma coeff_single_taylor (f : GlobalFrames.series j P) (b : Fin j) :
    coeff (Finsupp.single b 1) (taylor f) = pairing b f := by
  classical
  ext I; rw [coeff_coeff_taylor, SeriesComposition.coeff_pderiv]
  congr 1
  rw [Finset.prod_eq_single b]
  · simp
  · intro s _ hs; simp [Finsupp.single_apply, Ne.symm hs]
  · simp

lemma taylor_C (c : P) : taylor (C c : GlobalFrames.series j P) = C (C c) := by
  classical
  ext K I
  rw [coeff_coeff_taylor, coeff_C, coeff_C]
  by_cases hK : K = 0
  · subst hK; by_cases hI : I = 0
    · subst hI; simp
    · simp [hI, coeff_C]
  · have : I + K ≠ 0 := fun h => hK (by
      ext s; have := congrArg (fun M => M s) h
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢; omega)
    simp [hK, this]

variable [IsUltrametricDist P]

lemma norm_coeff_taylor (f : GlobalFrames.series j P) (K I : Fin j →₀ ℕ) :
    ‖coeff I (coeff K (taylor f))‖ ≤ ‖coeff (I + K) f‖ := by
  rw [coeff_coeff_taylor, norm_mul, norm_prod]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => IsUltrametricDist.norm_natCast_le_one P _)

lemma isBounded_coeff_taylor {f : GlobalFrames.series j P} (hf : IsBounded f) (K : Fin j →₀ ℕ) : IsBounded (coeff K (taylor f)) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun I => le_trans (norm_coeff_taylor f K I) (hc _)⟩

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_inv_le [DecidableEq σ] {f : MvPowerSeries σ P} (h0 : constantCoeff f ≠ 0)
    (hf : ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖) (n : σ →₀ ℕ) :
    ‖coeff n f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
  induction n using WellFoundedLT.induction with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · rw [norm_inv]
    · rw [norm_mul, norm_neg, norm_inv]
      have hc : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 h0
      refine mul_le_of_le_one_right (inv_nonneg.2 hc.le) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
      split_ifs with hx2
      · rw [norm_mul]
        calc ‖coeff x.1 f‖ * ‖coeff x.2 f⁻¹‖ ≤ ‖constantCoeff f‖ * ‖constantCoeff f‖⁻¹ :=
              mul_le_mul (hf _) (ih _ hx2) (norm_nonneg _) hc.le
          _ = 1 := mul_inv_cancel₀ hc.ne'
      · simp

lemma constantCoeff_inv_norm {j : ℕ} {f : GlobalFrames.series j P} (hf : GlobalFrames.IsLocallyConstant f) : IsBounded f⁻¹ ∧ f * f⁻¹ = 1 := by
  classical
  exact ⟨⟨_, norm_coeff_inv_le hf.1 hf.2⟩, MvPowerSeries.mul_inv_cancel _ hf.1⟩

lemma isUnit_of_isBounded {j : ℕ} {f : GlobalFrames.series j P} (hf : GlobalFrames.IsLocallyConstant f) (hb : IsBounded f) :
    IsUnit (⟨f, hb⟩ : bounded (Fin j) P) := by
  obtain ⟨hi, hm⟩ := constantCoeff_inv_norm hf
  exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hi⟩, Subtype.ext hm⟩

end

section
variable {σ τ : Type} {R : Type*} [CommRing R]

lemma constantCoeff_subst_zero {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (g : MvPowerSeries σ R) :
    constantCoeff (subst a g) = constantCoeff g := by
  have e : g = algebraMap R _ (constantCoeff g) + (g - C (constantCoeff g)) := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]; ring
  conv_lhs => rw [e]
  rw [← coe_substAlgHom ha, map_add, AlgHom.commutes, coe_substAlgHom,
    map_add, constantCoeff_subst_eq_zero ha ha0 (by simp), MvPowerSeries.algebraMap_apply]
  simp

lemma subst_C {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (r : R) :
    subst a (C r : MvPowerSeries σ R) = C r := by
  have := (substAlgHom ha).commutes r
  rw [coe_substAlgHom, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

noncomputable def substitution {a : σ → MvPowerSeries τ R} (ha : HasSubst a) :
    MvPowerSeries σ R →+* MvPowerSeries τ R := (substAlgHom ha).toRingHom

lemma substHom_apply {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : MvPowerSeries σ R) :
    substitution ha f = subst a f := by
  rw [substitution, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullNeighborhood
