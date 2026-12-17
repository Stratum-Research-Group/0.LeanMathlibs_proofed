import Desingularization.LogResolution.IsometricExtensions.SubstAdd
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition

section
variable {j : ℕ} {P : Type u} [NormedField P]

noncomputable def taylorRingHom : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  curryRingHom.comp (substAdd : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j ⊕ Fin j) P).toRingHom

lemma coeff_coeff_taylorRingHom (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K I : Fin j →₀ ℕ) :
    coeff I (coeff K (taylorRingHom f)) = (∏ s, (((I s + K s).choose (K s) : ℕ) : P)) * coeff (I + K) f := by
  show coeff I (coeff K (curryRingHom (substAdd f))) = _
  rw [coeff_coeff_curryRingHom, coeff_sumElim_substAdd]

lemma constantCoeff_taylorRingHom (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : constantCoeff (taylorRingHom f) = f := by
  ext I
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_taylorRingHom]
  simp

lemma coeff_single_taylorRingHom (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (b : Fin j) :
    coeff (Finsupp.single b 1) (taylorRingHom f) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f := by
  classical
  ext I
  rw [coeff_coeff_taylorRingHom, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  congr 1
  rw [Finset.prod_eq_single b]
  · simp
  · intro s _ hs
    simp [Finsupp.single_apply, Ne.symm hs]
  · simp

lemma taylorRingHom_C (c : P) : taylorRingHom (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (C c) := by
  classical
  ext K I
  rw [coeff_coeff_taylorRingHom, coeff_C, coeff_C]
  by_cases hK : K = 0
  · subst hK
    by_cases hI : I = 0
    · subst hI
      simp
    · simp [hI, coeff_C]
  · have : I + K ≠ 0 := fun h => hK (by
      ext s
      have := congrArg (fun M => M s) h
      simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
    simp [hK, this]

variable [IsUltrametricDist P]

lemma norm_coeff_coeff_taylorRingHom_le (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K I : Fin j →₀ ℕ) :
    ‖coeff I (coeff K (taylorRingHom f))‖ ≤ ‖coeff (I + K) f‖ := by
  rw [coeff_coeff_taylorRingHom, norm_mul, norm_prod]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
      IsUltrametricDist.norm_natCast_le_one P _)

lemma hasBoundedCoeffs_coeff_taylorRingHom {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (K : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorRingHom f)) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun I => le_trans (norm_coeff_coeff_taylorRingHom_le f K I) (hc _)⟩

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

lemma hasBoundedCoeffs_inv_and_mul_inv_of_hasConstantNorm {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f⁻¹ ∧ f * f⁻¹ = 1 := by
  classical
  exact ⟨⟨_, norm_coeff_inv_le hf.1 hf.2⟩, MvPowerSeries.mul_inv_cancel _ hf.1⟩

lemma isUnit_boundedSeries_of_hasConstantNorm {j : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm f) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    IsUnit (⟨f, hb⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) := by
  obtain ⟨hi, hm⟩ := hasBoundedCoeffs_inv_and_mul_inv_of_hasConstantNorm hf
  exact isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hi⟩, Subtype.ext hm⟩

end

section
variable {σ τ : Type} {R : Type*} [CommRing R]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (g : MvPowerSeries σ R) :
    constantCoeff (subst a g) = constantCoeff g := by
  have e : g = algebraMap R _ (constantCoeff g) + (g - C (constantCoeff g)) := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  conv_lhs => rw [e]
  rw [← coe_substAlgHom ha, map_add, AlgHom.commutes, coe_substAlgHom,
    map_add, constantCoeff_subst_eq_zero ha ha0 (by simp), MvPowerSeries.algebraMap_apply]
  simp

lemma subst_C {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (r : R) :
    subst a (C r : MvPowerSeries σ R) = C r := by
  have := (MvPowerSeries.substAlgHom ha).commutes r
  rw [coe_substAlgHom, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

noncomputable def substRingHom {a : σ → MvPowerSeries τ R} (ha : HasSubst a) :
    MvPowerSeries σ R →+* MvPowerSeries τ R := (MvPowerSeries.substAlgHom ha).toRingHom

lemma substRingHom_apply {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : MvPowerSeries σ R) :
    substRingHom ha f = subst a f := by
  rw [substRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

end

end Desingularization.LogResolution.FiberSystems.FrobeniusDecomposition
