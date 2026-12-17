import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LinearChangeOfCoordinates
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

theorem jacobian_comp_hasBoundedCoeffs [CompleteSpace P] {ρ : ℝ} {τ : Fin j → series j P} {σ' : Fin j → series j P}
    (hτ : IsAdmissible ρ τ) (hσ : ∀ a, IsBounded (σ' a)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    jacobian (fun a => comparison τ (σ' a)) = comparison τ (jacobian σ') * jacobian τ := by
  have hent : (Matrix.of fun a b => pairing b (comparison τ (σ' a))) =
      (Matrix.of fun a c => comparison τ (pairing c (σ' a))) * Matrix.of fun c b => pairing b (τ c) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.of_apply, pderiv_comp hτ hρ0 hρ1 (hσ a)]
    rfl
  unfold jacobian
  rw [hent, Matrix.det_mul]
  congr 1
  let M0 : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun a c => ⟨pairing c (σ' a), isBounded_pderiv (hσ a) c⟩
  have h1 : (Matrix.of fun a c => pairing c (σ' a)).det = (bounded (Fin j) P).val M0.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]
  show _ = comparisonHom hτ hρ0 hρ1 M0.det
  rw [AlgHom.map_det]; rfl

lemma hasBoundedCoeffs_jacobian {σ' : Fin j → series j P} (hσ : ∀ a, IsBounded (σ' a)) : IsBounded (jacobian σ') := by
  unfold jacobian
  let M : Matrix (Fin j) (Fin j) (bounded (Fin j) P) :=
    Matrix.of fun a b => ⟨pairing b (σ' a), isBounded_pderiv (hσ a) b⟩
  have h1 : (Matrix.of fun a b => pairing b (σ' a)).det = (bounded (Fin j) P).val M.det := by
    rw [AlgHom.map_det]; rfl
  rw [h1]; exact (M.det).2

lemma supNorm_constantCoeff {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant f) : supNorm f = ‖constantCoeff f‖ :=
  le_antisymm (supNorm_le (norm_nonneg _) hf.2) (by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact norm_coeff_le_supNorm ⟨_, hf.2⟩ 0)

theorem constantCoeff_jacobian_div {p : ℕ} [CompleteSpace P] {w β' : Fin j → series j P} (hq : IsQuotient p w)
    (hb' : ∀ m, IsBounded (β' m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (fun m => subst w (β' m)))) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β') := by
  have hw := hq.1
  have hwq : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian w) := hq.2.1
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hj : jacobian (fun m => subst w (β' m)) = subst w (jacobian β') * jacobian w := by
    have := jacobian_comp_hasBoundedCoeffs (isAdmissible_series hw) hb' le_rfl zero_lt_one
    simp only [comp_eq_subst hw0] at this
    exact this
  have hb : IsBounded (jacobian β') := hasBoundedCoeffs_jacobian hb'
  have hbs : IsBounded (subst w (jacobian β')) := isBounded_subst hw hb
  have hs1 : supNorm (jacobian (fun m => subst w (β' m))) = supNorm (jacobian β') * ‖constantCoeff (jacobian w)‖ := by
    rw [hj, supNorm_mul hbs ⟨_, hwq.2⟩, supNorm_constantCoeff hwq,
      le_antisymm (supNorm_subst_le hw hb) (supNorm_le_supNorm_subst hq hb)]
  have hc1 : constantCoeff (jacobian (fun m => subst w (β' m))) =
      constantCoeff (jacobian β') * constantCoeff (jacobian w) := by
    rw [hj, map_mul, constantCoeff_subst hw0]
  have hpos : 0 < ‖constantCoeff (jacobian w)‖ := norm_pos_iff.2 hwq.1
  have hne : constantCoeff (jacobian β') ≠ 0 := by
    intro h; apply hJ.1; rw [hc1, h, zero_mul]
  have heq : supNorm (jacobian β') = ‖constantCoeff (jacobian β')‖ := by
    have h := supNorm_constantCoeff hJ
    rw [hs1, hc1, norm_mul] at h
    exact mul_right_cancel₀ hpos.ne' h
  exact ⟨hne, fun I => (norm_coeff_le_supNorm hb I).trans heq.le⟩

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def mapSubst {w : Fin j → series j P} (hs : HasSubst w)
    (T' : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) :
    series j P →ₐ[P] MvPowerSeries (Fin j) (series j P) :=
  { toRingHom := (MvPowerSeries.map (substAlgHom hs).toRingHom).comp T'.toRingHom
    commutes' := fun a => by
      show MvPowerSeries.map (substAlgHom hs).toRingHom (T' (algebraMap P _ a)) = _
      rw [T'.commutes, algebraMap_rat, MvPowerSeries.map_C]
      congr 1
      show substAlgHom hs (C a) = C a
      rw [substAlgHom_apply, MvPowerSeries.subst_C] }

lemma map_subst_apply {w : Fin j → series j P} (hs : HasSubst w)
    (T' : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (g : series j P) :
    mapSubst hs T' g = MvPowerSeries.map (substAlgHom hs).toRingHom (T' g) := rfl

theorem taylor_subst_comm {p : ℕ} {w β' : Fin j → series j P} (hq : IsQuotient p w) (hJ' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β'))
    {T T' : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} (hT : IsBoundedTaylorSeries (fun m => subst w (β' m)) T)
    (hT' : IsBoundedTaylorSeries β' T') (g : series j P) (K : Fin j →₀ ℕ) :
    coeff K (T (subst w g)) = subst w (coeff K (T' g)) := by
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hq.1 m).2
  have hs : HasSubst w := hasSubst_C hw0
  have key : T.comp (substAlgHom hs) = mapSubst hs T' := by
    refine algHom_unique (T.comp (substAlgHom hs)) (mapSubst hs T') finiteTaylorExpansion
      (fun M x y hx hy => by simpa [add_comm] using initialForm_mul hx hy) initialForm_zero initialForm_separable ?_ ?_ β'
      (fun m => ?_) ?_
    · intro l K J h
      have hK : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
      have hJ0 : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
      rw [hK, hJ0, AlgHom.comp_apply, substAlgHom_apply, MvPowerSeries.subst_X hs,
        coeff_zero_eq_constantCoeff_apply (T (w l)), hT.1, coeff_zero_eq_constantCoeff_apply, hw0]
    · intro l
      rw [AlgHom.comp_apply, substAlgHom_apply, MvPowerSeries.subst_X hs, hT.1, map_subst_apply,
        MvPowerSeries.constantCoeff_map, hT'.1]
      show _ = substAlgHom hs (X l)
      rw [substAlgHom_apply, MvPowerSeries.subst_X hs]
    · rw [AlgHom.comp_apply, substAlgHom_apply, hT.2, map_subst_apply, hT'.2, map_add,
        MvPowerSeries.map_C, MvPowerSeries.map_X]
      congr 2
      exact (substAlgHom_apply hs (β' m)).symm
    · have hM : (Matrix.of fun m l => constantCoeff (mapSubst hs T' (MvPowerSeries.pderiv (R := P) l (β' m)))) =
          (substAlgHom hs).toRingHom.mapMatrix (firstMatrix β') := by
        ext m l
        rw [Matrix.of_apply, map_subst_apply, MvPowerSeries.constantCoeff_map, hT'.1]
        rfl
      rw [hM, ← RingHom.map_det, det_transitionMatrix, MvPowerSeries.isUnit_iff_constantCoeff]
      show IsUnit (constantCoeff (substAlgHom hs (jacobian β')))
      rw [substAlgHom_apply, constantCoeff_subst hw0]
      exact isUnit_iff_ne_zero.2 hJ'.1
  have := congrArg (fun φ => coeff K (φ g)) key
  simp only [AlgHom.comp_apply, substAlgHom_apply, map_subst_apply, MvPowerSeries.coeff_map] at this
  rw [this]
  exact substAlgHom_apply hs _

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
