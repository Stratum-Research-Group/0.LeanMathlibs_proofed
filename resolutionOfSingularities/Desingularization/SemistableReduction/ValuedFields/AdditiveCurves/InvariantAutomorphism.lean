import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CorrectionSequence
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → GlobalFrames.series j P} {a₀ : Fin j}

lemma PerturbationHypotheses.det_linearPart (H : PerturbationHypotheses p τ a₀) :
    ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (H.v a)).det‖ = 1 :=
  norm_det_eq_one _ a₀ (fun m => constantCoeff (H.z m 1 : GlobalFrames.series j P)) (norm_nonneg _) H.lt
    (fun a b => H.isIntegral_vector a _)
    (fun m => norm_constantCoeff_le_of_isIntegral (H.isIntegral_sequence m 1 hp.out.one_lt))
    (fun a b => H.isLinear_vector a b)

lemma PerturbationHypotheses.jacobian_const (H : PerturbationHypotheses p τ a₀) : ‖constantCoeff (GlobalFrames.jacobian H.v)‖ = 1 := by
  unfold GlobalFrames.jacobian
  rw [RingHom.map_det]
  convert H.det_linearPart using 3
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]
  simp

lemma PerturbationHypotheses.automorphism_zero (H : PerturbationHypotheses p τ a₀) : Desingularization.SemistableReduction.RegularModels.HullDynamics.autIdentityComponent H.v :=
  ⟨⟨fun m => ⟨H.isIntegral_vector m, by rw [H.vector_const]; simp⟩, H.jacobian_const⟩, H.vector_const⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] {τ : Fin j → GlobalFrames.series j P} {a₀ : Fin j}

lemma PerturbationHypotheses.isAdmissible_vector (H : PerturbationHypotheses p τ a₀) : IsAdmissible ‖constantCoeff (τ a₀)‖ H.v := fun m =>
  ⟨H.isIntegral_vector m, by rw [H.vector_const, norm_zero]; exact norm_nonneg _⟩

lemma PerturbationHypotheses.comp_vector (H : PerturbationHypotheses p τ a₀) {F : GlobalFrames.series j P} (hF : IsBounded F) :
    GlobalFrames.comparison τ (GlobalFrames.comparison H.v F) = GlobalFrames.comparison H.v (GlobalFrames.comparison (translation a₀ (constantCoeff (τ a₀))) F) := by
  have h0 := norm_nonneg (constantCoeff (τ a₀))
  have hT := isAdmissible_translation a₀ (constantCoeff (τ a₀)) H.lt.le
  rw [comp_comp H.isAdmissible H.isAdmissible_vector h0 H.lt hF, comp_comp H.isAdmissible_vector hT h0 H.lt hF]
  congr 1; funext m
  rw [H.vector_comp m]
  unfold translation
  split_ifs
  · rw [comp_add H.isAdmissible_vector h0 H.lt (hasBoundedCoeffs_X m) (hasBoundedCoeffs_C _), comp_X, comp_C]
  · rw [add_zero, add_zero, comp_X]

lemma const_comp_zero {v : Fin j → GlobalFrames.series j P} (hv : ∀ m, constantCoeff (v m) = 0) {g : GlobalFrames.series j P}
    (hg : constantCoeff g = 0) : constantCoeff (GlobalFrames.comparison v g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, tsum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff_apply, hg, zero_mul]
  · intro I hI
    rw [support_monomial hv I 0 (by
      rw [map_zero]; exact Nat.pos_of_ne_zero (fun h => hI ((Finsupp.degree_eq_zero_iff I).1 h))), mul_zero]

theorem PerturbationHypotheses.isInvariant (H : PerturbationHypotheses p τ a₀) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.IsInvariantUnder {τ} fun m => (subst H.v (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a₀ (constantCoeff (τ a₀)) m : GlobalFrames.series j P) : GlobalFrames.series j P) := by
  set π := constantCoeff (τ a₀)
  have h0 := norm_nonneg π
  obtain ⟨G, hG, hvG, hGv⟩ := inv_zero H.isIntegral_vector H.vector_const H.det_linearPart
  have hG' : IsAdmissible ‖π‖ G := isAdmissible_mono hG h0
  have hAS := isAdmissible_series (P := P) (p := p) a₀ hp.out.one_lt.le H.lt.le
  have hAS' : IsAdmissible ‖π‖ (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a₀ π) := isAdmissible_mono hAS h0
  have hGv' : ∀ {Y : GlobalFrames.series j P}, IsBounded Y → GlobalFrames.comparison G (GlobalFrames.comparison H.v Y) = Y := fun hY => by
    rw [comp_comp hG' H.isAdmissible_vector h0 H.lt hY]
    have : (fun m => GlobalFrames.comparison G (H.v m)) = fun m => X m := funext hGv
    rw [this, comp_X_eq_self]
  have hw : ∀ m, subst H.v (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a₀ π m : GlobalFrames.series j P) = GlobalFrames.comparison H.v (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a₀ π m) :=
    fun m => (comp_eq_subst H.vector_const _).symm
  have hw0 : ∀ m, constantCoeff (subst H.v (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a₀ π m : GlobalFrames.series j P)) = 0 := fun m => by
    rw [hw]; exact const_comp_zero H.vector_const (series_C a₀ π m)
  have hwA : IsAdmissible ‖π‖ (fun m => subst H.v (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a₀ π m : GlobalFrames.series j P)) := fun m => by
    refine ⟨?_, by rw [hw0, norm_zero]; exact h0⟩
    show GlobalFrames.IsIntegral (subst H.v (Desingularization.SemistableReduction.RegularModels.HullDynamics.artinSchreier p a₀ π m : GlobalFrames.series j P))
    rw [hw]
    exact fun I => (norm_coeff_le_supNorm (hasBoundedCoeffs_comp H.isAdmissible_vector h0 H.lt.le ⟨1, (hAS m).1⟩) I).trans
      ((supNorm_comp_le H.isAdmissible_vector h0 H.lt.le ⟨1, (hAS m).1⟩).trans (supNorm_le zero_le_one (hAS m).1))
  intro f hf
  constructor
  · intro hinv
    have hτf : GlobalFrames.comparison τ f = f := hinv τ rfl
    set F := GlobalFrames.comparison G f
    have hFb : IsBounded F := hasBoundedCoeffs_comp hG' h0 H.lt.le hf
    have hfF : f = GlobalFrames.comparison H.v F := by
      show f = GlobalFrames.comparison H.v (GlobalFrames.comparison G f)
      rw [comp_comp H.isAdmissible_vector hG' h0 H.lt hf]
      have : (fun m => GlobalFrames.comparison H.v (G m)) = fun m => X m := funext hvG
      rw [this, comp_X_eq_self]
    have hFt : GlobalFrames.comparison (translation a₀ π) F = F := by
      have e1 := H.comp_vector hFb
      rw [← hfF, hτf] at e1
      have := congrArg (GlobalFrames.comparison G) e1
      rw [hGv' (hasBoundedCoeffs_comp (isAdmissible_translation a₀ π H.lt.le) h0 H.lt.le hFb)] at this
      exact this.symm
    obtain ⟨g, hg, hFg⟩ := (translation_inv a₀ π H.ne H.lt hFb).1 hFt
    refine ⟨g, hg, ?_⟩
    rw [hfF, hFg, ← comp_eq_subst (series_C a₀ π), comp_comp H.isAdmissible_vector hAS' h0 H.lt hg,
      ← comp_eq_subst hw0]
    congr 1; funext m; exact (hw m).symm
  · rintro ⟨g, hg, rfl⟩ δ hδ
    rw [Set.mem_singleton_iff] at hδ; subst hδ
    rw [← comp_eq_subst hw0, comp_comp H.isAdmissible hwA h0 H.lt hg]
    congr 1; funext m
    rw [hw, H.comp_vector ⟨1, (hAS m).1⟩, comparison_translation_artinSchreier a₀ π H.lt m]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
