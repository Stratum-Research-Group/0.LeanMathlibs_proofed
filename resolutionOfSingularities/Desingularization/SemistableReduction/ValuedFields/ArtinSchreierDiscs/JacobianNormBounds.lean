import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeparableTranslation
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ShiftSubstitution
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

lemma norm_det_le_one (M : Matrix (Fin n) (Fin n) P) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one P _) (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

lemma norm_inv_le_one (M : Matrix (Fin n) (Fin n) P) (h : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1)
    (i j : Fin n) : ‖M⁻¹ i j‖ ≤ 1 := by
  have hd0 : M.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hd,
    inv_one, one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact h _ _

lemma norm_vector_le (T : Matrix (Fin n) (Fin n) P) (hT : ∀ l b, ‖T l b‖ ≤ 1) (hd : ‖T.det‖ = 1)
    (v : Fin n → P) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, ‖∑ l, v l * T l b‖ ≤ C) (l : Fin n) :
    ‖v l‖ ≤ C := by
  have hd0 : T.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  have hinv : ∀ i j, ‖T⁻¹ i j‖ ≤ 1 := norm_inv_le_one T hT hd
  have hv : v = Matrix.vecMul (Matrix.vecMul v T) T⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd0), Matrix.vecMul_one]
  rw [hv]
  simp only [Matrix.vecMul, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun b _ => ?_
  rw [norm_mul]
  calc _ ≤ C * 1 := mul_le_mul (hw b) (hinv b l) (norm_nonneg _) hC
    _ = C := mul_one C

lemma norm_eq_of_mem_subgroup {k : Type u} [Field k] [Algebra k P] {g : P ≃ₐ[k] P} (hg : MemValueGroup g) (x : P) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have h := hg x hx
  have : g x = x + (g x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

lemma coeff_single_eq_constantCoeff_partialDeriv (b : Fin n) (f : GlobalFrames.series n P) :
    coeff (Finsupp.single b 1) f = constantCoeff (pairing b f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, SeriesComposition.coeff_pderiv]
  simp

theorem exponent_ne_zero {k : Type u} [Field k] [Algebra k P] (hP : LargeAction k P) {F : GlobalFrames.series n P} (hF : IsBounded F)
    (hhom : ∀ a : Fin n → P, GlobalFrames.IsInDomain a → ∃ (g : P ≃ₐ[k] P) (τ : Fin n → GlobalFrames.series n P), MemValueGroup g ∧
      GlobalFrames.IsAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧ GlobalFrames.comparison τ F = map (g : P →+* P) F)
    (i : Fin n) (hi : ∀ l, ‖coeff (Finsupp.single l 1) F‖ ≤ ‖coeff (Finsupp.single i 1) F‖) :
    ∀ l I, ‖coeff I (pairing l F)‖ ≤ ‖coeff (Finsupp.single i 1) F‖ := by
  have : CompleteSpace P := HullDynamics.FiberHomeomorphism.isComplete_of_sphericallyComplete hP.sph
  intro l I
  refine HullDynamics.FiberHomeomorphism.coeff_le_of_points hP (SeriesComposition.isBounded_pderiv hF l) (fun a ha => ?_) I
  obtain ⟨g, τ, hg, hτ, hτa, hcmp⟩ := hhom a ha
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := SeriesComposition.exists_radius ha
  have hadm : SeriesComposition.IsAdmissible ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτa]; exact hρ m⟩
  set T : Matrix (Fin n) (Fin n) P := Matrix.of fun l b => coeff (Finsupp.single b 1) (τ l) with hTdef
  have hT : ∀ l b, ‖T l b‖ ≤ 1 := fun l b => (hτ.1 l).1 _
  have hdet : ‖T.det‖ = 1 := by
    have h1 := hτ.2
    rw [GlobalFrames.jacobian, RingHom.map_det] at h1
    convert h1 using 3
    ext l b
    simp only [hTdef, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact coeff_single_eq_constantCoeff_partialDeriv b _
  have hτ0 : (fun m => constantCoeff (τ m)) = a := funext hτa
  have hw : ∀ b, g (coeff (Finsupp.single b 1) F) = ∑ l, evalAt a (pairing l F) * T l b := by
    intro b
    have h1 : g (coeff (Finsupp.single b 1) F) = coeff (Finsupp.single b 1) (GlobalFrames.comparison τ F) := by
      rw [hcmp, coeff_map]; rfl
    rw [h1, coeff_single_eq_constantCoeff_partialDeriv, SeriesComposition.pderiv_comp hadm hρ0 hρ1 hF b, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, HullDynamics.FiberHomeomorphism.constantCoeff_comp, hτ0, ← coeff_single_eq_constantCoeff_partialDeriv]
    rfl
  exact norm_vector_le T hT hdet (fun l => evalAt a (pairing l F)) (norm_nonneg _)
    (fun b => by rw [← hw b, norm_eq_of_mem_subgroup hg]; exact hi b) l

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation
