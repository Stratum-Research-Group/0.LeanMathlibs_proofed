import Desingularization.LogResolution.ContractionFlows.DerivationOn
import Desingularization.LogResolution.IsometricExtensions.PolydiscSeriesTranslation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

lemma norm_det_le_one_of_norm_entries_le_one (M : Matrix (Fin n) (Fin n) P) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one P _) (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

lemma norm_inv_apply_le_one_of_norm_det_eq_one (M : Matrix (Fin n) (Fin n) P) (h : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1)
    (i j : Fin n) : ‖M⁻¹ i j‖ ≤ 1 := by
  have hd0 : M.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hd,
    inv_one, one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one_of_norm_entries_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact h _ _

lemma norm_le_of_norm_vecMul_le (T : Matrix (Fin n) (Fin n) P) (hT : ∀ l b, ‖T l b‖ ≤ 1) (hd : ‖T.det‖ = 1)
    (v : Fin n → P) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ b, ‖∑ l, v l * T l b‖ ≤ C) (l : Fin n) :
    ‖v l‖ ≤ C := by
  have hd0 : T.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd
    exact zero_ne_one hd
  have hinv : ∀ i j, ‖T⁻¹ i j‖ ≤ 1 := norm_inv_apply_le_one_of_norm_det_eq_one T hT hd
  have hv : v = Matrix.vecMul (Matrix.vecMul v T) T⁻¹ := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd0), Matrix.vecMul_one]
  rw [hv]
  simp only [Matrix.vecMul, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun b _ => ?_
  rw [norm_mul]
  calc _ ≤ C * 1 := mul_le_mul (hw b) (hinv b l) (norm_nonneg _) hC
    _ = C := mul_one C

lemma norm_apply_eq_of_trivialOnGraded {k : Type u} [Field k] [Algebra k P] {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : P) :
    ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have h := hg x hx
  have : g x = x + (g x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

lemma coeff_single_one_eq_constantCoeff_formalPartialDeriv (b : Fin n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) :
    coeff (Finsupp.single b 1) f = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

theorem norm_coeff_formalPartialDeriv_le_of_homogeneous {k : Type u} [Field k] [Algebra k P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hhom : ∀ a : Fin n → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ∃ (g : P ≃ₐ[k] P) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F = map (g : P →+* P) F)
    (i : Fin n) (hi : ∀ l, ‖coeff (Finsupp.single l 1) F‖ ≤ ‖coeff (Finsupp.single i 1) F‖) :
    ∀ l I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)‖ ≤ ‖coeff (Finsupp.single i 1) F‖ := by
  have : CompleteSpace P := FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  intro l I
  refine FiberSystems.GenericTaylorFiberSystem.norm_coeff_le_of_norm_evalTsum_le hP (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hF l) (fun a ha => ?_) I
  obtain ⟨g, τ, hg, hτ, hτa, hcmp⟩ := hhom a ha
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτa]; exact hρ m⟩
  set T : Matrix (Fin n) (Fin n) P := Matrix.of fun l b => coeff (Finsupp.single b 1) (τ l) with hTdef
  have hT : ∀ l b, ‖T l b‖ ≤ 1 := fun l b => (hτ.1 l).1 _
  have hdet : ‖T.det‖ = 1 := by
    have h1 := hτ.2
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det] at h1
    convert h1 using 3
    ext l b
    simp only [hTdef, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact coeff_single_one_eq_constantCoeff_formalPartialDeriv b _
  have hτ0 : (fun m => constantCoeff (τ m)) = a := funext hτa
  have hw : ∀ b, g (coeff (Finsupp.single b 1) F) = ∑ l, Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F) * T l b := by
    intro b
    have h1 : g (coeff (Finsupp.single b 1) F) = coeff (Finsupp.single b 1) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) := by
      rw [hcmp, coeff_map]; rfl
    rw [h1, coeff_single_one_eq_constantCoeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hadm hρ0 hρ1 hF b, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, FiberSystems.GenericTaylorFiberSystem.constantCoeff_comp, hτ0, ← coeff_single_one_eq_constantCoeff_formalPartialDeriv]; rfl
  exact norm_le_of_norm_vecMul_le T hT hdet (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum a (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)) (norm_nonneg _)
    (fun b => by rw [← hw b, norm_apply_eq_of_trivialOnGraded hg]; exact hi b) l

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution
