import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RescaledTaylorMap
import Desingularization.CompleteValuedFields.NonarchimedeanPBasisDefs

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

section
variable {P : Type u} [CommRing P] {n : ℕ}

lemma coeff_single_subst_eq_sum {G : Fin n → MvPowerSeries (Fin n) P} (hG0 : ∀ i, constantCoeff (G i) = 0)
    {F : MvPowerSeries (Fin n) P} (hF0 : constantCoeff F = 0) (l : Fin n) :
    coeff (Finsupp.single l 1) (subst G F) =
      ∑ j, coeff (Finsupp.single j 1) F * coeff (Finsupp.single l 1) (G j) := by
  set E : Fin n → MvPowerSeries (Fin n) P := fun _ => F
  set A : Matrix (Fin n) (Fin n) P := fun _ j => coeff (Finsupp.single j 1) F
  have h2 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.vanishesBelowDegree_two_subst_nonlinearPart (E := E) (A := A) (fun _ => hF0) (fun _ _ => rfl) l G hG0
  have hF : F = ∑ j, A l j • X j + Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart E A l := by simp [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.nonlinearPart, E]
  conv_lhs => rw [hF]
  rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.subst_sum_smul_X_add hG0, map_add, h2 _ (by rw [Finsupp.degree_single]; norm_num), add_zero, map_sum]
  simp [A, coeff_smul]

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {v : Valuation K ℝ≥0} {n : ℕ}

def HasTaylorCharts (p : ℕ) (v : Valuation K ℝ≥0) (n : ℕ) : Prop :=
  ∀ c : ℝ≥0, 1 < c → ∃ (τ : Fin n → K) (T : K →ₐ[k] MvPowerSeries (Fin n) K),
    (∀ g, constantCoeff (T g) = g) ∧ (∀ i, T (τ i) = C (τ i) + X i) ∧ (∀ i, τ i ≠ 0) ∧
    (∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, basisMonomial τ I * a I ^ p) ∧
    ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

theorem exists_isVirtualCoordinates (hP : Desingularization.AbsorbingWords.SphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (η : K →ₐ[k] P) (hη : ∀ g, ‖η g‖ = v g) (hch : HasTaylorCharts (k := k) p v n) :
    ∃ Φ : K →ₐ[k] MvPowerSeries (Fin n) P, Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨τ₀, T₀, hT0, hT1, hτ0, -, hTb⟩ := hch 2 (by norm_num)
  set Θ := rescaledTaylorMap η T₀ τ₀
  have hX : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasUnitCostCoordinatePresentation v Θ := representsCoordinates_rescaledTaylorMap hT0 hT1 hη hτ0
  have hΘc : ∀ g, constantCoeff (Θ g) = η g := constantCoeff_rescaledTaylorMap hT0
  have hΘb : ∀ g I, ‖coeff I (Θ g)‖ ≤ (4 : ℝ) ^ I.degree * v g := fun g I => by
    have := norm_coeff_rescaledTaylorMap_le hη hTb g I; norm_num at this; exact this
  obtain ⟨x, hx1, hxlow⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_orthonormal_basis_linearPartSeminorm (p := p) hX hp2 hP honto (by norm_num : (0 : ℝ) < 4) hΘb
  have hlift := fun m => Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_lift_of_linearPartSeminorm_le_one hX hp2 hP (x m) (hx1 m)
  choose E hE0 hE1 hEnu using hlift
  set A : Matrix (Fin n) (Fin n) P := fun m l => x m l
  have hli : LinearIndependent P (fun m => A m) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have := hxlow c m
    rw [show (∑ j, c j • x j) = 0 from hc, (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isUltrametricSeminorm_linearPartSeminorm hX hp2).map_zero] at this
    exact norm_le_zero_iff.1 this
  have hAu : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  set B := A⁻¹
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hAu)
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  obtain ⟨G, hG0, hG1, hGE⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one E A B hE0 (fun m l => hE1 m l) hAB
  have hs := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasSubst_of_constantCoeff_eq_zero hG0
  let Φ : K →ₐ[k] MvPowerSeries (Fin n) P := ((substAlgHom hs).restrictScalars k).comp Θ
  have hΦ : ∀ g, Φ g = subst G (Θ g) := fun g => by simp [Φ]
  have hgen : ∀ (N : ℕ) (m : Fin n) (c : ℝ), 1 < c → ∃ (r : ℕ) (h : Fin r → K) (a : Fin r → P),
      (∀ s, ‖a s‖ * v (h s) ≤ c) ∧ Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p N (X m) (∑ s, a s • Φ (h s)) := by
    intro N m c hc
    obtain ⟨r, h, a, hcost, he⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasBoxPresentationLE_of_truncTensorSeminorm_lt hX (lt_of_le_of_lt (hEnu m N) hc)
    refine ⟨r, h, a, hcost, ?_⟩
    have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.subst hG0 he
    rw [hGE m, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.subst_sum_smul hG0] at this
    simpa [hΦ] using this
  refine ⟨Φ, ⟨fun g => ?_, ?_, fun N m c hc => ?_⟩⟩
  · rw [hΦ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hG0, constantCoeff_rescaledTaylorMap hT0]
  · have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_coeff_le_valuation_of_subst_approx v (fun g => Φ g) hgen ?_
    · intro g I; rw [hη]; exact this g I
    intro c hc
    set c' : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
    have hc' : 1 < c' := by
      show (1 : ℝ) < Real.sqrt c
      rw [Real.lt_sqrt zero_le_one]; simpa using hc
    have hc'2 : ((c' : ℝ)) ^ 2 = c := Real.sq_sqrt (by linarith)
    obtain ⟨τ, T, hTc0, hTc1, hτc0, hspan, hTcb⟩ := hch c' hc'
    set Θc := rescaledTaylorMap η T τ
    have hΘcc : ∀ g, constantCoeff (Θc g) = η g := constantCoeff_rescaledTaylorMap hTc0
    have hne : ∀ i, η (τ i) ≠ 0 := fun i h => by
      have := hη (τ i); rw [h, norm_zero] at this
      exact hτc0 i ((map_eq_zero v).1 (by exact_mod_cast this.symm))
    set D : Fin n → MvPowerSeries (Fin n) P := fun i => (η (τ i))⁻¹ • (Φ (τ i) - C (η (τ i)))
    have hD0 : ∀ i, constantCoeff (D i) = 0 := fun i => by
      simp only [D, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hΦ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hG0,
        hΘc, sub_self, mul_zero]
    have hsD := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.hasSubst_of_constantCoeff_eq_zero hD0
    refine ⟨fun g => Θc g, D, hD0, fun i l => ?_, fun g I => ?_, fun g => ?_⟩
    · set F : MvPowerSeries (Fin n) P := (η (τ i))⁻¹ • (Θ (τ i) - C (η (τ i)))
      have hF0 : constantCoeff F = 0 := by
        simp only [F, smul_eq_C_mul, map_mul, map_sub, constantCoeff_C, hΘc, sub_self,
          mul_zero]
      have hDF : D i = subst G F := by
        simp only [D, F, hΦ]
        rw [subst_smul hs, subst_sub hs, subst_C]
      set z : Fin n → P := fun j => coeff (Finsupp.single j 1) F
      have hz : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.linearPartSeminorm v Θ p z ≤ 1 := by
        refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.linearPartSeminorm_le ⟨zero_le_one, F, ?_, hF0, fun l => rfl⟩
        have e : F = (η (τ i))⁻¹ • Θ (τ i) + (-1 : P) • Θ 1 := by
          simp only [F, map_one, smul_sub, smul_eq_C_mul, map_neg, map_one, neg_mul, one_mul]
          rw [← map_mul, inv_mul_cancel₀ (hne i), map_one]; ring
        rw [e]
        refine ((Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator 1 _ (τ i)).mono ?_).add ((Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasBoxPresentationLE.smul_generator 1 (-1) 1).mono (by simp))
        rw [norm_inv, hη, inv_mul_cancel₀]
        intro h; exact hτc0 i ((map_eq_zero v).1 (by exact_mod_cast h))
      set y : Fin n → P := fun m => ∑ j, z j * B j m
      have hzy : (∑ m, y m • x m) = z := by
        funext j
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Finset.mul_sum]
        have : ∀ j', ∑ m, B j' m * x m j = (B * A) j' j := fun j' => (Matrix.mul_apply).symm
        simp only [this, hBA, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      have := hxlow y l
      rw [hzy] at this
      rw [hDF, coeff_single_subst_eq_sum hG0 hF0 l]
      simp only [hG1]
      exact this.trans hz
    · have := norm_coeff_rescaledTaylorMap_le (η := η) (T := T) (τ := τ) hη hTcb g I
      rwa [hc'2] at this
    · have hU := algHom_ext_of_constantCoeff_eq (p := p) Φ (((substAlgHom hsD).restrictScalars k).comp Θc) τ hspan
        (fun g => by simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
          substAlgHom_apply, hΦ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hG0, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.constantCoeff_subst_of_constantCoeff_eq_zero hD0, hΘc, hΘcc])
        (fun i => by
          simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
            substAlgHom_apply, Θc, rescaledTaylorMap_apply_basisElement hTc0 hTc1, subst_add hsD, subst_C, subst_smul hsD,
            subst_X hsD, D, smul_smul, mul_inv_cancel₀ (hne i), one_smul]
          ring)
      have := congrArg (fun F : K →ₐ[k] MvPowerSeries (Fin n) P => F g) hU
      simpa using this
  · obtain ⟨r, h, a, hcost, he⟩ := hgen N m c hc
    exact ⟨r, h, a, fun s => by rw [hη]; exact hcost s, fun I hI => (he I hI).symm⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.TaylorCharts
