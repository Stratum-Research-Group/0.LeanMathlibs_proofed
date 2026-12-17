import Desingularization.LogResolution.IsometricExtensions.GaussNorm
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.FiberSystems.GaussNorm

section
variable {j : ℕ} {S : Type u} [NormedField S] [IsUltrametricDist S] (l : ℝ≥0)

lemma gaussNorm_C (s : S) : gaussNorm l (MvPolynomial.C s : MvPolynomial (Fin j) S) = ‖s‖₊ := by
  apply le_antisymm
  · apply gaussNorm_le_of_forall_weightedCoeffNorm_le
    intro I
    rw [weightedCoeffNorm, MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  · have := weightedCoeffNorm_le_gaussNorm l (MvPolynomial.C s : MvPolynomial (Fin j) S) 0
    simpa [weightedCoeffNorm] using this

lemma gaussNorm_X (m : Fin j) : gaussNorm l (MvPolynomial.X m : MvPolynomial (Fin j) S) = l := by
  apply le_antisymm
  · apply gaussNorm_le_of_forall_weightedCoeffNorm_le
    intro I
    rw [weightedCoeffNorm, MvPolynomial.coeff_X']
    split_ifs with h
    · subst h; simp
    · simp
  · have := weightedCoeffNorm_le_gaussNorm l (MvPolynomial.X m : MvPolynomial (Fin j) S) (Finsupp.single m 1)
    simpa [weightedCoeffNorm] using this

end

section
variable {E : Type u} [NormedField E]

lemma tmul_one_eq_one_tmul_of_mem (Kh : Subfield E) {a : E} (ha : a ∈ Kh) :
    a ⊗ₜ[Kh] (1 : E) = (1 : E) ⊗ₜ[Kh] a := by
  have h := TensorProduct.smul_tmul (R := Kh) (⟨a, ha⟩ : Kh) (1 : E) (1 : E)
  simp only [Algebra.smul_def, mul_one] at h
  exact h

theorem exists_isGaussPoint_realizing_tensorSpectrum (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (Kh : Subfield E) (j : ℕ) {l : ℝ} (hl : 0 < l)
    {z : E ⊗[Kh] E → ℝ} (hz : z ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum Kh E E) :
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (_ : CompleteSpace H)
      (_ : IsAlgClosed H) (Om : Subfield H) (ι₁ ι₂ : E →+* H) (x : Fin j → H),
      IsAlgClosed Om ∧ IsClosed (Om : Set H) ∧ (IsIsometric ι₁ ∧ IsIsometric ι₂) ∧ (∀ a, ι₁ a ∈ Om ∧ ι₂ a ∈ Om) ∧
      (∀ a ∈ Kh, ι₁ a = ι₂ a) ∧
      (∀ (n : ℕ) (a b : Fin n → E), z (∑ i, a i ⊗ₜ b i) = ‖∑ i, ι₁ (a i) * ι₂ (b i)‖) ∧
      IsGaussPoint Om l x := by
  classical
  obtain ⟨S, iS, uS, cS, aS, f0, hf0⟩ := hAmb (normedFractionField (tensorSpectrumValuation hz))
  set lN : ℝ≥0 := ⟨l, hl.le⟩ with hlN_def
  have hlN : 0 < lN := hl
  obtain ⟨H, iH, uH, cH, aH, f1, hf1⟩ := hAmb (normedFractionField (gaussValuation (j := j) (S := S) lN hlN))
  set Ψ1 : MvPolynomial (Fin j) S →+* H := f1.comp (toNormedFractionField (gaussValuation (j := j) (S := S) lN hlN)) with hΨ1_def
  have hΨ1 : ∀ F, ‖Ψ1 F‖ = gaussNorm lN F := fun F => by
    simp only [Ψ1, RingHom.comp_apply, hf1, norm_toNormedFractionField]; rfl
  set φ : S →+* H := Ψ1.comp MvPolynomial.C with hφ_def
  have hφ : ∀ s, ‖φ s‖ = ‖s‖ := fun s => by
    simp only [φ, RingHom.comp_apply, hΨ1, gaussNorm_C]; rfl
  set Ψ0 : E ⊗[Kh] E →+* H := φ.comp (f0.comp (toNormedFractionField (tensorSpectrumValuation hz))) with hΨ0_def
  have hΨ0 : ∀ t, ‖Ψ0 t‖ = z t := fun t => by
    simp only [Ψ0, RingHom.comp_apply, hφ, hf0, norm_toNormedFractionField]; rfl
  refine ⟨H, iH, uH, cH, aH, φ.fieldRange, Ψ0.comp Algebra.TensorProduct.includeLeftRingHom,
    Ψ0.comp (Algebra.TensorProduct.includeRight : E →ₐ[Kh] E ⊗[Kh] E).toRingHom,
    fun m => Ψ1 (MvPolynomial.X m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsAlgClosed.of_ringEquiv S _ φ.rangeRestrictFieldEquiv
  · have hiso : Isometry φ := AddMonoidHomClass.isometry_of_norm φ hφ
    rw [RingHom.coe_fieldRange]
    exact hiso.isUniformInducing.isComplete_range.isClosed
  · constructor
    · intro a
      simp [hΨ0, hz.2.2]
    · intro a
      simp [hΨ0, hz.2.2]
  · intro a
    exact ⟨RingHom.mem_fieldRange.2 ⟨_, rfl⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩
  · intro a ha
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [tmul_one_eq_one_tmul_of_mem Kh ha]
  · intro n a b
    rw [← hΨ0, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · refine ⟨fun m => by rw [hΨ1, gaussNorm_X]; rfl, ?_⟩
    intro F hF I
    choose c hc using fun I => RingHom.mem_fieldRange.1 (hF I)
    set F₀ : MvPolynomial (Fin j) S := ∑ I ∈ F.support, MvPolynomial.monomial I (c I) with hF₀
    have hev : Ψ1 F₀ = MvPolynomial.eval (fun m => Ψ1 (MvPolynomial.X m)) F := by
      have h1 : Ψ1 = MvPolynomial.eval₂Hom φ (fun m => Ψ1 (MvPolynomial.X m)) := by
        apply MvPolynomial.ringHom_ext
        · intro s; simp [φ]
        · intro m; simp
      conv_rhs => rw [MvPolynomial.as_sum F]
      rw [h1, hF₀, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro I _
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, hc]
      simp only [MvPolynomial.eval₂_X]
    by_cases hI : I ∈ F.support
    · have hcoeff : F₀.coeff I = c I := by
        simp [F₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hI]
      have h2 := weightedCoeffNorm_le_gaussNorm lN F₀ I
      rw [weightedCoeffNorm, hcoeff] at h2
      rw [← hev, hΨ1, ← hc I, hφ]
      have h3 := NNReal.coe_le_coe.2 h2
      push_cast at h3
      exact h3
    · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero, zero_mul]
      exact norm_nonneg _

end

end Desingularization.LogResolution.FiberSystems.GaussNorm
