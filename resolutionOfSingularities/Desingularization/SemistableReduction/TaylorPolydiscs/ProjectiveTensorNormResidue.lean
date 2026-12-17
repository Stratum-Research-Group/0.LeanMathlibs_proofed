import Desingularization.SemistableReduction.TaylorPolydiscs.ProjectiveTensorNormBounds
open scoped NNReal TensorProduct
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

namespace Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm

theorem sum_tmul_mul_sum_tmul {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {d d' : ℕ} (a : Fin d → A) (b : Fin d → B) (a' : Fin d' → A) (b' : Fin d' → B) :
    (∑ s, a s ⊗ₜ[K] b s) * (∑ t, a' t ⊗ₜ[K] b' t) =
      ∑ k : Fin (d * d'), (a (finProdFinEquiv.symm k).1 * a' (finProdFinEquiv.symm k).2) ⊗ₜ[K]
        (b (finProdFinEquiv.symm k).1 * b' (finProdFinEquiv.symm k).2) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  simp only [Algebra.TensorProduct.tmul_mul_tmul]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun p => by simp)

theorem sum_tmul_ne_zero_of_linearIndependent {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {d : ℕ} {e : Fin d → V} (he : LinearIndependent K e) (f : Fin d → W) (r : Fin d)
    (hr : f r ≠ 0) : (∑ i, e i ⊗ₜ[K] f i) ≠ 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_eq_ite_of_linearIndependent he r
  intro h
  have h1 := congrArg (contractWithLinearForm (W := W) φ) h
  simp only [map_sum, contractWithLinearForm_tmul, map_zero, hφ, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact hr h1

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)

include hE in
theorem eq_zero_of_sum_residue_eq_zero {d : ℕ} {v : Fin d → E} (hv : IsNormOrthonormal (P := P) v) (g : Fin d → Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    (hg : ∑ s, residueFieldMap hE (g s) * residue (v s) = 0) (s : Fin d) : g s = 0 := by
  by_contra hs
  choose c hc1 hc2 using fun s => exists_norm_le_one_residue_eq (g s)
  have hcs : ‖c s‖ = 1 := (residue_ne_zero_iff_norm_eq_one (hc1 s)).1 (by rw [hc2]; exact hs)
  have hsum1 : ‖∑ s, c s • v s‖ ≤ 1 := norm_sum_smul_le_of_norm_le hE hv.1 c zero_le_one hc1
  have hres : residue (∑ s, c s • v s) = 0 := by
    rw [residue_sum _ _ (fun s _ => by
      rw [norm_smul_eq_mul hE]; exact mul_le_one₀ (hc1 s) (norm_nonneg _) (hv.1 s))]
    rw [← hg]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Algebra.smul_def, residue_algebraMap_mul hE (hc1 s) (hv.1 s), hc2]
  have hlt := (residue_eq_zero_iff hsum1).1 hres
  have := hv.2 c s
  linarith

include hE hN in
theorem residue_sum_tmul_eq_zero_of_norm_sum_lt_one {ι : Type*} [Fintype ι] {K : ℕ} (U : ι → E) (hU : ∀ j, ‖U j‖ ≤ 1)
    (A : Fin K → ι → P) (hA : ∀ k j, ‖A k j‖ ≤ 1) (Mt : Fin K → N) (hM : ∀ k, ‖Mt k‖ ≤ 1)
    (hsmall : ∀ j, ‖∑ k, A k j • Mt k‖ < 1) :
    letI := (residueFieldMap hE).toAlgebra; letI := (residueFieldMap hN).toAlgebra
    ∑ k, residue (∑ j, A k j • U j) ⊗ₜ[Desingularization.NonarchimedeanAnalysis.NormResidueField P] residue (Mt k) = (0 : Desingularization.NonarchimedeanAnalysis.NormResidueField E ⊗[Desingularization.NonarchimedeanAnalysis.NormResidueField P] Desingularization.NonarchimedeanAnalysis.NormResidueField N) := by
  letI := (residueFieldMap hE).toAlgebra; letI := (residueFieldMap hN).toAlgebra
  have h1 : ∀ k, residue (∑ j, A k j • U j) = ∑ j, residue (A k j) • residue (U j) := fun k => by
    rw [residue_sum _ _ (fun j _ => by
      rw [norm_smul_eq_mul hE]; exact mul_le_one₀ (hA k j) (norm_nonneg _) (hU j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, residue_algebraMap_mul hE (hA k j) (hU j), Algebra.smul_def,
      RingHom.algebraMap_toAlgebra]
  simp only [h1]
  rw [sum_tmul_sum_smul_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 : ∑ k, residue (A k j) • residue (Mt k) = residue (∑ k, A k j • Mt k) := by
    rw [residue_sum _ _ (fun k _ => by
      rw [norm_smul_eq_mul hN]; exact mul_le_one₀ (hA k j) (norm_nonneg _) (hM k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Algebra.smul_def,
      residue_algebraMap_mul hN (hA k j) (hM k)]
  rw [h2, (residue_eq_zero_iff (hsmall j).le).2 (hsmall j), TensorProduct.tmul_zero]

end

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
include hE hN hsph hon

theorem exists_norm_coeff_eq_projectiveTensorNorm {d : ℕ} (v : Fin d → E) (hv : IsNormOrthonormal (P := P) v) (mm : Fin d → N)
    (h0 : projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ≠ 0) :
    ∃ s0, ‖mm s0‖ = projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ∧ ∀ s, ‖mm s‖ ≤ ‖mm s0‖ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [projectiveTensorNorm_zero] at h0
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ (fun s => ‖mm s‖)
    Finset.univ_nonempty
  exact ⟨s0, le_antisymm (norm_coeff_le_projectiveTensorNorm hE hN hsph hon v hv mm rfl s0)
    (projectiveTensorNorm_le_of_isNormOrthonormal hv rfl (norm_nonneg _) fun s => hs0 s (Finset.mem_univ _)),
    fun s => hs0 s (Finset.mem_univ _)⟩

theorem exists_scalar_normalizing_coeffs {d : ℕ} (v : Fin d → E) (hv : IsNormOrthonormal (P := P) v) (mm : Fin d → N)
    (h0 : projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ≠ 0) :
    ∃ (l : P) (s0 : Fin d), ‖l‖ = projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) ∧ l ≠ 0 ∧
      (∀ s, ‖algebraMap P N l⁻¹ * mm s‖ ≤ 1) ∧ ‖algebraMap P N l⁻¹ * mm s0‖ = 1 := by
  obtain ⟨s0, hs0, hsm⟩ := exists_norm_coeff_eq_projectiveTensorNorm hE hN hsph hon v hv mm h0
  obtain ⟨l, hl⟩ := hon _ (projectiveTensorNorm_nonneg (∑ s, v s ⊗ₜ[P] mm s))
  have hl0 : l ≠ 0 := by rintro rfl; rw [norm_zero] at hl; exact h0 hl.symm
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl0
  refine ⟨l, s0, hl, hl0, fun s => ?_, ?_⟩
  · rw [norm_mul, hN, norm_inv, hl, ← hs0, inv_mul_le_iff₀ (by rw [hs0, ← hl]; exact hlpos),
      mul_one]
    exact hsm s
  · rw [norm_mul, hN, norm_inv, hl, ← hs0]
    exact inv_mul_cancel₀ (by rw [hs0, ← hl]; exact hlpos.ne')

theorem mul_projectiveTensorNorm_le [IsAlgClosed P] (z z' : E ⊗[P] N) : projectiveTensorNorm P z * projectiveTensorNorm P z' ≤ projectiveTensorNorm P (z * z') := by
  classical
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_isNormOrthonormal_tmul_sum_eq hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_isNormOrthonormal_tmul_sum_eq hE hN hsph hon z'
  by_cases h0 : projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) = 0
  · rw [h0, zero_mul]; exact projectiveTensorNorm_nonneg _
  by_cases h0' : projectiveTensorNorm P (∑ t, v' t ⊗ₜ[P] mm' t) = 0
  · rw [h0', mul_zero]; exact projectiveTensorNorm_nonneg _
  obtain ⟨l, s0, hl, hl0, hnt, hnt0⟩ := exists_scalar_normalizing_coeffs hE hN hsph hon v hv mm h0
  obtain ⟨l', t0, hl', hl0', hnt', hnt0'⟩ := exists_scalar_normalizing_coeffs hE hN hsph hon v' hv' mm' h0'
  have h0r : IsNormOrthonormal (P := P) (Fin.elim0 : Fin 0 → E) := ⟨fun i => i.elim0, fun c i => i.elim0⟩
  obtain ⟨b, w, hw, hy, -⟩ := exists_isNormOrthonormal_extension_span hE hsph hon Fin.elim0 h0r (d * d')
    (fun k => v (finProdFinEquiv.symm k).1 * v' (finProdFinEquiv.symm k).2)
  choose A hA using fun k => (Submodule.mem_span_range_iff_exists_fun P).1 (hy k)
  have hzz : (∑ s, v s ⊗ₜ[P] mm s) * (∑ t, v' t ⊗ₜ[P] mm' t) = ∑ q, w q ⊗ₜ[P]
      (∑ k, A k (Sum.inr q) • (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2)) := by
    rw [sum_tmul_mul_sum_tmul]
    simp only [← hA]
    rw [sum_tmul_sum_smul_eq, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]
    rfl
  have hbd : ∀ q, ‖∑ k, A k (Sum.inr q) •
      (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2)‖ ≤
      projectiveTensorNorm P ((∑ s, v s ⊗ₜ[P] mm s) * (∑ t, v' t ⊗ₜ[P] mm' t)) :=
    fun q => norm_coeff_le_projectiveTensorNorm hE hN hsph hon w (isNormOrthonormal_of_sum_elim_right hw) _ hzz q
  by_contra hlt
  push_neg at hlt
  have hAle : ∀ k j, ‖A k j‖ ≤ 1 := fun k j => by
    have := hw.2 (A k) j
    rw [hA k, norm_mul, hv.norm_eq_one hE, hv'.norm_eq_one hE, mul_one] at this
    exact this
  have hsmall : ∀ j, ‖∑ k, A k j • ((algebraMap P N l⁻¹ * mm (finProdFinEquiv.symm k).1) *
      (algebraMap P N l'⁻¹ * mm' (finProdFinEquiv.symm k).2))‖ < 1 := by
    rintro (j | q)
    · exact j.elim0
    have heq : ∑ k, A k (Sum.inr q) • ((algebraMap P N l⁻¹ * mm (finProdFinEquiv.symm k).1) *
        (algebraMap P N l'⁻¹ * mm' (finProdFinEquiv.symm k).2)) = algebraMap P N (l⁻¹ * l'⁻¹) *
        ∑ k, A k (Sum.inr q) • (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [heq, norm_mul, hN, norm_mul, norm_inv, norm_inv, hl, hl']
    have hpos : 0 < projectiveTensorNorm P (∑ s, v s ⊗ₜ[P] mm s) * projectiveTensorNorm P (∑ t, v' t ⊗ₜ[P] mm' t) :=
      mul_pos (lt_of_le_of_ne (projectiveTensorNorm_nonneg _) (Ne.symm h0)) (lt_of_le_of_ne (projectiveTensorNorm_nonneg _) (Ne.symm h0'))
    rw [← mul_inv, inv_mul_lt_iff₀ hpos, mul_one]
    exact (hbd q).trans_lt hlt
  letI := (residueFieldMap hE).toAlgebra
  letI := (residueFieldMap hN).toAlgebra
  haveI : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_residueField
  haveI : IsDomain (Desingularization.NonarchimedeanAnalysis.NormResidueField E ⊗[Desingularization.NonarchimedeanAnalysis.NormResidueField P] Desingularization.NonarchimedeanAnalysis.NormResidueField N) := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.isDomain_tensorProduct_of_isAlgClosed
  have hli : ∀ {d : ℕ} {v : Fin d → E}, IsNormOrthonormal (P := P) v →
      LinearIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (fun s => residue (v s)) := fun {d v} hv =>
    Fintype.linearIndependent_iff.2 fun g hg s => eq_zero_of_sum_residue_eq_zero hE hv g
      (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hg) s
  have hζ := sum_tmul_ne_zero_of_linearIndependent (hli hv) (fun s => residue (algebraMap P N l⁻¹ * mm s)) s0
    ((residue_ne_zero_iff_norm_eq_one (hnt s0)).2 hnt0)
  have hζ' := sum_tmul_ne_zero_of_linearIndependent (hli hv') (fun t => residue (algebraMap P N l'⁻¹ * mm' t)) t0
    ((residue_ne_zero_iff_norm_eq_one (hnt' t0)).2 hnt0')
  refine mul_ne_zero hζ hζ' ?_
  rw [sum_tmul_mul_sum_tmul]
  have hside := residue_sum_tmul_eq_zero_of_norm_sum_lt_one hE hN (Sum.elim Fin.elim0 w) hw.1 A hAle
    (fun k => (algebraMap P N l⁻¹ * mm (finProdFinEquiv.symm k).1) *
      (algebraMap P N l'⁻¹ * mm' (finProdFinEquiv.symm k).2))
    (fun k => by rw [norm_mul]; exact mul_le_one₀ (hnt _) (norm_nonneg _) (hnt' _)) hsmall
  rw [← hside]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA k, residue_mul (hv.1 _) (hv'.1 _), residue_mul (hnt _) (hnt' _)]

end
end Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm
