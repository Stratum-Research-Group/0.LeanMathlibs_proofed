import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorValuationArithmetic
open scoped NNReal TensorProduct
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation

theorem tmul_representation {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {d d' : ℕ} (a : Fin d → A) (b : Fin d → B) (a' : Fin d' → A) (b' : Fin d' → B) :
    (∑ s, a s ⊗ₜ[K] b s) * (∑ t, a' t ⊗ₜ[K] b' t) =
      ∑ k : Fin (d * d'), (a (finProdFinEquiv.symm k).1 * a' (finProdFinEquiv.symm k).2) ⊗ₜ[K]
        (b (finProdFinEquiv.symm k).1 * b' (finProdFinEquiv.symm k).2) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  simp only [Algebra.TensorProduct.tmul_mul_tmul]
  exact Fintype.sum_equiv finProdFinEquiv _ _ (fun p => by simp)

theorem tmul_ne_zero {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {d : ℕ} {e : Fin d → V} (he : LinearIndependent K e) (f : Fin d → W) (r : Fin d)
    (hr : f r ≠ 0) : (∑ i, e i ⊗ₜ[K] f i) ≠ 0 := by
  classical
  obtain ⟨φ, hφ⟩ := eq_sum_coord he r
  intro h
  have h1 := congrArg (contraction (W := W) φ) h
  simp only [map_sum, contraction_tmul, map_zero, hφ, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact hr h1

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)

include hE in
theorem residue_linearIndependent {d : ℕ} {v : Fin d → E} (hv : IsOrthogonal (P := P) v) (g : Fin d → residue P)
    (hg : ∑ s, restrictionMap hE (g s) * restriction (v s) = 0) (s : Fin d) : g s = 0 := by
  by_contra hs
  choose c hc1 hc2 using fun s => residue_surjective (g s)
  have hcs : ‖c s‖ = 1 := (residue_ne_zero_iff (hc1 s)).1 (by rw [hc2]; exact hs)
  have hsum1 : ‖∑ s, c s • v s‖ ≤ 1 := sum_le_of_forall_le hE hv.1 c zero_le_one hc1
  have hres : restriction (∑ s, c s • v s) = 0 := by
    rw [residue_sum _ _ (fun s _ => by
      rw [norm_smul_eq_mul hE]; exact mul_le_one₀ (hc1 s) (norm_nonneg _) (hv.1 s))]
    rw [← hg]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Algebra.smul_def, residue_smul hE (hc1 s) (hv.1 s), hc2]
  have hlt := (residue_eq_zero_iff hsum1).1 hres
  have := hv.2 c s
  linarith

include hE hN in
theorem residue_tmul_left {ι : Type*} [Fintype ι] {K : ℕ} (U : ι → E) (hU : ∀ j, ‖U j‖ ≤ 1)
    (A : Fin K → ι → P) (hA : ∀ k j, ‖A k j‖ ≤ 1) (Mt : Fin K → N) (hM : ∀ k, ‖Mt k‖ ≤ 1)
    (hsmall : ∀ j, ‖∑ k, A k j • Mt k‖ < 1) :
    letI := (restrictionMap hE).toAlgebra; letI := (restrictionMap hN).toAlgebra
    ∑ k, restriction (∑ j, A k j • U j) ⊗ₜ[residue P] restriction (Mt k) = (0 : residue E ⊗[residue P] residue N) := by
  letI := (restrictionMap hE).toAlgebra; letI := (restrictionMap hN).toAlgebra
  have h1 : ∀ k, restriction (∑ j, A k j • U j) = ∑ j, restriction (A k j) • restriction (U j) := fun k => by
    rw [residue_sum _ _ (fun j _ => by
      rw [norm_smul_eq_mul hE]; exact mul_le_one₀ (hA k j) (norm_nonneg _) (hU j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, residue_smul hE (hA k j) (hU j), Algebra.smul_def,
      RingHom.algebraMap_toAlgebra]
  simp only [h1]
  rw [sum_tmul_eq_sum_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 : ∑ k, restriction (A k j) • restriction (Mt k) = restriction (∑ k, A k j • Mt k) := by
    rw [residue_sum _ _ (fun k _ => by
      rw [norm_smul_eq_mul hN]; exact mul_le_one₀ (hA k j) (norm_nonneg _) (hM k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Algebra.smul_def,
      residue_smul hN (hA k j) (hM k)]
  rw [h2, (residue_eq_zero_iff (hsmall j).le).2 (hsmall j), TensorProduct.tmul_zero]

end

section
variable {P E N : Type*} [NormedField P] [IsUltrametricDist P] [NormedField E] [IsUltrametricDist E]
  [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
include hE hN hsph hon

theorem exists_max_coeff {d : ℕ} (v : Fin d → E) (hv : IsOrthogonal (P := P) v) (mm : Fin d → N)
    (h0 : nu P (∑ s, v s ⊗ₜ[P] mm s) ≠ 0) :
    ∃ s0, ‖mm s0‖ = nu P (∑ s, v s ⊗ₜ[P] mm s) ∧ ∀ s, ‖mm s‖ ≤ ‖mm s0‖ := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp [valuation_zero] at h0
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ (fun s => ‖mm s‖)
    Finset.univ_nonempty
  exact ⟨s0, le_antisymm (le_valuation hE hN hsph hon v hv mm rfl s0)
    (valuation_of_isOrthogonal hv rfl (norm_nonneg _) fun s => hs0 s (Finset.mem_univ _)),
    fun s => hs0 s (Finset.mem_univ _)⟩

theorem exists_scaled_representation {d : ℕ} (v : Fin d → E) (hv : IsOrthogonal (P := P) v) (mm : Fin d → N)
    (h0 : nu P (∑ s, v s ⊗ₜ[P] mm s) ≠ 0) :
    ∃ (l : P) (s0 : Fin d), ‖l‖ = nu P (∑ s, v s ⊗ₜ[P] mm s) ∧ l ≠ 0 ∧
      (∀ s, ‖algebraMap P N l⁻¹ * mm s‖ ≤ 1) ∧ ‖algebraMap P N l⁻¹ * mm s0‖ = 1 := by
  obtain ⟨s0, hs0, hsm⟩ := exists_max_coeff hE hN hsph hon v hv mm h0
  obtain ⟨l, hl⟩ := hon _ (valuation_nonneg (∑ s, v s ⊗ₜ[P] mm s))
  have hl0 : l ≠ 0 := by rintro rfl; rw [norm_zero] at hl; exact h0 hl.symm
  have hlpos : 0 < ‖l‖ := norm_pos_iff.2 hl0
  refine ⟨l, s0, hl, hl0, fun s => ?_, ?_⟩
  · rw [norm_mul, hN, norm_inv, hl, ← hs0, inv_mul_le_iff₀ (by rw [hs0, ← hl]; exact hlpos),
      mul_one]
    exact hsm s
  · rw [norm_mul, hN, norm_inv, hl, ← hs0]
    exact inv_mul_cancel₀ (by rw [hs0, ← hl]; exact hlpos.ne')

theorem le_valuation_mul [IsAlgClosed P] (z z' : E ⊗[P] N) : nu P z * nu P z' ≤ nu P (z * z') := by
  classical
  obtain ⟨d, v, mm, hv, rfl⟩ := exists_orthogonal_representation hE hN hsph hon z
  obtain ⟨d', v', mm', hv', rfl⟩ := exists_orthogonal_representation hE hN hsph hon z'
  by_cases h0 : nu P (∑ s, v s ⊗ₜ[P] mm s) = 0
  · rw [h0, zero_mul]; exact valuation_nonneg _
  by_cases h0' : nu P (∑ t, v' t ⊗ₜ[P] mm' t) = 0
  · rw [h0', mul_zero]; exact valuation_nonneg _
  obtain ⟨l, s0, hl, hl0, hnt, hnt0⟩ := exists_scaled_representation hE hN hsph hon v hv mm h0
  obtain ⟨l', t0, hl', hl0', hnt', hnt0'⟩ := exists_scaled_representation hE hN hsph hon v' hv' mm' h0'
  have h0r : IsOrthogonal (P := P) (Fin.elim0 : Fin 0 → E) := ⟨fun i => i.elim0, fun c i => i.elim0⟩
  obtain ⟨b, w, hw, hy, -⟩ := exists_orthonormal_extension hE hsph hon Fin.elim0 h0r (d * d')
    (fun k => v (finProdFinEquiv.symm k).1 * v' (finProdFinEquiv.symm k).2)
  choose A hA using fun k => (Submodule.mem_span_range_iff_exists_fun P).1 (hy k)
  have hzz : (∑ s, v s ⊗ₜ[P] mm s) * (∑ t, v' t ⊗ₜ[P] mm' t) = ∑ q, w q ⊗ₜ[P]
      (∑ k, A k (Sum.inr q) • (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2)) := by
    rw [tmul_representation]
    simp only [← hA]
    rw [sum_tmul_eq_sum_sum, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]
    rfl
  have hbd : ∀ q, ‖∑ k, A k (Sum.inr q) •
      (mm (finProdFinEquiv.symm k).1 * mm' (finProdFinEquiv.symm k).2)‖ ≤
      nu P ((∑ s, v s ⊗ₜ[P] mm s) * (∑ t, v' t ⊗ₜ[P] mm' t)) :=
    fun q => le_valuation hE hN hsph hon w (isOrthogonal_inr hw) _ hzz q
  by_contra hlt
  push_neg at hlt
  have hAle : ∀ k j, ‖A k j‖ ≤ 1 := fun k j => by
    have := hw.2 (A k) j
    rw [hA k, norm_mul, hv.norm_linearCombination_eq hE, hv'.norm_linearCombination_eq hE, mul_one] at this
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
    have hpos : 0 < nu P (∑ s, v s ⊗ₜ[P] mm s) * nu P (∑ t, v' t ⊗ₜ[P] mm' t) :=
      mul_pos (lt_of_le_of_ne (valuation_nonneg _) (Ne.symm h0)) (lt_of_le_of_ne (valuation_nonneg _) (Ne.symm h0'))
    rw [← mul_inv, inv_mul_lt_iff₀ hpos, mul_one]
    exact (hbd q).trans_lt hlt
  letI := (restrictionMap hE).toAlgebra
  letI := (restrictionMap hN).toAlgebra
  haveI : IsAlgClosed (residue P) := isAlgClosed_residueField
  haveI : IsDomain (residue E ⊗[residue P] residue N) := Desingularization.SemistableReduction.RegularModels.GeometricFields.AlgebraicMatroid.isDomain_tensorProduct
  have hli : ∀ {d : ℕ} {v : Fin d → E}, IsOrthogonal (P := P) v →
      LinearIndependent (residue P) (fun s => restriction (v s)) := fun {d v} hv =>
    Fintype.linearIndependent_iff.2 fun g hg s => residue_linearIndependent hE hv g
      (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hg) s
  have hζ := tmul_ne_zero (hli hv) (fun s => restriction (algebraMap P N l⁻¹ * mm s)) s0
    ((residue_ne_zero_iff (hnt s0)).2 hnt0)
  have hζ' := tmul_ne_zero (hli hv') (fun t => restriction (algebraMap P N l'⁻¹ * mm' t)) t0
    ((residue_ne_zero_iff (hnt' t0)).2 hnt0')
  refine mul_ne_zero hζ hζ' ?_
  rw [tmul_representation]
  have hside := residue_tmul_left hE hN (Sum.elim Fin.elim0 w) hw.1 A hAle
    (fun k => (algebraMap P N l⁻¹ * mm (finProdFinEquiv.symm k).1) *
      (algebraMap P N l'⁻¹ * mm' (finProdFinEquiv.symm k).2))
    (fun k => by rw [norm_mul]; exact mul_le_one₀ (hnt _) (norm_nonneg _) (hnt' _)) hsmall
  rw [← hside]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA k, residue_mul (hv.1 _) (hv'.1 _), residue_mul (hnt _) (hnt' _)]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation
