import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IrreducibleEvaluationNorms
open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers

open Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower Finset

section
variable {C B K N' : Type u} [NormedField C] [NormedField B] [NormedField K] [NormedField N']
  [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
  [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N']
  {pb : PowerBasis B K} {x : B ⊗[C] N' → ℝ} {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] {ψ : B ⊗[C] N' →+* Ω} {ρ : Fin pb.dim → Ω} {φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)}

theorem exists_separating_of_isFiberPointData (hB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) (hx : x ∈ tensorSpectrum C B N') (hP : IsFiberPointData pb x ψ ρ φ)
    (j₀ : Fin pb.dim) : ∃ (h : K ⊗[C] N') (δ : ℝ), ‖φ j₀ h‖ < δ ∧
      ∀ j, ‖φ j h‖ ≤ δ → (fun t => ‖φ j t‖) = fun t => ‖φ j₀ t‖ := by
  classical
  set Lsub := (Subfield.closure (Set.range ψ)).topologicalClosure
  have hFL : ∀ r, ψ r ∈ Lsub := fun r =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨r, rfl⟩)
  haveI : CompleteSpace Lsub := (Subfield.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨c, hc0, hc1⟩ := hB
  letI : NontriviallyNormedField Lsub :=
    { (inferInstance : NormedField Lsub) with
      non_trivial := ⟨⟨ψ (c⁻¹ ⊗ₜ 1), hFL _⟩, by
        show 1 < ‖ψ (c⁻¹ ⊗ₜ 1)‖
        rw [hP.hψ, apply_tmul_of_mem_tensorSpectrum hx, norm_one, mul_one, norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hc0)).2 hc1⟩ }
  let ψ' : B ⊗[C] N' →+* Lsub := ψ.codRestrict Lsub hFL
  have hroot : ∀ j, ((minpoly B pb.gen).map (ψ'.comp Algebra.TensorProduct.includeLeftRingHom)).eval₂
      Lsub.subtype (ρ j) = 0 := by
    intro j
    rw [eval₂_map]
    have e : Lsub.subtype.comp (ψ'.comp Algebra.TensorProduct.includeLeftRingHom) =
        ψ.comp Algebra.TensorProduct.includeLeftRingHom := rfl
    rw [e, ← eval_map, hP.fac, eval_prod]
    exact prod_eq_zero (mem_univ j) (by simp)
  have hint : IsIntegral Lsub (ρ j₀) :=
    ⟨_, (minpoly.monic pb.isIntegral_gen).map _, hroot j₀⟩
  set P := minpoly Lsub (ρ j₀)
  have hPirr : Irreducible P := minpoly.irreducible hint
  have hP0 : P.eval₂ Lsub.subtype (ρ j₀) = 0 := minpoly.aeval Lsub (ρ j₀)
  have hpt : ∀ j, P.eval₂ Lsub.subtype (ρ j) = 0 → (fun t => ‖φ j t‖) = fun t => ‖φ j₀ t‖ := by
    intro j hj
    funext t
    obtain ⟨a, rfl⟩ := exists_eq_sum_includeTensor_mul_genTensor_pow pb t
    have e : ∀ j', φ j' (∑ k, includeTensor C N' (a k) * genTensor C N' pb ^ (k : ℕ)) =
        (∑ k, Polynomial.C (ψ' (a k)) * X ^ (k : ℕ)).eval₂ Lsub.subtype (ρ j') := by
      intro j'
      simp only [map_sum, map_mul, map_pow, hP.hι, hP.gen, eval₂_finsetSum, eval₂_mul, eval₂_C,
        eval₂_X_pow]
      rfl
    rw [e, e]
    exact norm_eval₂_eq_of_irreducible_of_roots Lsub.subtype (fun _ => rfl) hPirr hj hP0 _
  let f : Fin pb.dim → ℝ := fun j =>
    if P.eval₂ Lsub.subtype (ρ j) = 0 then 1 else ‖P.eval₂ Lsub.subtype (ρ j)‖
  set ε := univ.inf' ⟨j₀, mem_univ _⟩ f with hεdef
  have hε : 0 < ε := by
    obtain ⟨j, -, hj1⟩ := exists_mem_eq_inf' (⟨j₀, mem_univ _⟩ : (univ : Finset (Fin pb.dim)).Nonempty) f
    rw [hεdef, hj1]
    by_cases h : P.eval₂ Lsub.subtype (ρ j) = 0
    · simp [f, h]
    · simp only [f, h, if_false]; exact norm_pos_iff.2 h
  have hεle : ∀ j, P.eval₂ Lsub.subtype (ρ j) ≠ 0 → ε ≤ ‖P.eval₂ Lsub.subtype (ρ j)‖ := by
    intro j hj
    have := inf'_le f (mem_univ j)
    simpa [f, hj] using this
  set d := P.natDegree
  set M : ℝ := 1 + ∑ j, ‖ρ j‖
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun j _ => norm_nonneg _)
  have hMρ : ∀ j, ‖ρ j‖ ≤ M := fun j =>
    (single_le_sum (fun j _ => norm_nonneg (ρ j)) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hMd : 0 < M ^ d := pow_pos (lt_of_lt_of_le one_pos hM1) d
  set η := ε / (4 * M ^ d)
  have hη : 0 < η := div_pos hε (by positivity)
  have happ : ∀ i, ∃ a b : B ⊗[C] N', ψ b ≠ 0 ∧ ‖(P.coeff i : Ω) - ψ a / ψ b‖ < η := by
    intro i
    have hmem : (P.coeff i : Ω) ∈ closure ((Subfield.closure (Set.range ψ) : Subfield Ω) : Set Ω) :=
      (P.coeff i).2
    obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.1 hmem η hη
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_closure_range ψ hq
    exact ⟨a, b, hb, by rw [← dist_eq_norm]; exact hdist⟩
  choose a b hb happ using happ
  set s := range (d + 1)
  set bb := ∏ i ∈ s, b i
  have hbb : ψ bb ≠ 0 := by rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => hb i
  let h : K ⊗[C] N' := ∑ i ∈ s, includeTensor C N' (a i * ∏ k ∈ s.erase i, b k) * genTensor C N' pb ^ i
  have hφh : ∀ j, φ j h = ψ bb * ∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i := by
    intro j
    rw [show ψ bb = ∏ k ∈ s, ψ (b k) from map_prod ψ b s, mul_sum]
    simp only [h, map_sum, map_mul, map_pow, hP.hι, hP.gen, map_prod]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase s (fun k => ψ (b k)) hi]
    have := hb i
    field_simp
  have hPρ : ∀ j, P.eval₂ Lsub.subtype (ρ j) = ∑ i ∈ s, (P.coeff i : Ω) * ρ j ^ i := fun j => by
    rw [eval₂_eq_sum_range]; rfl
  have herr : ∀ j, ‖∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i - P.eval₂ Lsub.subtype (ρ j)‖ ≤ ε / 4 := by
    intro j
    rw [hPρ, ← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [← sub_mul, norm_mul, norm_pow, norm_sub_rev]
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have h1 : ‖ρ j‖ ^ i ≤ M ^ d :=
      (pow_le_pow_left₀ (norm_nonneg _) (hMρ j) i).trans (pow_le_pow_right₀ hM1 hi')
    calc ‖(P.coeff i : Ω) - ψ (a i) / ψ (b i)‖ * ‖ρ j‖ ^ i ≤ η * M ^ d :=
          mul_le_mul (happ i).le h1 (by positivity) hη.le
      _ = ε / 4 := by simp only [η]; field_simp
  have hψbb : 0 < ‖ψ bb‖ := norm_pos_iff.2 hbb
  refine ⟨h, ‖ψ bb‖ * (ε / 2), ?_, fun j hj => hpt j (by_contra fun hne => ?_)⟩
  · rw [hφh, norm_mul]
    have := herr j₀
    rw [hP0, sub_zero] at this
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt this (by linarith)) hψbb
  · have hge := hεle j hne
    have hS : ‖∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i‖ = ‖P.eval₂ Lsub.subtype (ρ j)‖ := by
      have hlt : ‖∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i - P.eval₂ Lsub.subtype (ρ j)‖ <
          ‖P.eval₂ Lsub.subtype (ρ j)‖ := by have := herr j; linarith
      rw [← add_sub_cancel (P.eval₂ Lsub.subtype (ρ j)) (∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i),
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
    rw [hφh, norm_mul, hS] at hj
    have := mul_le_mul_of_nonneg_left hge hψbb.le
    nlinarith

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers
