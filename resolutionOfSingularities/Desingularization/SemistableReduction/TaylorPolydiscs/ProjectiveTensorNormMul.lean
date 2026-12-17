import Desingularization.SemistableReduction.TaylorPolydiscs.ProjectiveTensorNormResidue
open scoped NNReal TensorProduct Cardinal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm

section
variable {P E N : Type u} [NormedField P] [IsUltrametricDist P] [NormedField E]
  [IsUltrametricDist E] [NormedField N] [IsUltrametricDist N] [Algebra P E] [Algebra P N]
  (hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖) (hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
include hE hN hsph hon

theorem projectiveTensorNorm_one : projectiveTensorNorm P (1 : E ⊗[P] N) = 1 := by
  rw [Algebra.TensorProduct.one_def, projectiveTensorNorm_tmul hE hN hsph hon, norm_one, norm_one, one_mul]

theorem projectiveTensorNorm_mul [IsAlgClosed P] (z z' : E ⊗[P] N) : projectiveTensorNorm P (z * z') = projectiveTensorNorm P z * projectiveTensorNorm P z' :=
  le_antisymm (projectiveTensorNorm_mul_le hE hN hsph hon z z') (mul_projectiveTensorNorm_le hE hN hsph hon z z')

theorem cardinal_mk_tensorProduct_le : #(E ⊗[P] N) ≤ max ℵ₀ (max #E #N) := by
  have hs : Function.Surjective
      (fun l : List (E × N) => (l.map fun p => p.1 ⊗ₜ[P] p.2).sum) := by
    intro z
    obtain ⟨m, y, n, rfl⟩ := exists_fin_tmul_sum_eq z
    refine ⟨List.ofFn fun t => (y t, n t), ?_⟩
    simp only [List.map_ofFn, List.sum_ofFn]
    rfl
  calc #(E ⊗[P] N) ≤ #(List (E × N)) := Cardinal.mk_le_of_surjective hs
    _ ≤ max ℵ₀ #(E × N) := Cardinal.mk_list_le_max _
    _ ≤ max ℵ₀ (max #E #N) := by
        refine max_le (le_max_left _ _) ?_
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact (Cardinal.mul_le_max _ _).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem exists_ultrametric_field_ringHom_norm_eq [IsAlgClosed P] : ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H)
    (ψ : E ⊗[P] N →+* H), (∀ z, ‖ψ z‖ = projectiveTensorNorm P z) ∧ #H ≤ max ℵ₀ (max #E #N) := by
  let vR : Valuation (E ⊗[P] N) ℝ≥0 :=
    { toFun := fun z => (projectiveTensorNorm P z).toNNReal
      map_zero' := by simp [projectiveTensorNorm_zero]
      map_one' := by simp [projectiveTensorNorm_one hE hN hsph hon]
      map_mul' := fun a b => by rw [projectiveTensorNorm_mul hE hN hsph hon, Real.toNNReal_mul (projectiveTensorNorm_nonneg _)]
      map_add_le_max' := fun a b =>
        (Real.toNNReal_le_toNNReal (projectiveTensorNorm_add_le_max hE hN hsph hon a b)).trans_eq
          (Monotone.map_max (fun _ _ h => Real.toNNReal_mono h)) }
  have hv : ∀ z, (vR z : ℝ) = projectiveTensorNorm P z := fun z => Real.coe_toNNReal _ (projectiveTensorNorm_nonneg z)
  have hv0 : ∀ z, vR z = 0 → z = 0 := fun z h =>
    eq_zero_of_projectiveTensorNorm_eq_zero hE hN hsph hon (by rw [← hv, h]; rfl)
  have : Nontrivial (E ⊗[P] N) := ⟨⟨1, 0, fun h => by
    have := projectiveTensorNorm_one hE hN hsph hon (E := E) (N := N)
    rw [h, projectiveTensorNorm_zero] at this; exact zero_ne_one this⟩⟩
  have : NoZeroDivisors (E ⊗[P] N) := ⟨fun {a b} h => by
    have := congrArg vR h
    rw [map_mul, map_zero, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact Or.inl (hv0 _ h1)
    · exact Or.inr (hv0 _ h1)⟩
  have : IsDomain (E ⊗[P] N) := NoZeroDivisors.to_isDomain _
  have hS : nonZeroDivisors (E ⊗[P] N) ≤ vR.supp.primeCompl := by
    intro r hr hsupp
    exact nonZeroDivisors.ne_zero hr (hv0 r ((Valuation.mem_supp_iff _ _).1 hsupp))
  let w : Valuation (FractionRing (E ⊗[P] N)) ℝ≥0 := vR.extendToLocalization hS _
  have hw : ∀ r, w (algebraMap _ (FractionRing (E ⊗[P] N)) r) = vR r := fun r =>
    Valuation.extendToLocalization_apply_map_apply vR hS _ r
  let av : AbsoluteValue (FractionRing (E ⊗[P] N)) ℝ :=
    { toFun := fun a => (w a : ℝ)
      map_mul' := fun a b => by simp
      nonneg' := fun a => (w a).2
      eq_zero' := fun a => by
        simp only [NNReal.coe_eq_zero]
        exact Valuation.zero_iff w
      add_le' := fun a b => by
        have := w.map_add a b
        have h2 : (w (a + b) : ℝ) ≤ max (w a : ℝ) (w b : ℝ) := by
          rw [← NNReal.coe_max]; exact_mod_cast this
        exact h2.trans (max_le_add_of_nonneg (w a).2 (w b).2) }
  let ψ : E ⊗[P] N →+* WithAbs av :=
    (WithAbs.equiv av).symm.toRingHom.comp (algebraMap _ (FractionRing (E ⊗[P] N)))
  have hψ : ∀ z, ‖ψ z‖ = projectiveTensorNorm P z := by
    intro z
    rw [WithAbs.norm_eq_apply_ofAbs]
    show (w _ : ℝ) = _
    have : (ψ z).ofAbs = algebraMap _ (FractionRing (E ⊗[P] N)) z := rfl
    rw [this, hw, hv]
  have hum : IsUltrametricDist (WithAbs av) := by
    refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => ?_
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    show (w _ : ℝ) ≤ max (w _ : ℝ) (w _ : ℝ)
    rw [← NNReal.coe_max]
    exact_mod_cast w.map_add _ _
  refine ⟨WithAbs av, inferInstance, hum, ψ, hψ, ?_⟩
  have hT := cardinal_mk_tensorProduct_le hE hN hsph hon (P := P) (E := E) (N := N)
  calc #(WithAbs av) = #(FractionRing (E ⊗[P] N)) :=
        Cardinal.mk_congr (WithAbs.equiv av).toEquiv
    _ ≤ #((E ⊗[P] N) × nonZeroDivisors (E ⊗[P] N)) := Cardinal.mk_le_of_surjective
        (f := fun p : (E ⊗[P] N) × nonZeroDivisors (E ⊗[P] N) =>
          IsLocalization.mk' (FractionRing (E ⊗[P] N)) p.1 p.2) (fun x => by
          obtain ⟨p, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (E ⊗[P] N)) x
          exact ⟨p, h⟩)
    _ ≤ #(E ⊗[P] N) * #(E ⊗[P] N) := by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        exact mul_le_mul' le_rfl (Cardinal.mk_le_of_injective Subtype.val_injective)
    _ ≤ max ℵ₀ (max #E #N) :=
        (Cardinal.mul_le_max _ _).trans (max_le (max_le hT hT) (le_max_left _ _))

theorem norm_coeff_le_projectiveTensorNorm_of_lower_bound {r : ℕ} (x : Fin r → E) (hx : ∀ (c : Fin r → P) s, ‖c s‖ ≤ ‖∑ s', c s' • x s'‖)
    (c : Fin r → N) (s : Fin r) : ‖c s‖ ≤ projectiveTensorNorm P (∑ s', x s' ⊗ₜ[P] c s') := by
  classical
  have hli : LinearIndependent P x := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have := hx g i
    rw [hg, norm_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_eq_ite_of_linearIndependent hli s
  have h0r : IsNormOrthonormal (P := P) (Fin.elim0 : Fin 0 → E) := ⟨fun i => i.elim0, fun c i => i.elim0⟩
  obtain ⟨b, w, hw, hy, hws⟩ := exists_isNormOrthonormal_extension_span hE hsph hon Fin.elim0 h0r r x
  choose A hA using fun t => (Submodule.mem_span_range_iff_exists_fun P).1 (hy t)
  have hrep : ∑ s', x s' ⊗ₜ[P] c s' = ∑ q, w q ⊗ₜ[P] (∑ t, A t (Sum.inr q) • c t) := by
    calc ∑ s', x s' ⊗ₜ[P] c s' = ∑ t, (∑ j, A t j • Sum.elim Fin.elim0 w j) ⊗ₜ[P] c t := by
          simp only [hA]
      _ = _ := by rw [sum_tmul_sum_smul_eq, Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add]; rfl
  have h1 := congrArg (contractWithLinearForm (W := N) φ) hrep
  simp only [map_sum, contractWithLinearForm_tmul, hφ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1
  rw [h1]
  refine norm_sum_le_of_norm_le _ _ (projectiveTensorNorm_nonneg _) fun q _ => ?_
  rw [norm_smul_eq_mul hN]
  have hwq : w q ∈ Submodule.span P (Set.range x) := by
    have := hws q
    rwa [Set.range_eq_empty, Set.empty_union] at this
  have hφq : ‖φ (w q)‖ ≤ 1 := (norm_coordinate_apply_le_norm hx hφ hwq).trans ((isNormOrthonormal_of_sum_elim_right hw).1 q)
  calc ‖φ (w q)‖ * ‖∑ t, A t (Sum.inr q) • c t‖ ≤ 1 * projectiveTensorNorm P (∑ s', x s' ⊗ₜ[P] c s') :=
        mul_le_mul hφq (norm_coeff_le_projectiveTensorNorm hE hN hsph hon w (isNormOrthonormal_of_sum_elim_right hw) _ hrep q) (norm_nonneg _)
          zero_le_one
    _ = _ := one_mul _

end
end Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm
