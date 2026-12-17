import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.TaylorExtension
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting

noncomputable def initialGroup (j : ℕ) (Q : Type u) [CommRing Q] : Option (Fin (j + 1)) → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Q :=
  fun o => o.elim (-X (Sum.inr 0)) fun l' => X (Sum.inl l')

lemma generatingSeries_const (j : ℕ) (Q : Type u) [CommRing Q] (o : Option (Fin (j + 1))) : constantCoeff (initialGroup j Q o) = 0 := by
  rcases o with _ | o <;> simp [initialGroup]

noncomputable def initialExceptionalDivisor (j : ℕ) (Q : Type u) [CommRing Q] : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1)) Q :=
  Sum.elim (fun l => X l) fun _ => 0

lemma errorSeries_const (j : ℕ) (Q : Type u) [CommRing Q] (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (initialExceptionalDivisor j Q s) = 0 := by
  rcases s with s | s <;> simp [initialExceptionalDivisor]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W)

noncomputable def phi (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  subst (initialGroup j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma coordinateChange_const (l : Fin (j + 1)) : constantCoeff (phi Z l) = 0 := by
  rw [phi, constantCoeff_subst_zero (generatingSeries_const j Z.E.Q), constantCoeff_map, (W.flow.1 l).2, map_zero]

noncomputable def rho : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (phi Z) fun _ => 0

lemma restriction_const (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (rho Z s) = 0 := by
  rcases s with s | s
  · exact coordinateChange_const Z s
  · simp [rho]

noncomputable def constantCoeff (m : Fin (j + 1)) : Y.T.K' := if m = Fin.last j then W.lam else 0

lemma constantCoeff_initialSeries (m : Fin (j + 1)) : ((constantCoeff (W := W) m : Y.T.K') : P) ∈ Y.T.P₀ := by
  unfold constantCoeff; split_ifs
  · exact W.lam_mem.1
  · exact zero_mem _

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
include htt

lemma substitution_parameter (m : Fin (j + 1)) :
    W.ψ (tt m) = PowerSeries.C (tt m) + PowerSeries.C (constantCoeff (W := W) m) * PowerSeries.X := by
  unfold constantCoeff
  by_cases h : m = Fin.last j
  · subst h; rw [if_pos rfl]; exact W.mv _ (htt _)
  · rw [if_neg h, map_zero, zero_mul, add_zero]
    refine W.base_invariant _ _ ?_ (htt m)
    exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, Fin.val_lt_last h, rfl⟩

omit htt in
lemma isBounded_of (f : PowerSeries Z.N₀) (c : ℝ) (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ c) : IsBounded f :=
  ⟨c, fun I => by rw [← PowerSeries.coeff_def (s := I) rfl]; exact h _⟩

lemma residueMap_parameter (m : Fin (j + 1)) (x c : Y.T.K') (hx : x = tt m) (hc : c = constantCoeff (W := W) m) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  have hco : ∀ r, PowerSeries.coeff r (W.ψ x) = (if r = 0 then x else 0) + (if r = 1 then c else 0) := by
    intro r
    rw [hx, substitution_parameter htt m, ← hc, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> simp
  let a : Z.N₀ := ⟨Z.E.i (x : P), firstCoord_mem_maximalIdeal Z x⟩
  let cN : Z.N₀ := ⟨Z.E.i (c : P), firstCoord_mem_maximalIdeal Z c⟩
  let g1 : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C a, isBounded_C Z a⟩
  let gc : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C cN, isBounded_C Z cN⟩
  let gX : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.X, isBounded_of Z _ 1 fun r => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩
  let g2 : {f : PowerSeries Z.N₀ // IsBounded f} := ⟨PowerSeries.C cN * PowerSeries.X, isBounded_of Z _ ‖cN‖ fun r => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, norm_mul]; split_ifs <;> simp⟩
  have h1 : Z.Z.ζ g1 = Z.Z.ζ (coefficient Z x) + Z.Z.ζ g2 := Z.Z.add (coefficient Z x) g2 g1 (by
    ext r
    simp only [g1, g2, coefficient, a, cN, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hco]
    rcases r with _ | _ | r <;> simp)
  have h2 : Z.Z.ζ g2 = Z.Z.ζ gc * Z.Z.ζ gX := Z.Z.mul gc gX g2 rfl
  rw [Z.Z.cst a g1 rfl] at h1
  rw [Z.Z.cst cN gc rfl, Z.b₀_eq gX rfl] at h2
  rw [thirdCoord_eq, eq_sub_iff_add_eq, ← h2, ← h1]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : ChartDatum p η t (j + 1) hj .flat} {W : FlowDatum Y} (Z : InitialData W) [CharP Z.E.Q p] [Fact p.Prime]
  (hT : taylorExpansion.{u} p)

theorem flow_zero (m : Fin (j + 1)) :
    subst (rho Z) (subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m))) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) - C (Z.E.i (constantCoeff (W := W) m : P)) * X (Sum.inr 0) := by
  have hI := hasSubst_inl Z
  have hρ : HasSubst (rho Z) := hasSubst_zero (restriction_const Z)
  have hG : HasSubst (initialGroup j Z.E.Q) := hasSubst_zero (generatingSeries_const j Z.E.Q)
  have hφ : HasSubst W.φ := hasSubst_zero fun l => (W.flow.1 l).2
  have hφi : HasSubst (fun o => map (Z.E.i : P →+* Z.E.Q) (W.φ o)) :=
    hasSubst_zero fun l => by rw [constantCoeff_map, (W.flow.1 l).2, map_zero]
  have hsome : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) P)) :=
    hasSubst_zero fun l => constantCoeff_X _
  have hsomeQ : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_zero fun l => constantCoeff_X _
  rw [subst_comp_subst_apply hI hρ]
  have e1 : (fun l => subst (rho Z) ((X (Sum.inl l)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) =
      fun l => subst (initialGroup j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    funext fun l => by rw [subst_X hρ]; rfl
  rw [e1, ← subst_comp_subst_apply hφi hG, ← map_subst hφ, W.flow.2.2 m, map_add, map_subst hsome]
  simp only [map_X]
  rw [subst_add hG, subst_comp_subst_apply hsomeQ hG]
  have e3 : (fun l => subst (initialGroup j Z.E.Q) ((X (some l)) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q) :=
    funext fun l => by rw [subst_X hG]; rfl
  rw [e3]
  by_cases h : m = Fin.last j
  · rw [if_pos h, map_mul, map_C, map_X, subst_mul hG, subst_C, subst_X hG]
    simp [constantCoeff, h, initialGroup]
    ring
  · simp [constantCoeff, h]
    rw [← coe_substAlgHom hG, map_zero]

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial tt I * c I ^ p)
include htt htay hdec

theorem truncation_thirdCoord_eq_self (y : Y.T.K') : TaylorExtension Z hT (compositumField Z y) = subst (rho Z) (TaylorExtension Z hT (compositumField Z y)) := by
  have hρ : HasSubst (rho Z) := hasSubst_zero (restriction_const Z)
  have := eq_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p tt hdec ((TaylorExtension Z hT).comp (compositumField Z))
    ((substAlgHom hρ).toRingHom.comp ((TaylorExtension Z hT).comp (compositumField Z))) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F y) this
  · intro m
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have hk : compositumField Z (tt m) = inclusionField Z (tt m) - inclusionField Z (constantCoeff (W := W) m) * Z.ue (Sum.inr 0) := by
      apply Subtype.ext
      rw [thirdCoord_valuation, residueMap_parameter Z htt m _ _ rfl rfl, ← Z.ue_eq.2 0]
      rfl
    have hb : TaylorExtension Z hT (Z.ue (Sum.inr 0)) = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
      rw [TaylorExtension, coordinateExpansion_generator, Z.ue_eq.2 0]
    rw [hk, map_sub, map_mul, truncation_secondCoord_initialSeries Z hT _ (constantCoeff_initialSeries m), hb, truncation_secondCoord Z hT, htay, subst_sub hρ,
      subst_mul hρ, subst_C, subst_add hρ, subst_C, subst_X hρ, flow_zero]
    simp only [rho, Sum.elim_inr]
    ring
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_zero (restriction_const Z)]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.StandardCoordinates
