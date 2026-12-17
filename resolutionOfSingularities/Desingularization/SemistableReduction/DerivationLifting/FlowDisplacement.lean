import Desingularization.SemistableReduction.DerivationLifting.EmbeddedTaylorCoordinates
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs

noncomputable def negLastVariableSubst (j : ℕ) (Q : Type u) [CommRing Q] : Option (Fin (j + 1)) → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Q :=
  fun o => o.elim (-X (Sum.inr 0)) fun l' => X (Sum.inl l')

lemma constantCoeff_negLastVariableSubst (j : ℕ) (Q : Type u) [CommRing Q] (o : Option (Fin (j + 1))) : constantCoeff (negLastVariableSubst j Q o) = 0 := by
  rcases o with _ | o <;> simp [negLastVariableSubst]

noncomputable def lastVariableZeroSubst (j : ℕ) (Q : Type u) [CommRing Q] : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1)) Q :=
  Sum.elim (fun l => X l) fun _ => 0

lemma constantCoeff_lastVariableZeroSubst (j : ℕ) (Q : Type u) [CommRing Q] (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (lastVariableZeroSubst j Q s) = 0 := by
  rcases s with s | s <;> simp [lastVariableZeroSubst]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

noncomputable def seriesFlowAtNegLast (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  subst (negLastVariableSubst j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma constantCoeff_seriesFlowAtNegLast (l : Fin (j + 1)) : constantCoeff (seriesFlowAtNegLast Z l) = 0 := by
  rw [seriesFlowAtNegLast, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_negLastVariableSubst j Z.E.Q), constantCoeff_map, (W.flow.1 l).2, map_zero]

noncomputable def seriesFlowWithZero : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (seriesFlowAtNegLast Z) fun _ => 0

lemma constantCoeff_seriesFlowWithZero (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (seriesFlowWithZero Z s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_seriesFlowAtNegLast Z s
  · simp [seriesFlowWithZero]

noncomputable def flowDisplacement (m : Fin (j + 1)) : Y.T.K' := if m = Fin.last j then W.lam else 0

lemma flowDisplacement_mem_perfectField (m : Fin (j + 1)) : ((flowDisplacement (W := W) m : Y.T.K') : P) ∈ Y.T.P₀ := by
  unfold flowDisplacement; split_ifs
  · exact W.lam_mem.1
  · exact zero_mem _

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
include htt

lemma flowHom_eq_C_add_C_mul_X (m : Fin (j + 1)) :
    W.ψ (tt m) = PowerSeries.C (tt m) + PowerSeries.C (flowDisplacement (W := W) m) * PowerSeries.X := by
  unfold flowDisplacement
  by_cases h : m = Fin.last j
  · subst h; rw [if_pos rfl]; exact W.mv _ (htt _)
  · rw [if_neg h, map_zero, zero_mul, add_zero]
    refine W.apply_base_eq_C _ _ ?_ (htt m)
    exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, Fin.val_lt_last h, rfl⟩

omit htt in
lemma isBdd_of_norm_coeff_le (f : PowerSeries Z.N₀) (c : ℝ) (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨c, fun I => by rw [← PowerSeries.coeff_def (s := I) rfl]; exact h _⟩

lemma coeffEmbedding_eq_sub_flowDisplacement_mul (m : Fin (j + 1)) (x c : Y.T.K') (hx : x = tt m) (hc : c = flowDisplacement (W := W) m) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  have hco : ∀ r, PowerSeries.coeff r (W.ψ x) = (if r = 0 then x else 0) + (if r = 1 then c else 0) := by
    intro r
    rw [hx, flowHom_eq_C_add_C_mul_X htt m, ← hc, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> simp
  let a : Z.N₀ := ⟨Z.E.i (x : P), embedding_mem_coeffField Z x⟩
  let cN : Z.N₀ := ⟨Z.E.i (c : P), embedding_mem_coeffField Z c⟩
  let g1 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, isBdd_C Z a⟩
  let gc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN, isBdd_C Z cN⟩
  let gX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, isBdd_of_norm_coeff_le Z _ 1 fun r => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩
  let g2 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN * PowerSeries.X, isBdd_of_norm_coeff_le Z _ ‖cN‖ fun r => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, norm_mul]; split_ifs <;> simp⟩
  have h1 : Z.Z.ζ g1 = Z.Z.ζ (coeffEmbeddingBoundedSeries Z x) + Z.Z.ζ g2 := Z.Z.add (coeffEmbeddingBoundedSeries Z x) g2 g1 (by
    ext r
    simp only [g1, g2, coeffEmbeddingBoundedSeries, a, cN, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hco]
    rcases r with _ | _ | r <;> simp)
  have h2 : Z.Z.ζ g2 = Z.Z.ζ gc * Z.Z.ζ gX := Z.Z.mul gc gX g2 rfl
  rw [Z.Z.cst a g1 rfl] at h1
  rw [Z.Z.cst cN gc rfl, Z.b₀_eq gX rfl] at h2
  rw [coeffEmbedding_eq_seriesEvaluation, eq_sub_iff_add_eq, ← h2, ← h1]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : LevelData p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

theorem subst_seriesFlowWithZero_betaSeries (m : Fin (j + 1)) :
    subst (seriesFlowWithZero Z) (subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m))) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) - C (Z.E.i (flowDisplacement (W := W) m : P)) * X (Sum.inr 0) := by
  have hI := hasSubst_X_inl Z
  have hρ : HasSubst (seriesFlowWithZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_seriesFlowWithZero Z)
  have hG : HasSubst (negLastVariableSubst j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_negLastVariableSubst j Z.E.Q)
  have hφ : HasSubst W.φ := hasSubst_of_constantCoeff_eq_zero fun l => (W.flow.1 l).2
  have hφi : HasSubst (fun o => map (Z.E.i : P →+* Z.E.Q) (W.φ o)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => by rw [constantCoeff_map, (W.flow.1 l).2, map_zero]
  have hsome : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) P)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  have hsomeQ : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  rw [subst_comp_subst_apply hI hρ]
  have e1 : (fun l => subst (seriesFlowWithZero Z) ((X (Sum.inl l)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) =
      fun l => subst (negLastVariableSubst j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    funext fun l => by rw [subst_X hρ]; rfl
  rw [e1, ← subst_comp_subst_apply hφi hG, ← map_subst hφ, W.flow.2.2 m, map_add, map_subst hsome]
  simp only [map_X]
  rw [subst_add hG, subst_comp_subst_apply hsomeQ hG]
  have e3 : (fun l => subst (negLastVariableSubst j Z.E.Q) ((X (some l)) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q) :=
    funext fun l => by rw [subst_X hG]; rfl
  rw [e3]
  by_cases h : m = Fin.last j
  · rw [if_pos h, map_mul, map_C, map_X, subst_mul hG, subst_C, subst_X hG]
    simp [flowDisplacement, h, negLastVariableSubst]
    ring
  · simp [flowDisplacement, h]
    rw [← coe_substAlgHom hG, map_zero]

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial tt I * c I ^ p)
include htt htay hdec

theorem taylorEmbeddedBase_coeffEmbedding_eq_subst_seriesFlowWithZero (y : Y.T.K') : taylorEmbeddedBase Z hT (coeffEmbeddingToBaseField Z y) = subst (seriesFlowWithZero Z) (taylorEmbeddedBase Z hT (coeffEmbeddingToBaseField Z y)) := by
  have hρ : HasSubst (seriesFlowWithZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_seriesFlowWithZero Z)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p tt hdec ((taylorEmbeddedBase Z hT).comp (coeffEmbeddingToBaseField Z))
    ((substAlgHom hρ).toRingHom.comp ((taylorEmbeddedBase Z hT).comp (coeffEmbeddingToBaseField Z))) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F y) this
  · intro m
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have hk : coeffEmbeddingToBaseField Z (tt m) = embeddingToBaseField Z (tt m) - embeddingToBaseField Z (flowDisplacement (W := W) m) * Z.ue (Sum.inr 0) := by
      apply Subtype.ext
      rw [coe_coeffEmbeddingToBaseField, coeffEmbedding_eq_sub_flowDisplacement_mul Z htt m _ _ rfl rfl, ← Z.ue_eq.2 0]
      rfl
    have hb : taylorEmbeddedBase Z hT (Z.ue (Sum.inr 0)) = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
      rw [taylorEmbeddedBase, taylorOfPBasis_apply_coord, Z.ue_eq.2 0]
    rw [hk, map_sub, map_mul, taylorEmbeddedBase_embeddingToBaseField_of_mem_perfectField Z hT _ (flowDisplacement_mem_perfectField m), hb, taylorEmbeddedBase_embeddingToBaseField Z hT, htay, subst_sub hρ,
      subst_mul hρ, subst_C, subst_add hρ, subst_C, subst_X hρ, subst_seriesFlowWithZero_betaSeries]
    simp only [seriesFlowWithZero, Sum.elim_inr]
    ring
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_seriesFlowWithZero Z)]

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.LastVariableCoordinates
