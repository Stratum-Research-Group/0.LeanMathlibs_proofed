import Desingularization.LogResolution.PolydiscSubstitutions.TaylorEmbeddedCoords
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

noncomputable def substNoneNegInr (j : ℕ) (Q : Type u) [CommRing Q] : Option (Fin (j + 1)) → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Q :=
  fun o => o.elim (-X (Sum.inr 0)) fun l' => X (Sum.inl l')

lemma constantCoeff_substNoneNegInr (j : ℕ) (Q : Type u) [CommRing Q] (o : Option (Fin (j + 1))) : constantCoeff (substNoneNegInr j Q o) = 0 := by
  rcases o with _ | o <;> simp [substNoneNegInr]

noncomputable def substInrZero (j : ℕ) (Q : Type u) [CommRing Q] : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1)) Q :=
  Sum.elim (fun l => X l) fun _ => 0

lemma constantCoeff_substInrZero (j : ℕ) (Q : Type u) [CommRing Q] (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (substInrZero j Q s) = 0 := by
  rcases s with s | s <;> simp [substInrZero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

noncomputable def flowSeriesSubst (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  subst (substNoneNegInr j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma constantCoeff_flowSeriesSubst (l : Fin (j + 1)) : constantCoeff (flowSeriesSubst Z l) = 0 := by
  rw [flowSeriesSubst, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q), constantCoeff_map, (W.flow.1 l).2, map_zero]

noncomputable def flowSeriesSumZero : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (flowSeriesSubst Z) fun _ => 0

lemma constantCoeff_flowSeriesSumZero (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (flowSeriesSumZero Z s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_flowSeriesSubst Z s
  · simp [flowSeriesSumZero]

noncomputable def flowDisplacement (m : Fin (j + 1)) : Y.T.K' := if m = Fin.last j then W.lam else 0

lemma flowDisplacement_mem_perfectSubfield (m : Fin (j + 1)) : ((flowDisplacement (W := W) m : Y.T.K') : P) ∈ Y.T.P₀ := by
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
    refine W.apply_eq_C_of_base _ _ ?_ (htt m)
    exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, Fin.val_lt_last h, rfl⟩

omit htt in
lemma hasBoundedCoeffs_of_norm_coeff_le (f : PowerSeries Z.N₀) (c : ℝ) (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨c, fun I => by rw [← PowerSeries.coeff_def (s := I) rfl]; exact h _⟩

lemma coeffFieldEmbedding_eq_sub_flowDisplacement_mul (m : Fin (j + 1)) (x c : Y.T.K') (hx : x = tt m) (hc : c = flowDisplacement (W := W) m) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  have hco : ∀ r, PowerSeries.coeff r (W.ψ x) = (if r = 0 then x else 0) + (if r = 1 then c else 0) := by
    intro r
    rw [hx, flowHom_eq_C_add_C_mul_X htt m, ← hc, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> simp
  let a : Z.N₀ := ⟨Z.E.i (x : P), embedding_mem_imageAmbientField Z x⟩
  let cN : Z.N₀ := ⟨Z.E.i (c : P), embedding_mem_imageAmbientField Z c⟩
  let g1 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, hasBoundedCoeffs_C Z a⟩
  let gc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN, hasBoundedCoeffs_C Z cN⟩
  let gX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, hasBoundedCoeffs_of_norm_coeff_le Z _ 1 fun r => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩
  let g2 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN * PowerSeries.X, hasBoundedCoeffs_of_norm_coeff_le Z _ ‖cN‖ fun r => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, norm_mul]; split_ifs <;> simp⟩
  have h1 : Z.Z.ζ g1 = Z.Z.ζ (kappaBoundedSeries Z x) + Z.Z.ζ g2 := Z.Z.add (kappaBoundedSeries Z x) g2 g1 (by
    ext r
    simp only [g1, g2, kappaBoundedSeries, a, cN, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hco]
    rcases r with _ | _ | r <;> simp)
  have h2 : Z.Z.ζ g2 = Z.Z.ζ gc * Z.Z.ζ gX := Z.Z.mul gc gX g2 rfl
  rw [Z.Z.cst a g1 rfl] at h1
  rw [Z.Z.cst cN gc rfl, Z.b₀_eq gX rfl] at h2
  rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries, eq_sub_iff_add_eq, ← h2, ← h1]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

theorem subst_flowSeriesSumZero_normalFormSeries (m : Fin (j + 1)) :
    subst (flowSeriesSumZero Z) (subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m))) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) - C (Z.E.i (flowDisplacement (W := W) m : P)) * X (Sum.inr 0) := by
  have hI := hasSubst_X_inl Z
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have hG : HasSubst (substNoneNegInr j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q)
  have hφ : HasSubst W.φ := hasSubst_of_constantCoeff_eq_zero fun l => (W.flow.1 l).2
  have hφi : HasSubst (fun o => map (Z.E.i : P →+* Z.E.Q) (W.φ o)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => by rw [constantCoeff_map, (W.flow.1 l).2, map_zero]
  have hsome : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) P)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  have hsomeQ : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  rw [subst_comp_subst_apply hI hρ]
  have e1 : (fun l => subst (flowSeriesSumZero Z) ((X (Sum.inl l)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) =
      fun l => subst (substNoneNegInr j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    funext fun l => by rw [subst_X hρ]; rfl
  rw [e1, ← subst_comp_subst_apply hφi hG, ← map_subst hφ, W.flow.2.2 m, map_add, map_subst hsome]
  simp only [map_X]
  rw [subst_add hG, subst_comp_subst_apply hsomeQ hG]
  have e3 : (fun l => subst (substNoneNegInr j Z.E.Q) ((X (some l)) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q) :=
    funext fun l => by rw [subst_X hG]; rfl
  rw [e3]
  by_cases h : m = Fin.last j
  · rw [if_pos h, map_mul, map_C, map_X, subst_mul hG, subst_C, subst_X hG]
    simp [flowDisplacement, h, substNoneNegInr]
    ring
  · simp [flowDisplacement, h]
    rw [← coe_substAlgHom hG, map_zero]

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
include htt htay hdec

theorem taylorEmbeddedCoords_coeffFieldEmbedding_eq_subst (y : Y.T.K') : taylorEmbeddedCoords Z hT (coeffFieldEmbeddingToCoeffSubfield Z y) = subst (flowSeriesSumZero Z) (taylorEmbeddedCoords Z hT (coeffFieldEmbeddingToCoeffSubfield Z y)) := by
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p tt hdec ((taylorEmbeddedCoords Z hT).comp (coeffFieldEmbeddingToCoeffSubfield Z))
    ((substAlgHom hρ).toRingHom.comp ((taylorEmbeddedCoords Z hT).comp (coeffFieldEmbeddingToCoeffSubfield Z))) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F y) this
  · intro m
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have hk : coeffFieldEmbeddingToCoeffSubfield Z (tt m) = embeddingToCoeffSubfield Z (tt m) - embeddingToCoeffSubfield Z (flowDisplacement (W := W) m) * Z.ue (Sum.inr 0) := by
      apply Subtype.ext
      rw [coe_coeffFieldEmbeddingToCoeffSubfield, coeffFieldEmbedding_eq_sub_flowDisplacement_mul Z htt m _ _ rfl rfl, ← Z.ue_eq.2 0]
      rfl
    have hb : taylorEmbeddedCoords Z hT (Z.ue (Sum.inr 0)) = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
      rw [taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Z.ue_eq.2 0]
    rw [hk, map_sub, map_mul, taylorEmbeddedCoords_embeddingToCoeffSubfield_of_mem Z hT _ (flowDisplacement_mem_perfectSubfield m), hb, taylorEmbeddedCoords_embeddingToCoeffSubfield Z hT, htay, subst_sub hρ,
      subst_mul hρ, subst_C, subst_add hρ, subst_C, subst_X hρ, subst_flowSeriesSumZero_normalFormSeries]
    simp only [flowSeriesSumZero, Sum.elim_inr]
    ring
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)]

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
