import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.WitnessRealization
open scoped NNReal TensorProduct
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation

section
variable {H A : Type u} [NormedField H] [NormedField A]

lemma isometry_tsum [CompleteSpace H] [CompleteSpace A] (φ : H →+* A) (hφ : iso φ) {ι : Type*}
    (f : ι → H) : φ (∑' i, f i) = ∑' i, φ (f i) := by
  have hc : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous
  by_cases hs : Summable f
  · exact ((hs.hasSum.map φ hc).tsum_eq).symm
  · have hs' : ¬ Summable fun i => φ (f i) := by
      intro h
      apply hs
      rw [summable_iff_cauchySeq_finset] at h ⊢
      rw [cauchySeq_finset_iff_vanishing_norm] at h ⊢
      intro ε hε
      obtain ⟨s, hs⟩ := h ε hε
      refine ⟨s, fun t ht => ?_⟩
      have := hs t ht
      rwa [← map_sum, hφ] at this
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs', map_zero]

lemma isometry_eval [CompleteSpace H] [CompleteSpace A] (φ : H →+* A) (hφ : iso φ) {σ : Type}
    (a : σ → H) (f : MvPowerSeries σ H) : evalAt (fun m => φ (a m)) (map φ f) = φ (evalAt a f) := by
  unfold evalAt
  rw [isometry_tsum φ hφ]
  congr 1
  funext I
  rw [coeff_map, map_mul, map_finsuppProd]
  simp [map_pow]

lemma map_inv {m : ℕ} {K L : Type u} [Field K] [Field L] (f : K →+* L) (M : Matrix (Fin m) (Fin m) K) :
    (M.map f)⁻¹ = M⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : (M.map f).det = f M.det := (RingHom.map_det f M).symm
  have h2 : (M.map f).adjugate = M.adjugate.map f := (RingHom.map_adjugate f M).symm
  rw [h1, h2, Ring.inverse_eq_inv', Ring.inverse_eq_inv', ← map_inv₀]
  ext i j
  simp [Matrix.smul_apply]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ} {G : GlobalFrame p j P} {β : Fin j → G.O}
  {Kh : Subfield G.E} {γ : ℝ} (L : Level p G β Kh γ)
  {H A : Type u} [NormedField H] [NormedField A] [CompleteSpace H] [CompleteSpace A]

lemma map_point (φ : H →+* A) (hφ : iso φ) {ι : G.E →+* H} {x e : Fin j → H} {T : G.E →+* H}
    (h : L.point ι x e T) : L.point (φ.comp ι) (fun m => φ (x m)) (fun m => φ (e m)) (φ.comp T) := by
  obtain ⟨h1, h2, h3⟩ := h
  have k1 : ∀ (ι' : G.E →+* H) (f : MvPowerSeries (Fin j) G.E),
      map (φ.comp ι') f = map φ (map ι' f) := fun ι' f => by rw [MvPowerSeries.map_comp]; rfl
  refine ⟨fun m => by show ‖φ (e m)‖ < 1; rw [hφ]; exact h1 m, fun m => ?_, fun a => ?_⟩
  · rw [k1, isometry_eval φ hφ, h2 m, RingHom.comp_assoc, k1, isometry_eval φ hφ]
  · rw [RingHom.comp_apply, h3 a, k1, isometry_eval φ hφ]

lemma matrix_entry_eq {m₀ : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (φ : H →+* A) (T₁ T₂ : G.E →+* H)
    (a b : Fin m₀) : (M.map (φ.comp T₂) * (M.map (φ.comp T₁))⁻¹) a b =
      φ ((M.map T₂ * (M.map T₁)⁻¹) a b) := by
  have hm : ∀ T : G.E →+* H, M.map (φ.comp T) = (M.map T).map φ := fun T => by
    rw [Matrix.map_map]; rfl
  rw [hm, hm, map_inv, ← Matrix.map_mul, Matrix.map_apply]

lemma isometry_of_le {m₀ : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (φ : H →+* A) (hφ : iso φ)
    (T₁ T₂ : G.E →+* H) (c : ℝ) : LengthLe G M (φ.comp T₁) (φ.comp T₂) c ↔ LengthLe G M T₁ T₂ c := by
  have hφ' : ∀ x, ‖φ x‖ = ‖x‖ := hφ
  unfold LengthLe
  simp only [matrix_entry_eq, hφ']

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.GaussValuation
