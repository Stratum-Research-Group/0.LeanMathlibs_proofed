import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorCoefficientBounds
open scoped Topology
open Filter Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus

lemma map_matrix_inv {K L : Type*} [Field K] [Field L] {n : ℕ} (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (M.map f)⁻¹ = (M⁻¹).map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : M.map f = f.mapMatrix M := rfl
  rw [h1, ← RingHom.map_adjugate, ← RingHom.map_det]
  ext a b
  simp [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Ring.inverse_eq_inv, map_inv₀]

lemma dist_entry_le {K L : Type*} [Field K] [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (T₁ T₂ : K →+* L)
    (a b : Fin n) : (M.map T₂ * (M.map T₁)⁻¹) a b = ∑ c, T₂ (M a c) * T₁ (M⁻¹ c b) := by
  rw [map_matrix_inv, Matrix.mul_apply]; rfl

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : UniformLimit H U)
  {j p : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P}

lemma UniformLimit.tendsto_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) (a b : Fin n) :
    ∃ y : D.R, (∀ α, (y : ∀ α, H α) α = (M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b) ∧
      D.φ y = (M.map (D.φ.comp (D.family T₂ h₂)) * (M.map (D.φ.comp (D.family T₁ h₁)))⁻¹) a b := by
  refine ⟨∑ c, D.family T₂ h₂ (M a c) * D.family T₁ h₁ (M⁻¹ c b), fun α => ?_, ?_⟩
  · rw [dist_entry_le, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  · rw [dist_entry_le, map_sum]; simp only [map_mul, RingHom.comp_apply]

lemma UniformLimit.dist_le_of_tendsto {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c : ℝ}
    (h : ∀ᶠ α in (U : Filter ι), LengthLe G M (T₁ α) (T₂ α) c) :
    LengthLe G M (D.φ.comp (D.family T₁ h₁)) (D.φ.comp (D.family T₂ h₂)) c := by
  obtain ⟨α₀, hα₀⟩ := h.exists
  refine ⟨hα₀.1, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hφ⟩ := D.tendsto_entry M T₁ T₂ h₁ h₂ a b
    rw [← hφ]; exact D.norm_le_of_eval (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).1)
  · obtain ⟨y, hy, hφ⟩ := D.tendsto_entry M T₂ T₁ h₂ h₁ a b
    rw [← hφ]; exact D.norm_le_of_eval (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).2)

lemma UniformLimit.eventually_dist_le {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c₁ c₂ : ℝ}
    (h : LengthLe G M (D.φ.comp (D.family T₁ h₁)) (D.φ.comp (D.family T₂ h₂)) c₁) (hc : c₁ < c₂) :
    ∀ᶠ α in (U : Filter ι), LengthLe G M (T₁ α) (T₂ α) c₂ := by
  have h1 : ∀ a b, ∀ᶠ α in (U : Filter ι), ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ := fun a b => by
    obtain ⟨y, hy, hφ⟩ := D.tendsto_entry M T₁ T₂ h₁ h₂ a b
    obtain ⟨y', hy', hφ'⟩ := D.tendsto_entry M T₂ T₁ h₂ h₁ a b
    have e1 := D.norm_eval_lt (x := y) (c := c₂) (by rw [hφ]; exact lt_of_le_of_lt (h.2 a b).1 hc)
    have e2 := D.norm_eval_lt (x := y') (c := c₂) (by rw [hφ']; exact lt_of_le_of_lt (h.2 a b).2 hc)
    filter_upwards [e1, e2] with α k1 k2
    rw [hy] at k1; rw [hy'] at k2; exact ⟨k1.le, k2.le⟩
  have h2 : ∀ᶠ α in (U : Filter ι), ∀ a b, ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => h1 a b
  filter_upwards [h2] with α hα
  exact ⟨h.1.trans hc.le, hα⟩

lemma UniformLimit.eventually_eval_eq (f : G.E[X]) (hf : f.Separable) (b : G.E) (hb : f.eval b = 0) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ = ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ = ‖x‖) (hmap : ∀ a, f.map (T₁ a) = f.map (T₂ a))
    (heq : D.φ (D.family T₁ (fun a x => (h₁ a x).le) b) = D.φ (D.family T₂ (fun a x => (h₂ a x).le) b)) :
    ∀ᶠ α in (U : Filter ι), T₁ α b = T₂ α b := by
  obtain ⟨δ, hδ, hsep⟩ := separation_gap f hf b hb
  have hlt : ‖D.φ (D.family T₁ (fun a x => (h₁ a x).le) b - D.family T₂ (fun a x => (h₂ a x).le) b)‖ < δ := by
    rw [map_sub, heq, sub_self, norm_zero]; exact hδ
  filter_upwards [D.norm_eval_lt hlt] with α hα
  by_contra hne
  have h3 := hsep (H α) (T₁ α) (T₂ α) (h₁ α) (h₂ α) (hmap α) hne
  have h4 : ((D.family T₁ (fun a x => (h₁ a x).le) b - D.family T₂ (fun a x => (h₂ a x).le) b : D.R) :
      ∀ a, H a) α = T₁ α b - T₂ α b := rfl
  rw [h4] at hα
  linarith

lemma map_eq_of_closure {K L : Type*} [Field K] [Field L] (T₁ T₂ : K →+* L) (s : Set K)
    (h : ∀ x ∈ s, T₁ x = T₂ x) (f : K[X]) (hf : ∀ i, f.coeff i ∈ Subfield.closure s) :
    f.map T₁ = f.map T₂ :=
  Polynomial.ext fun i => by rw [coeff_map, coeff_map]; exact RingHom.eqOn_field_closure h (hf i)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus
