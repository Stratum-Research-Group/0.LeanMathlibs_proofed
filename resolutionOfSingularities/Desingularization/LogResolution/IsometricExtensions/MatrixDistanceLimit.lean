import Desingularization.LogResolution.IsometricExtensions.GraphPointLimit
open scoped Topology
open Filter Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

lemma inv_map_eq_map_inv {K L : Type*} [Field K] [Field L] {n : ℕ} (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (M.map f)⁻¹ = (M⁻¹).map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : M.map f = f.mapMatrix M := rfl
  rw [h1, ← RingHom.map_adjugate, ← RingHom.map_det]
  ext a b
  simp [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Ring.inverse_eq_inv, map_inv₀]

lemma map_mul_inv_map_apply {K L : Type*} [Field K] [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (T₁ T₂ : K →+* L)
    (a b : Fin n) : (M.map T₂ * (M.map T₁)⁻¹) a b = ∑ c, T₂ (M a c) * T₁ (M⁻¹ c b) := by
  rw [inv_map_eq_map_inv, Matrix.mul_apply]; rfl

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)
  {j p : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma Ultralimit.exists_boundedFamilies_mul_inv_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) (a b : Fin n) :
    ∃ y : D.R, (∀ α, (y : ∀ α, H α) α = (M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b) ∧
      D.φ y = (M.map (D.φ.comp (D.piRingHom T₂ h₂)) * (M.map (D.φ.comp (D.piRingHom T₁ h₁)))⁻¹) a b := by
  refine ⟨∑ c, D.piRingHom T₂ h₂ (M a c) * D.piRingHom T₁ h₁ (M⁻¹ c b), fun α => ?_, ?_⟩
  · rw [map_mul_inv_map_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  · rw [map_mul_inv_map_apply, map_sum]; simp only [map_mul, RingHom.comp_apply]

lemma Ultralimit.matrixDistanceLE_limit_of_eventually {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c : ℝ}
    (h : ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.piRingHom T₁ h₁)) (D.φ.comp (D.piRingHom T₂ h₂)) c := by
  obtain ⟨α₀, hα₀⟩ := h.exists
  refine ⟨hα₀.1, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₁ T₂ h₁ h₂ a b
    rw [← hφ]; exact D.norm_limitMap_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).1)
  · obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₂ T₁ h₂ h₁ a b
    rw [← hφ]; exact D.norm_limitMap_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).2)

lemma Ultralimit.eventually_matrixDistanceLE_of_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c₁ c₂ : ℝ}
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.piRingHom T₁ h₁)) (D.φ.comp (D.piRingHom T₂ h₂)) c₁) (hc : c₁ < c₂) :
    ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c₂ := by
  have h1 : ∀ a b, ∀ᶠ α in (U : Filter ι), ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ := fun a b => by
    obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₁ T₂ h₁ h₂ a b
    obtain ⟨y', hy', hφ'⟩ := D.exists_boundedFamilies_mul_inv_entry M T₂ T₁ h₂ h₁ a b
    have e1 := D.eventually_norm_lt_of_norm_limitMap_lt (x := y) (c := c₂) (by rw [hφ]; exact lt_of_le_of_lt (h.2 a b).1 hc)
    have e2 := D.eventually_norm_lt_of_norm_limitMap_lt (x := y') (c := c₂) (by rw [hφ']; exact lt_of_le_of_lt (h.2 a b).2 hc)
    filter_upwards [e1, e2] with α k1 k2
    rw [hy] at k1; rw [hy'] at k2; exact ⟨k1.le, k2.le⟩
  have h2 : ∀ᶠ α in (U : Filter ι), ∀ a b, ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => h1 a b
  filter_upwards [h2] with α hα
  exact ⟨h.1.trans hc.le, hα⟩

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints
