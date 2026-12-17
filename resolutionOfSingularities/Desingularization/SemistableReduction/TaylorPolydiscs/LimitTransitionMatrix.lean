import Desingularization.SemistableReduction.TaylorPolydiscs.LimitGraphPoint
open scoped Topology
open Filter Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

lemma inv_map_eq_map_inv {K L : Type*} [Field K] [Field L] {n : ℕ} (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (M.map f)⁻¹ = (M⁻¹).map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : M.map f = f.mapMatrix M := rfl
  rw [h1, ← RingHom.map_adjugate, ← RingHom.map_det]
  ext a b
  simp [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Ring.inverse_eq_inv, map_inv₀]

lemma mul_inv_map_apply_eq_sum {K L : Type*} [Field K] [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (T₁ T₂ : K →+* L)
    (a b : Fin n) : (M.map T₂ * (M.map T₁)⁻¹) a b = ∑ c, T₂ (M a c) * T₁ (M⁻¹ c b) := by
  rw [inv_map_eq_map_inv, Matrix.mul_apply]; rfl

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)
  {j p : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma Ultralimit.exists_toLimit_eq_transitionMatrix_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) (a b : Fin n) :
    ∃ y : D.R, (∀ α, (y : ∀ α, H α) α = (M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b) ∧
      D.φ y = (M.map (D.φ.comp (D.ofContractingFamily T₂ h₂)) * (M.map (D.φ.comp (D.ofContractingFamily T₁ h₁)))⁻¹) a b := by
  refine ⟨∑ c, D.ofContractingFamily T₂ h₂ (M a c) * D.ofContractingFamily T₁ h₁ (M⁻¹ c b), fun α => ?_, ?_⟩
  · rw [mul_inv_map_apply_eq_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  · rw [mul_inv_map_apply_eq_sum, map_sum]; simp only [map_mul, RingHom.comp_apply]

lemma Ultralimit.distLe_toLimit_of_eventually {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c : ℝ}
    (h : ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.ofContractingFamily T₁ h₁)) (D.φ.comp (D.ofContractingFamily T₂ h₂)) c := by
  obtain ⟨α₀, hα₀⟩ := h.exists
  refine ⟨hα₀.1, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hφ⟩ := D.exists_toLimit_eq_transitionMatrix_entry M T₁ T₂ h₁ h₂ a b
    rw [← hφ]; exact D.norm_toLimit_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).1)
  · obtain ⟨y, hy, hφ⟩ := D.exists_toLimit_eq_transitionMatrix_entry M T₂ T₁ h₂ h₁ a b
    rw [← hφ]; exact D.norm_toLimit_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).2)

lemma Ultralimit.eventually_distLe_of_toLimit_distLe_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c₁ c₂ : ℝ}
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.ofContractingFamily T₁ h₁)) (D.φ.comp (D.ofContractingFamily T₂ h₂)) c₁) (hc : c₁ < c₂) :
    ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c₂ := by
  have h1 : ∀ a b, ∀ᶠ α in (U : Filter ι), ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ := fun a b => by
    obtain ⟨y, hy, hφ⟩ := D.exists_toLimit_eq_transitionMatrix_entry M T₁ T₂ h₁ h₂ a b
    obtain ⟨y', hy', hφ'⟩ := D.exists_toLimit_eq_transitionMatrix_entry M T₂ T₁ h₂ h₁ a b
    have e1 := D.eventually_norm_lt_of_norm_toLimit_lt (x := y) (c := c₂) (by rw [hφ]; exact lt_of_le_of_lt (h.2 a b).1 hc)
    have e2 := D.eventually_norm_lt_of_norm_toLimit_lt (x := y') (c := c₂) (by rw [hφ']; exact lt_of_le_of_lt (h.2 a b).2 hc)
    filter_upwards [e1, e2] with α k1 k2
    rw [hy] at k1; rw [hy'] at k2; exact ⟨k1.le, k2.le⟩
  have h2 : ∀ᶠ α in (U : Filter ι), ∀ a b, ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => h1 a b
  filter_upwards [h2] with α hα
  exact ⟨h.1.trans hc.le, hα⟩

lemma Ultralimit.eventually_eq_of_toLimit_eq_of_separable (f : G.E[X]) (hf : f.Separable) (b : G.E) (hb : f.eval b = 0) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ = ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ = ‖x‖) (hmap : ∀ a, f.map (T₁ a) = f.map (T₂ a))
    (heq : D.φ (D.ofContractingFamily T₁ (fun a x => (h₁ a x).le) b) = D.φ (D.ofContractingFamily T₂ (fun a x => (h₂ a x).le) b)) :
    ∀ᶠ α in (U : Filter ι), T₁ α b = T₂ α b := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_norm_sub_of_separable_root f hf b hb
  have hlt : ‖D.φ (D.ofContractingFamily T₁ (fun a x => (h₁ a x).le) b - D.ofContractingFamily T₂ (fun a x => (h₂ a x).le) b)‖ < δ := by
    rw [map_sub, heq, sub_self, norm_zero]; exact hδ
  filter_upwards [D.eventually_norm_lt_of_norm_toLimit_lt hlt] with α hα
  by_contra hne
  have h3 := hsep (H α) (T₁ α) (T₂ α) (h₁ α) (h₂ α) (hmap α) hne
  have h4 : ((D.ofContractingFamily T₁ (fun a x => (h₁ a x).le) b - D.ofContractingFamily T₂ (fun a x => (h₂ a x).le) b : D.R) :
      ∀ a, H a) α = T₁ α b - T₂ α b := rfl
  rw [h4] at hα
  linarith

lemma map_eq_map_of_eqOn_of_coeff_mem_closure {K L : Type*} [Field K] [Field L] (T₁ T₂ : K →+* L) (s : Set K)
    (h : ∀ x ∈ s, T₁ x = T₂ x) (f : K[X]) (hf : ∀ i, f.coeff i ∈ Subfield.closure s) :
    f.map T₁ = f.map T₂ :=
  Polynomial.ext fun i => by rw [coeff_map, coeff_map]; exact RingHom.eqOn_field_closure h (hf i)

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
