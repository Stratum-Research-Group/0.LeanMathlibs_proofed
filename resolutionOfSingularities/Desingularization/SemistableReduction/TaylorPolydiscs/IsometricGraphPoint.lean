import Desingularization.SemistableReduction.TaylorPolydiscs.GaussPointExistence
open scoped NNReal TensorProduct
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.GaussValuation

section
variable {H A : Type u} [NormedField H] [NormedField A]

lemma map_tsum_of_isIsometric [CompleteSpace H] [CompleteSpace A] (φ : H →+* A) (hφ : IsIsometric φ) {ι : Type*}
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

lemma evalAt_map_of_isIsometric [CompleteSpace H] [CompleteSpace A] (φ : H →+* A) (hφ : IsIsometric φ) {σ : Type}
    (a : σ → H) (f : MvPowerSeries σ H) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => φ (a m)) (map φ f) = φ (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [map_tsum_of_isIsometric φ hφ]
  congr 1
  funext I
  rw [coeff_map, map_mul, map_finsuppProd]
  simp [map_pow]

lemma matrix_map_inv {m : ℕ} {K L : Type u} [Field K] [Field L] (f : K →+* L) (M : Matrix (Fin m) (Fin m) K) :
    (M.map f)⁻¹ = M⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : (M.map f).det = f M.det := (RingHom.map_det f M).symm
  have h2 : (M.map f).adjugate = M.adjugate.map f := (RingHom.map_adjugate f M).symm
  rw [h1, h2, Ring.inverse_eq_inv', Ring.inverse_eq_inv', ← map_inv₀]
  ext i j
  simp [Matrix.smul_apply]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] {p : ℕ} {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}
  {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ)
  {H A : Type u} [NormedField H] [NormedField A] [CompleteSpace H] [CompleteSpace A]

lemma isGraphPoint_map_of_isIsometric (φ : H →+* A) (hφ : IsIsometric φ) {ι : G.E →+* H} {x e : Fin j → H} {T : G.E →+* H}
    (h : L.IsGraphPoint ι x e T) : L.IsGraphPoint (φ.comp ι) (fun m => φ (x m)) (fun m => φ (e m)) (φ.comp T) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun m => by show ‖φ (e m)‖ < 1; rw [hφ]; exact h1 m, fun m => ?_, fun a => ?_⟩
  · have k1 : ∀ (ι' : G.E →+* H) (f : MvPowerSeries (Fin j) G.E),
        map (φ.comp ι') f = map φ (map ι' f) := fun ι' f => by rw [MvPowerSeries.map_comp]; rfl
    rw [k1, evalAt_map_of_isIsometric φ hφ, h2 m, RingHom.comp_assoc, k1, evalAt_map_of_isIsometric φ hφ]
  · have k1 : ∀ (ι' : G.E →+* H) (f : MvPowerSeries (Fin j) G.E),
        map (φ.comp ι') f = map φ (map ι' f) := fun ι' f => by rw [MvPowerSeries.map_comp]; rfl
    rw [RingHom.comp_apply, h3 a, k1, evalAt_map_of_isIsometric φ hφ]

lemma map_comp_mul_inv_map_comp_apply {m₀ : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (φ : H →+* A) (T₁ T₂ : G.E →+* H)
    (a b : Fin m₀) : (M.map (φ.comp T₂) * (M.map (φ.comp T₁))⁻¹) a b =
      φ ((M.map T₂ * (M.map T₁)⁻¹) a b) := by
  have hm : ∀ T : G.E →+* H, M.map (φ.comp T) = (M.map T).map φ := fun T => by
    rw [Matrix.map_map]; rfl
  rw [hm, hm, matrix_map_inv, ← Matrix.map_mul, Matrix.map_apply]

lemma distLe_comp_iff_of_isIsometric {m₀ : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (φ : H →+* A) (hφ : IsIsometric φ)
    (T₁ T₂ : G.E →+* H) (c : ℝ) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (φ.comp T₁) (φ.comp T₂) c ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c := by
  have hφ' : ∀ x, ‖φ x‖ = ‖x‖ := hφ
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE
  simp only [map_comp_mul_inv_map_comp_apply, hφ']

end

end Desingularization.SemistableReduction.UniversalPolydiscs.GaussValuation
