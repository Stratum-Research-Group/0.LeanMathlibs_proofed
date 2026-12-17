import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.ThetaBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.MinorEstimates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiBoundOfTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.JetPullbackOver
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.MinorExpansions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.OmegaThetaSteps
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.omega_step (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {n₁ n₂ m : ℕ}
    (R₁ : Matrix (Fin (m + 1)) (Fin n₁) (WittVector p O)) (K : Fin (m + 1) → ℕ)
    (b : ∀ a, Fin (K a) → WittVector p O)
    (W : ∀ a, Fin (K a) → Fin n₂ → WittVector p O) (P : Matrix (Fin n₂) (Fin n₁) (WittVector p O))
    (c₀ : WittVector p O)
    (hrow : ∀ a i, R₁ a i - ∑ k, b a k * ∑ l, W a k l * P l i ∈
      Ideal.span ({c₀, ξ} : Set (WittVector p O))) (G : NNReal)
    (hG : ∀ (r : ∀ a, Fin (K a)) (g' : Fin (m + 1) → Fin n₂), StrictMono g' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((Matrix.of fun a l => W a (r a) l).submatrix id g').det ≤ G) (f : Fin (m + 1) → Fin n₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (R₁.submatrix id f).det ≤ max G (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ c₀) := by
  set M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) (WittVector p O) :=
    Matrix.of fun a i => ∑ k, b a k * ∑ l, W a k l * P l (f i) with hM₂
  have hd : (R₁.submatrix id f).det - M₂.det ∈ Ideal.span ({c₀, ξ} : Set (WittVector p O)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem _ _ _ fun a i => by simpa [M₂] using hrow a (f i)
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_le_max_of_sub_mem Vp ξ c₀ _ _ hd).trans (max_le_max ?_ le_rfl)
  rw [hM₂, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_of_sum_rows]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_sum_le Vp hξ _ _ _ fun r _ =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_mul_le Vp hξ _ _).trans ?_
  have e : (Matrix.of fun a i => ∑ l, W a (r a) l * P l (f i)) =
      ((Matrix.of fun a l => W a (r a) l) * P).submatrix id f := by
    ext a i; simp [Matrix.mul_apply]
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_minor_mul_le Vp ξ _ P G (hG r) f

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.theta_le_of_generators (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {n₁ n₂ m : ℕ}
    (v : Fin (m + 1) → WittVector p O)
    (R : Matrix (Fin (m + 1)) (Fin n₂) (WittVector p O)) (P : Matrix (Fin n₂) (Fin n₁) (WittVector p O))
    (G : NNReal)
    (hG : ∀ g' : Fin m → Fin n₂, StrictMono g' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v R g').det ≤ G) (f' : Fin m → Fin n₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v (R * P) f').det ≤ G := by
  set Wm : Matrix (Fin (m + 1)) (Fin (n₂ + 1)) (WittVector p O) :=
    Matrix.of fun a l => Fin.cases (motive := fun _ => WittVector p O) (v a) (fun i => R a i) l with hWm
  set Cm : Matrix (Fin (n₂ + 1)) (Fin (m + 1)) (WittVector p O) :=
    Matrix.of fun l k => Fin.cases (motive := fun _ => WittVector p O)
      (Fin.cases (motive := fun _ => WittVector p O) 1 (fun _ => 0) k)
      (fun i => Fin.cases (motive := fun _ => WittVector p O) 0 (fun k' => P i (f' k')) k) l with hCm
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v (R * P) f' = Wm * Cm := by
    ext a k
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Wm, Cm, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Wm, Cm, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_mul_eq_sum_submatrix]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_sum_le Vp hξ _ _ _ fun s _ => ?_
  by_cases h0 : s 0 = 0
  · refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_mul_le Vp hξ _ _).trans ?_
    by_cases hz : ∃ k' : Fin m, s k'.succ = 0
    · obtain ⟨k', hk'⟩ := hz
      rw [Matrix.det_zero_of_column_eq (Fin.succ_ne_zero k').symm (fun a => by simp [h0, hk']),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hξ]
      exact zero_le
    · push Not at hz
      set f'' : Fin m → Fin n₂ := fun k' => (s k'.succ).pred (hz k') with hf''
      have e2 : Wm.submatrix id s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix v R f'' := by
        ext a k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simp [Wm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, h0]
        · have hs : s k'.succ = (f'' k').succ := by simp [f'']
          simp [Wm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, hs]
      rw [e2]
      by_cases hinj : Function.Injective f''
      · obtain ⟨g', hg', he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.theta_sorted Vp ξ v R f'' hinj
        rw [he]; exact hG g' hg'
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨x, y, hxy, hne⟩ := hinj
        rw [Matrix.det_zero_of_column_eq (fun h => hne (Fin.succ_injective _ h))
            (fun a => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, hxy]),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hξ]
        exact zero_le
  · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr h0
    rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [Cm, ← hi]), zero_mul,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hξ]
    exact zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.theta_step (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) {n₁ n₂ m : ℕ}
    (R₁ : Matrix (Fin (m + 1)) (Fin n₁) (WittVector p O)) (K : Fin (m + 1) → ℕ)
    (b : ∀ a, Fin (K a) → WittVector p O)
    (W : ∀ a, Fin (K a) → Fin n₂ → WittVector p O) (V2 : ∀ a, Fin (K a) → WittVector p O)
    (P : Matrix (Fin n₂) (Fin n₁) (WittVector p O)) (c₀ : WittVector p O)
    (rr : Fin (m + 1) → WittVector p O)
    (hrow : ∀ a i, R₁ a i - ∑ k, b a k * ∑ l, W a k l * P l i ∈
      Ideal.span ({c₀, ξ} : Set (WittVector p O)))
    (hval : ∀ a, c₀ * rr a - ∑ k, b a k * V2 a k ∈ Ideal.span {ξ}) (G : NNReal)
    (hG : ∀ (r : ∀ a, Fin (K a)) (g' : Fin m → Fin n₂), StrictMono g' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => V2 a (r a)) (Matrix.of fun a l => W a (r a) l) g').det ≤ G)
    (f' : Fin m → Fin n₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c₀ * rr a) R₁ f').det ≤ max G (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ c₀ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ c₀) := by
  set R₂ : Matrix (Fin (m + 1)) (Fin n₁) (WittVector p O) :=
    Matrix.of fun a i => ∑ k, b a k * ∑ l, W a k l * P l i with hR₂
  obtain ⟨z, hz, hz'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem_of_col_zero (Ideal.span ({c₀, ξ} : Set (WittVector p O)))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c₀ * rr a) R₁ f')
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c₀ * rr a) R₂ f') c₀ rr rr (fun a => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix]) (fun a => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix])
    (fun a => by simp) (fun a k => by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, R₂] using hrow a (f' k))
  have h3 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c₀ * rr a) R₂ f').det - (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, b a k * V2 a k) R₂ f').det ∈
      Ideal.span {ξ} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem _ _ _ fun a k => by
      refine Fin.cases ?_ (fun k' => ?_) k
      · simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix] using hval a
      · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix]
  have hzn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ z ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ c₀ := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.untiltNorm_le_max_of_sub_mem Vp ξ c₀ z 0 (by simpa using hz)
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hξ] using this
  have hmain : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, b a k * V2 a k) R₂ f').det ≤ G := by
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, b a k * V2 a k) R₂ f' = Matrix.of fun a col => ∑ k, b a k *
        Fin.cases (motive := fun _ => WittVector p O) (V2 a k)
          (fun k' => ∑ l, W a k l * P l (f' k')) col := by
      ext a col
      refine Fin.cases ?_ (fun k' => ?_) col <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, R₂]
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.det_of_sum_rows]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_sum_le Vp hξ _ _ _ fun r _ =>
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MinorExpansionNormBounds.untiltNorm_mul_le Vp hξ _ _).trans ?_
    have e2 : (Matrix.of fun a col => Fin.cases (motive := fun _ => WittVector p O) (V2 a (r a))
        (fun k' => ∑ l, W a (r a) l * P l (f' k')) col) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => V2 a (r a)) ((Matrix.of fun a l => W a (r a) l) * P) f' := by
      ext a col
      refine Fin.cases ?_ (fun k' => ?_) col <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Matrix.mul_apply]
    rw [e2]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.theta_le_of_generators Vp hξ _ _ P G (hG r) f'
  set X := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, b a k * V2 a k) R₂ f').det
  set D := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c₀ * rr a) R₂ f').det - X
  have hfin : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c₀ * rr a) R₁ f').det = (X + D) + c₀ * z := by
    simp only [D]; rw [← hz']; ring
  have hXD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (X + D) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ X :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_congr Vp hξ (by rw [add_sub_cancel_left]; exact h3)
  rw [hfin]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_add_le Vp hξ _ _).trans (max_le_max (hXD ▸ hmain) ?_)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hξ]
  exact mul_le_mul_of_nonneg_left hzn zero_le

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.OmegaThetaSteps
