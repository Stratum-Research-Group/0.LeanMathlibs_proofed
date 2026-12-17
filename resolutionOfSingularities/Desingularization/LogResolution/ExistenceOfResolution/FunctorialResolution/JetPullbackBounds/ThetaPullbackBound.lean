import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.MinorEstimates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.PullbackDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.ThetaPullbackBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily_submatrix {n m K : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (g : Fin K → S) (s : Fin K → WittVector p O) (σ : Fin (m + 1) → Fin K) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s).submatrix σ id = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg (g ∘ σ) (s ∘ σ) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.minor_le_of_pullback (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {n n₁ m K : ℕ} {S : Type u} [CommRing S]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ι : Fin n ↪ Fin n₁)
    (B : Matrix (Fin (m + 1)) (Fin K) (WittVector p O))
    (g : Fin K → S) (s : Fin K → WittVector p O) (b : NNReal)
    (hb : ∀ (σ : Fin (m + 1) → Fin K) (g' : Fin (m + 1) → Fin n), StrictMono g' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg (g ∘ σ) (s ∘ σ)).submatrix id g').det ≤ b) (f₁ : Fin (m + 1) → Fin n₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s : Matrix (Fin K) (Fin n) (WittVector p O)) *
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O)) :
      Matrix (Fin K) (Fin n₁) (WittVector p O))).submatrix id f₁).det ≤ b := by
  have e1 : (B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s : Matrix (Fin K) (Fin n) (WittVector p O)) *
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O)) :
      Matrix (Fin K) (Fin n₁) (WittVector p O))).submatrix id f₁ =
      B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin K) (Fin n₁) (WittVector p O)).submatrix id f₁) := by
    exact Matrix.ext fun a k => rfl
  rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_mul_eq_sum_rows]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_sum_le V ξ _ _ b fun σ _ => ?_
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le V ξ _ _).trans ?_
  have e2 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin K) (Fin n₁) (WittVector p O)).submatrix id
      f₁).submatrix σ id =
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg (g ∘ σ) (s ∘ σ)) *
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O))).submatrix id f₁ := by
    exact Matrix.ext fun a k => rfl
  rw [e2]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_minor_mul_le V ξ _ _ b (hb σ) f₁

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix_smul_det {m n : ℕ} (c : WittVector p O) (w : Fin (m + 1) → WittVector p O)
    (M : Matrix (Fin (m + 1)) (Fin n) (WittVector p O))
    (f : Fin m → Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c * w a) M f).det = c * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix w M f).det := by
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c * w a) M f =
      Matrix.of fun a k => (Fin.cases (motive := fun _ => WittVector p O) c (fun _ => 1) k) *
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix w M f a k := by
    refine Matrix.ext fun a k => ?_
    refine Fin.cases ?_ (fun k' => ?_) k <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix]
  rw [e]
  refine (Matrix.det_mul_row
    (fun k : Fin (m + 1) => Fin.cases (motive := fun _ => WittVector p O) c (fun _ => 1) k)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix w M f)).trans ?_
  rw [Fin.prod_univ_succ]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.theta_le_of_pullback (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) {n n₁ m K : ℕ} {S : Type u} [CommRing S]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ι : Fin n ↪ Fin n₁)
    (B : Matrix (Fin (m + 1)) (Fin K) (WittVector p O))
    (g : Fin K → S) (r s : Fin K → WittVector p O) (c : WittVector p O) (b : NNReal)
    (hb : ∀ (σ : Fin (m + 1) → Fin K) (g' : Fin m → Fin n), StrictMono g' →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c * r (σ a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg (g ∘ σ) (s ∘ σ)) g').det ≤ b)
    (f₁ : Fin m → Fin n₁) (hf₁ : Function.Injective f₁) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (c * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, B a k * r k)
      (B * ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s : Matrix (Fin K) (Fin n) (WittVector p O)) *
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O)) :
        Matrix (Fin K) (Fin n₁) (WittVector p O))) f₁).det) ≤ b := by
  set X : Matrix (Fin K) (Fin n₁) (WittVector p O) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.jetMatrixFamily C Jg g s : Matrix (Fin K) (Fin n) (WittVector p O)) *
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O)) with hX
  let Zm : Matrix (Fin K) (Fin (m + 1)) (WittVector p O) :=
    Matrix.of fun k col =>
      Fin.cases (motive := fun _ => WittVector p O) (r k) (fun k' => X k (f₁ k')) col
  have eZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => ∑ k, B a k * r k) (B * X) f₁ = B * Zm := by
    refine Matrix.ext fun a col => ?_
    refine Fin.cases ?_ (fun k' => ?_) col
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Zm, Matrix.mul_apply]
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Zm, Matrix.mul_apply]
  rw [eZ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.det_mul_eq_sum_rows, Finset.mul_sum]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_sum_le V ξ _ _ b fun σ _ => ?_
  rw [mul_left_comm]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le V ξ _ _).trans ?_
  have eσ : Zm.submatrix σ id = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => r (σ a)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg (g ∘ σ) (s ∘ σ)) *
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O))) f₁ := by
    refine Matrix.ext fun a col => ?_
    refine Fin.cases ?_ (fun k' => ?_) col
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Zm]
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Zm, Matrix.submatrix_apply, Matrix.of_apply, Fin.cases_succ, id, hX]
      rfl
  rw [eσ, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix_smul_det]
  by_cases hall : ∀ k', ∃ i, ι i = f₁ k'
  · choose f hf using hall
    have hfi : Function.Injective f := fun k k' h => hf₁ (by rw [← hf k, ← hf k', h])
    have e3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c * r (σ a)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg (g ∘ σ) (s ∘ σ)) *
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.embeddingMatrix ι : Matrix (Fin n) (Fin n₁) (WittVector p O))) f₁ =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix (fun a => c * r (σ a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMatrix C Jg (g ∘ σ) (s ∘ σ)) f := by
      refine Matrix.ext fun a col => ?_
      refine Fin.cases ?_ (fun k' => ?_) col
      · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix]
      · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Matrix.of_apply, Fin.cases_succ]
        rw [Matrix.mul_apply, ← hf k', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_apply]
    rw [e3]
    obtain ⟨g', hg', he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.theta_sorted V ξ _ _ f hfi
    rw [he]
    exact hb σ g' hg'
  · push Not at hall
    obtain ⟨k', hk'⟩ := hall
    rw [Matrix.det_eq_zero_of_column_eq_zero k'.succ (fun a => ?_), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltNorm_zero]
    · exact zero_le
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.thetaMatrix, Matrix.of_apply, Fin.cases_succ]
      rw [Matrix.mul_apply]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.sum_mul_embeddingMatrix_eq_zero ι _ hk'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.ThetaPullbackBound
