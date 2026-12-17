import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.JetDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.OmegaBound
open AlgebraicGeometry CategoryTheory Matrix

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.mul_adjugate_sub_mem {c n : ℕ} (𝔞 : Ideal (WittVector p O)) (X X' : Matrix (Fin c) (Fin n) (WittVector p O))
    (B : Matrix (Fin n) (Fin n) (WittVector p O)) (hX : ∀ a k, X a k - (X' * B) a k ∈ 𝔞) (a : Fin c) (k : Fin n) :
    (X * B.adjugate) a k - B.det * X' a k ∈ 𝔞 := by
  have h : X * B.adjugate - B.det • X' = (X - X' * B) * B.adjugate := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have := congrFun (congrFun h a) k
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (by simpa [Matrix.sub_apply] using hX a i)

section
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ')

include hD' in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_pow_mul_of_eq_one {x : WittVector p O} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x = 1) (r : ℕ) (y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' (x ^ r * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' y := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_pow Vp hD', hx, one_pow, one_mul]

include hD hD' in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.omega_bound {c n : ℕ} (t0 G : NNReal) (𝔞 : Ideal (WittVector p O)) (h𝔞 : ∀ x ∈ 𝔞, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x ≤ t0)
    (htr : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x) t0) (X X' : Matrix (Fin c) (Fin n) (WittVector p O))
    (B : Matrix (Fin n) (Fin n) (WittVector p O)) (hΔ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' B.det = 1)
    (hX : ∀ a k, X a k - (X' * B) a k ∈ 𝔞)
    (hG : ∀ F : Fin c → Fin n, StrictMono F → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (X.submatrix id F).det ≤ G) (f : Fin c → Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' (X'.submatrix id f).det ≤ max G t0 := by
  set P := (B.det • X').submatrix id f
  set Q := X * (B.adjugate.submatrix id f)
  have hPQ : P.det - Q.det ∈ 𝔞 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem
    intro a k
    have : Q a k = (X * B.adjugate) a (f k) := by simp [Q, Matrix.mul_apply]
    rw [this]
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.mul_adjugate_sub_mem 𝔞 X X' B hX a (f k)
    rw [← neg_sub]; refine neg_mem ?_
    simpa [P] using h
  have hP : P.det = B.det ^ c * (X'.submatrix id f).det := by
    have : P = B.det • (X'.submatrix id f) := by ext a k; simp [P]
    rw [this, det_smul, Fintype.card_fin]
  have hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' Q.det ≤ max G t0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_det_mul_le Vp hD'
    intro σ hσ
    obtain ⟨F, π, hF, hσF⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_sorted_of_injective σ hσ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_submatrix_sort X σ F π hσF, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sign_mul Vp hD']
    refine (mul_le_of_le_one_left (zero_le) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_prod_le_one Vp hD' _ _)).trans ?_
    exact (htr _).trans (max_le_max (hG F hF) le_rfl)
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' P.det ≤ max G t0 := by
    have : P.det = Q.det + (P.det - Q.det) := by ring
    rw [this]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_add_le Vp hD' _ _).trans (max_le hQ ((h𝔞 _ hPQ).trans (le_max_right _ _)))
  rwa [hP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_pow_mul_of_eq_one Vp hD' hΔ] at h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.OmegaBound
