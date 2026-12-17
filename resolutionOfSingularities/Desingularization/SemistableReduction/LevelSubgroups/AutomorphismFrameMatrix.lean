import Desingularization.SemistableReduction.LevelSubgroups.ResidueRingAction
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {R : Type*} [CommRing R] {M : ℕ}

lemma lowerTriangular_mul_apply_eq_zero_of_lt (X Y : Matrix (Fin M) (Fin M) R) (hX : ∀ a l, a < l → X a l = 0)
    (hY : ∀ a l, a < l → Y a l = 0) (a b : Fin M) (hab : a < b) : (X * Y) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge a l with h | h
  · rw [hX a l h, zero_mul]
  · rw [hY l b (lt_of_le_of_lt h hab), mul_zero]

lemma lowerTriangular_mul_apply_self (X Y : Matrix (Fin M) (Fin M) R) (hX : ∀ a l, a < l → X a l = 0)
    (hY : ∀ a l, a < l → Y a l = 0) (a : Fin M) : (X * Y) a a = X a a * Y a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hY l a h, mul_zero]
    · rw [hX a l h, zero_mul]
  · simp

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def frameMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma frameMatrix_apply_eq_zero_of_lt : ∀ a l, a < l → frameMatrix U a l = 0 := fun a l h => Subtype.ext (U.tri a l h)

lemma frameMatrix_det_ne_zero : (frameMatrix U).det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular (frameMatrix U) (fun i j h => frameMatrix_apply_eq_zero_of_lt U i j h)]
  exact Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 (congrArg Subtype.val h)

lemma frameMatrix_inv_mul : (frameMatrix U)⁻¹ * frameMatrix U = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (frameMatrix_det_ne_zero U))

lemma frameMatrix_inv_apply_eq_zero_of_lt : ∀ a l, a < l → (frameMatrix U)⁻¹ a l = 0 := by
  haveI : Invertible (frameMatrix U) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (frameMatrix_det_ne_zero U))
  have hb : (frameMatrix U).BlockTriangular OrderDual.toDual := fun i j h => frameMatrix_apply_eq_zero_of_lt U i j h
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  exact fun a l h => this h

lemma map_gen_eq_sum_frameMatrix_inv_mul_frame (l : Fin U.M) : η (U.h l) = ∑ b, (((frameMatrix U)⁻¹ l b : U.K') : P) * U.x b := by
  simp only [U.x_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ m, ∑ b, (((frameMatrix U)⁻¹ l b : U.K') : P) * (U.A b m * η (U.h m)) =
      (((frameMatrix U)⁻¹ * frameMatrix U) l m : U.K') * η (U.h m) := by
    intro m
    rw [Matrix.mul_apply]
    push_cast [frameMatrix]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [e, frameMatrix_inv_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

variable {δ : U.AA ≃+* U.AA} (hiso : IsIsometry U δ) (hm : IsCloseToIdentityOnBaseField U δ)
  (hfix : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩)
include hiso hm hfix

theorem exists_isUnitriangular_residueRingMap_eq_linearSubst : ∃ ρ : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'), IsUnitriangular ρ ∧
    ∀ G, residueRingMap U δ hiso (evalResidueFrame U G) = evalResidueFrame U (linearSubst ρ G) := by
  classical
  have hK : ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' := by
    obtain ⟨c, -, hc⟩ := hm; exact fun y hy => (hc y hy).1
  let dA : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨δ (ofBaseField U (frameMatrix U a l)), hK _ (frameMatrix U a l).2⟩
  have dA_tri : ∀ a l, a < l → dA a l = 0 := by
    intro a l h
    apply Subtype.ext
    change ((δ (ofBaseField U (frameMatrix U a l)) : U.AA) : P) = 0
    rw [frameMatrix_apply_eq_zero_of_lt U a l h]
    have : ofBaseField U 0 = 0 := rfl
    rw [this, map_zero]; rfl
  have dA_diag : ∀ a, dA a a = frameMatrix U a a := by
    intro a
    apply Subtype.ext
    exact apply_eq_self_of_mem_perfectField U hm (U.A a a) (U.diag a).1
  let Bm := dA * (frameMatrix U)⁻¹
  have hδx : ∀ a, ((δ ⟨U.x a, (U.aff.1 a).1⟩ : U.AA) : P) = ∑ b, ((Bm a b : U.K') : P) * U.x b := by
    intro a
    have e1 : (⟨U.x a, (U.aff.1 a).1⟩ : U.AA) = ∑ l, ofBaseField U (frameMatrix U a l) * ⟨η (U.h l), U.hL _⟩ := by
      apply Subtype.ext
      change U.x a = _
      rw [U.x_eq]; push_cast [ofBaseField, frameMatrix]; rfl
    rw [e1, map_sum]
    simp only [map_mul, hfix]
    push_cast
    simp only [map_gen_eq_sum_frameMatrix_inv_mul_frame U, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Bm, Matrix.mul_apply]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [dA]; ring
  have hBle : ∀ a b, ‖((Bm a b : U.K') : P)‖ ≤ 1 := by
    intro a b
    refine (U.orth (fun b => ((Bm a b : U.K') : P)) (fun b => (Bm a b).2) b).trans ?_
    rw [← hδx, hiso]; exact (U.aff.1 a).2
  let ρ : Matrix (Fin U.M) (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') :=
    fun a b => IsLocalRing.residue _ (⟨Bm a b, mem_valuationSubring_iff_norm_le_one.2 (hBle a b)⟩ : integers U)
  have hBtri : ∀ a b, a < b → Bm a b = 0 := fun a b h => lowerTriangular_mul_apply_eq_zero_of_lt _ _ dA_tri (frameMatrix_inv_apply_eq_zero_of_lt U) a b h
  have hBdiag : ∀ a, Bm a a = 1 := by
    intro a
    show (dA * (frameMatrix U)⁻¹) a a = 1
    rw [lowerTriangular_mul_apply_self _ _ dA_tri (frameMatrix_inv_apply_eq_zero_of_lt U), dA_diag]
    have := congrFun (congrFun (frameMatrix_inv_mul U) a) a
    rw [lowerTriangular_mul_apply_self _ _ (frameMatrix_inv_apply_eq_zero_of_lt U) (frameMatrix_apply_eq_zero_of_lt U), Matrix.one_apply_eq] at this
    rw [mul_comm]; exact this
  refine ⟨ρ, ⟨fun a => ?_, fun a b h => ?_⟩, ?_⟩
  · have : (⟨Bm a a, mem_valuationSubring_iff_norm_le_one.2 (hBle a a)⟩ : integers U) = 1 := Subtype.ext (hBdiag a)
    simp only [ρ, this, map_one]
  · have : (⟨Bm a b, mem_valuationSubring_iff_norm_le_one.2 (hBle a b)⟩ : integers U) = 0 := Subtype.ext (hBtri a b h)
    simp only [ρ, this, map_zero]
  · have hxa : ∀ a, residueRingMap U δ hiso (reduction U (frameInUnitBall U a)) = ∑ b, residueFieldToResidueRing U (ρ a b) * reduction U (frameInUnitBall U b) := by
      intro a
      rw [residueRingMap_reduction]
      simp only [ρ, residueFieldToResidueRing_residue, ← map_mul, ← map_sum]
      congr 1
      apply Subtype.ext
      rw [coe_unitBallMap]
      change ((δ ⟨U.x a, (U.aff.1 a).1⟩ : U.AA) : P) = _
      rw [hδx]
      push_cast [integersToUnitBall, frameInUnitBall]
      rfl
    have : (residueRingMap U δ hiso).comp (evalResidueFrame U) = (evalResidueFrame U).comp (linearSubst ρ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, linearSubst_C]
        simp only [evalResidueFrame, coe_eval₂Hom, eval₂_C]
        exact residueRingMap_residueFieldToResidueRing U hiso hm r
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have e : evalResidueFrame U (X a) = reduction U (frameInUnitBall U a) := by simp [evalResidueFrame]
        rw [e, hxa]
        simp [evalResidueFrame, linearSubst, eval₂_X]
    exact fun G => RingHom.congr_fun this G

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
