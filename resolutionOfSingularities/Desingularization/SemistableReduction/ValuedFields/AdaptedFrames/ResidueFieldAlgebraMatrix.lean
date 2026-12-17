import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueRingAction
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {R : Type*} [CommRing R] {M : ℕ}

lemma upperTriangular_mul_apply (X Y : Matrix (Fin M) (Fin M) R) (hX : ∀ a l, a < l → X a l = 0)
    (hY : ∀ a l, a < l → Y a l = 0) (a b : Fin M) (hab : a < b) : (X * Y) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge a l with h | h
  · rw [hX a l h, zero_mul]
  · rw [hY l b (lt_of_le_of_lt h hab), mul_zero]

lemma upperTriangular_mul_diag (X Y : Matrix (Fin M) (Fin M) R) (hX : ∀ a l, a < l → X a l = 0)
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
  (U : UnitData k p η j)

def algebraOverResidueField : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma matrix_blockTriangular : ∀ a l, a < l → algebraOverResidueField U a l = 0 := fun a l h => Subtype.ext (U.tri a l h)

lemma matrix_det : (algebraOverResidueField U).det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular (algebraOverResidueField U) (fun i j h => matrix_blockTriangular U i j h)]
  exact Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 (congrArg Subtype.val h)

lemma matrix_inv_mul : (algebraOverResidueField U)⁻¹ * algebraOverResidueField U = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (matrix_det U))

lemma matrix_inv_blockTriangular : ∀ a l, a < l → (algebraOverResidueField U)⁻¹ a l = 0 := by
  haveI : Invertible (algebraOverResidueField U) := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (matrix_det U))
  have hb : (algebraOverResidueField U).BlockTriangular OrderDual.toDual := fun i j h => matrix_blockTriangular U i j h
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  exact fun a l h => this h

lemma generator_spec (l : Fin U.M) : η (U.h l) = ∑ b, (((algebraOverResidueField U)⁻¹ l b : U.K') : P) * U.x b := by
  simp only [U.x_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ m, ∑ b, (((algebraOverResidueField U)⁻¹ l b : U.K') : P) * (U.A b m * η (U.h m)) =
      (((algebraOverResidueField U)⁻¹ * algebraOverResidueField U) l m : U.K') * η (U.h m) := by
    intro m
    rw [Matrix.mul_apply]
    push_cast [algebraOverResidueField]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [e, matrix_inv_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

variable {δ : U.AA ≃+* U.AA} (hiso : algebraEquiv U δ) (hm : supNormBound U δ)
  (hfix : ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩)
include hiso hm hfix

theorem smul_basis : ∃ ρ : Matrix (Fin U.M) (Fin U.M) (residue U.K'), IsUpperTriangular ρ ∧
    ∀ G, residueRingAction U δ hiso (residueOfElement U G) = residueOfElement U (substitution ρ G) := by
  classical
  have hK : ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' := by
    obtain ⟨c, -, hc⟩ := hm; exact fun y hy => (hc y hy).1
  let dA : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨δ (residueAlgebra U (algebraOverResidueField U a l)), hK _ (algebraOverResidueField U a l).2⟩
  have dA_tri : ∀ a l, a < l → dA a l = 0 := by
    intro a l h
    apply Subtype.ext
    change ((δ (residueAlgebra U (algebraOverResidueField U a l)) : U.AA) : P) = 0
    rw [matrix_blockTriangular U a l h]
    have : residueAlgebra U 0 = 0 := rfl
    rw [this, map_zero]; rfl
  have dA_diag : ∀ a, dA a a = algebraOverResidueField U a a := by
    intro a
    apply Subtype.ext
    exact fixes_basePoint U hm (U.A a a) (U.diag a).1
  let Bm := dA * (algebraOverResidueField U)⁻¹
  have hδx : ∀ a, ((δ ⟨U.x a, (U.aff.1 a).1⟩ : U.AA) : P) = ∑ b, ((Bm a b : U.K') : P) * U.x b := by
    intro a
    have e1 : (⟨U.x a, (U.aff.1 a).1⟩ : U.AA) = ∑ l, residueAlgebra U (algebraOverResidueField U a l) * ⟨η (U.h l), U.hL _⟩ := by
      apply Subtype.ext
      change U.x a = _
      rw [U.x_eq]; push_cast [residueAlgebra, algebraOverResidueField]; rfl
    rw [e1, map_sum]
    simp only [map_mul, hfix]
    push_cast
    simp only [generator_spec U, Finset.mul_sum]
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
  let ρ : Matrix (Fin U.M) (Fin U.M) (residue U.K') :=
    fun a b => IsLocalRing.residue _ (⟨Bm a b, mem_representatives.2 (hBle a b)⟩ : integralStalk U)
  have hBtri : ∀ a b, a < b → Bm a b = 0 :=
    fun a b h => upperTriangular_mul_apply _ _ dA_tri (matrix_inv_blockTriangular U) a b h
  have hBdiag : ∀ a, Bm a a = 1 := by
    intro a
    show (dA * (algebraOverResidueField U)⁻¹) a a = 1
    rw [upperTriangular_mul_diag _ _ dA_tri (matrix_inv_blockTriangular U), dA_diag]
    have := congrFun (congrFun (matrix_inv_mul U) a) a
    rw [upperTriangular_mul_diag _ _ (matrix_inv_blockTriangular U) (matrix_blockTriangular U), Matrix.one_apply_eq] at this
    rw [mul_comm]; exact this
  refine ⟨ρ, ⟨fun a => ?_, fun a b h => ?_⟩, ?_⟩
  · have : (⟨Bm a a, mem_representatives.2 (hBle a a)⟩ : integralStalk U) = 1 := Subtype.ext (hBdiag a)
    simp only [ρ, this, map_one]
  · have : (⟨Bm a b, mem_representatives.2 (hBle a b)⟩ : integralStalk U) = 0 := Subtype.ext (hBtri a b h)
    simp only [ρ, this, map_zero]
  · have hxa : ∀ a, residueRingAction U δ hiso (reduction U (seriesVariable U a)) = ∑ b, residueFieldInclusion U (ρ a b) * reduction U (seriesVariable U b) := by
      intro a
      rw [action_residue]
      simp only [ρ, residue_algebraMap, ← map_mul, ← map_sum]
      congr 1
      apply Subtype.ext
      rw [coe_subringAction]
      change ((δ ⟨U.x a, (U.aff.1 a).1⟩ : U.AA) : P) = _
      rw [hδx]
      push_cast [integralSeriesSubring, seriesVariable]
      rfl
    have : (residueRingAction U δ hiso).comp (residueOfElement U) = (residueOfElement U).comp (substitution ρ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substitution_C]
        simp only [residueOfElement, coe_eval₂Hom, eval₂_C]
        exact action_algebraMap U hiso hm r
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have e : residueOfElement U (X a) = reduction U (seriesVariable U a) := by simp [residueOfElement]
        rw [e, hxa]
        simp [residueOfElement, substitution, eval₂_X]
    exact fun G => RingHom.congr_fun this G

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.SeriesExtensionStalk
end
