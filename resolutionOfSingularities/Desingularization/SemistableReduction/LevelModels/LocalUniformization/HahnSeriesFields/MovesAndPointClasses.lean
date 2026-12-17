import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussPointFamilyAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericSums
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ResidueIntermediateFieldMoves
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
universe u
variable {k₀ k κ : Type u} [Field k₀] [Field k] [Field κ] [Algebra k (RealHahnSeriesField κ)] [Algebra k₀ κ] [Algebra k₀ k]
  [hT : CoeffsInBaseField k₀ k κ] {K : IntermediateField k (RealHahnSeriesField κ)} {N : ℕ}

theorem isClose_iff_isNear {P Q : K →ₐ[k] RealHahnSeriesField κ} : IsClose P Q ↔ IsNear P Q := Iff.rfl

theorem pointClass_eq_of_isNear {P Q : K →ₐ[k] RealHahnSeriesField κ} (hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)) (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K))
    (h : IsNear P Q) : pointClass P hP = pointClass Q hQ := Subtype.ext (toNearQuotient_eq_iff.2 h)

theorem isNear_of_pointClass_eq {P Q : K →ₐ[k] RealHahnSeriesField κ} {hP : P ∈ pointsOverValuation k κ (normAbsoluteValue K)} {hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K)}
    (h : pointClass P hP = pointClass Q hQ) : IsNear P Q := toNearQuotient_eq_iff.1 (congrArg Subtype.val h)

theorem isGaussTuple_of_isGaussPoint {P : K →ₐ[k] RealHahnSeriesField κ} {b : Fin N → RealHahnSeriesField κ} (h : IsGaussPoint P b)
    (hb : ∀ i, ‖b i‖ = 1) : IsGaussTuple (normValuation (RealHahnSeriesField κ)) P b 1 := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · change ‖b i‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact hb i)
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* RealHahnSeriesField κ) b f‖₊
    exact_mod_cast h.2 f d

theorem isGaussPoint_of_isGaussTuple {P : K →ₐ[k] RealHahnSeriesField κ} {b : Fin N → RealHahnSeriesField κ} (h : IsGaussTuple (normValuation (RealHahnSeriesField κ)) P b 1) :
    IsGaussPoint P b := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · have h1 := h.1 i
    change ‖b i‖₊ = 1 at h1
    rw [← coe_nnnorm, h1]
    simp
  · have h2 := h.2 f d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h2
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* RealHahnSeriesField κ) b f‖₊ at h2
    exact_mod_cast h2

theorem ne_zero_of_algebraicIndependent {L : Type*} [Field L] [Algebra L κ] {ι : Type*} {x : ι → κ}
    (h : AlgebraicIndependent L x) (i : ι) : x i ≠ 0 := by
  intro h0
  exact (h.transcendental i) (h0 ▸ isAlgebraic_zero)

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, GaussPointFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : MoveSystem k₀ κ (isometries k (RealHahnSeriesField κ)) (PointClass k κ (normAbsoluteValue K)) (GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem residueField_grade_pointClass (hC : IsAttachedSystem T S) (Q : K →ₐ[k] RealHahnSeriesField κ) (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K)) :
    S.L (S.xi (pointClass Q hQ)) = hT.residueIntermediateField Q := SetLike.ext' (hC.2.1 Q hQ)

theorem isLegal_of_isMove (hC : IsAttachedSystem T S) {i : I} {b : Bool} {A : Fin N → RealHahnSeriesField κ} {Q Q' : K →ₐ[k] RealHahnSeriesField κ}
    (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K)) (h : (T i).IsMove b A Q Q') :
    S.IsLegal (pointClass Q hQ) (fun j => (A j).coeff 0) := by
  unfold MoveSystem.IsLegal
  rw [residueField_grade_pointClass hC]
  exact CoeffsInBaseField.algebraicIndependent_of_isGaussPoint (isGaussPoint_of_isMove h)

theorem move_pointClass_of_isMove (hC : IsAttachedSystem T S) {i : I} {b : Bool} {A : Fin N → RealHahnSeriesField κ} {Q Q' : K →ₐ[k] RealHahnSeriesField κ}
    (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K)) (h : (T i).IsMove b A Q Q') :
    S.mv (i, b) (fun j => (A j).coeff 0) (pointClass Q hQ) = pointClass Q' (mem_pointsOverValuation_of_isMove h) := by
  obtain ⟨Q'', hQ'', h1, h2⟩ := hC.2.2.2.2 i b Q hQ A (isGaussPoint_of_isMove h).1 (isLegal_of_isMove hC hQ h)
  rw [h2]
  exact pointClass_eq_of_isNear _ _ (isNear_of_isMove h1 h (IsNear.refl Q) fun _ => rfl)

theorem exists_isMove_of_isLegal (hC : IsAttachedSystem T S) (i : I) (b : Bool) {A : Fin N → RealHahnSeriesField κ} (hA : ∀ j, ‖A j‖ ≤ 1)
    {Q : K →ₐ[k] RealHahnSeriesField κ} (hQ : Q ∈ pointsOverValuation k κ (normAbsoluteValue K)) (hL : S.IsLegal (pointClass Q hQ) (fun j => (A j).coeff 0)) :
    ∃ Q' hQ', (T i).IsMove b A Q Q' ∧ S.mv (i, b) (fun j => (A j).coeff 0) (pointClass Q hQ) = pointClass Q' hQ' :=
  hC.2.2.2.2 i b Q hQ A hA hL

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily
