import Desingularization.SemistableReduction.EquivariantFamilies.SimpleRootGeneration
import Desingularization.HahnEmbedding.GenericOverArithmetic
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem isNear_iff {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} : IsNear P Q ↔ Desingularization.AbsorbingWords.IsNear P Q := Iff.rfl

theorem mkPointClassOver_eq_of_isNear {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (h : Desingularization.AbsorbingWords.IsNear P Q) : Desingularization.AbsorbingWords.mkPointClassOver P hP = Desingularization.AbsorbingWords.mkPointClassOver Q hQ := Subtype.ext (Desingularization.AbsorbingWords.embeddingClass_eq_iff.2 h)

theorem isNear_of_mkPointClassOver_eq {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)} {hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)}
    (h : Desingularization.AbsorbingWords.mkPointClassOver P hP = Desingularization.AbsorbingWords.mkPointClassOver Q hQ) : Desingularization.AbsorbingWords.IsNear P Q := Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (congrArg Subtype.val h)

theorem isGaussTuple_of_isGaussPoint {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {b : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : Desingularization.AbsorbingWords.IsGaussPoint P b)
    (hb : ∀ i, ‖b i‖ = 1) : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P b 1 := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · change ‖b i‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact hb i)
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) b f‖₊
    exact_mod_cast h.2 f d

theorem isGaussPoint_of_isGaussTuple {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {b : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P b 1) :
    Desingularization.AbsorbingWords.IsGaussPoint P b := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · have h1 := h.1 i
    change ‖b i‖₊ = 1 at h1
    rw [← coe_nnnorm, h1]
    simp
  · have h2 := h.2 f d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h2
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) b f‖₊ at h2
    exact_mod_cast h2

theorem ne_zero_of_algebraicIndependent {L : Type*} [Field L] [Algebra L κ] {ι : Type*} {x : ι → κ}
    (h : AlgebraicIndependent L x) (i : ι) : x i ≠ 0 := by
  intro h0
  exact (h.transcendental i) (h0 ▸ isAlgebraic_zero)

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ (normAbsoluteValue K)) (Desingularization.AbsorbingWords.GradedEmbedding k κ (normAbsoluteValue K)) I N n}

theorem defField_index_mkPointClassOver_eq (hC : IsAttachedSystem T S) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) :
    S.L (S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ)) = Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q := SetLike.ext' (hC.2.1 Q hQ)

theorem isLegal_of_isTransformedEmbedding (hC : IsAttachedSystem T S) {i : I} {b : Bool} {A : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (h : (T i).IsTransformedEmbedding b A Q Q') :
    S.IsLegal (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) (fun j => (A j).coeff 0) := by
  unfold Desingularization.AbsorbingWords.MoveSystem.IsLegal
  rw [defField_index_mkPointClassOver_eq hC]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding h)

theorem move_mkPointClassOver_of_isTransformedEmbedding (hC : IsAttachedSystem T S) {i : I} {b : Bool} {A : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (h : (T i).IsTransformedEmbedding b A Q Q') :
    S.mv (i, b) (fun j => (A j).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Desingularization.AbsorbingWords.mkPointClassOver Q' (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h) := by
  obtain ⟨Q'', hQ'', h1, h2⟩ := hC.2.2.2.2 i b Q hQ A (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding h).1 (isLegal_of_isTransformedEmbedding hC hQ h)
  rw [h2]
  exact mkPointClassOver_eq_of_isNear _ _ (Desingularization.AbsorbingWords.GaussPointIsometries.isNear_of_isTransformedEmbedding h1 h (Desingularization.AbsorbingWords.IsNear.refl Q) fun _ => rfl)

theorem exists_isTransformedEmbedding_move_eq (hC : IsAttachedSystem T S) (i : I) (b : Bool) {A : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (hA : ∀ j, ‖A j‖ ≤ 1)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hL : S.IsLegal (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) (fun j => (A j).coeff 0)) :
    ∃ Q' hQ', (T i).IsTransformedEmbedding b A Q Q' ∧ S.mv (i, b) (fun j => (A j).coeff 0) (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = Desingularization.AbsorbingWords.mkPointClassOver Q' hQ' :=
  hC.2.2.2.2 i b Q hQ A hA hL

end Desingularization.SemistableReduction.EquivariantActions.TransformedEmbedding
