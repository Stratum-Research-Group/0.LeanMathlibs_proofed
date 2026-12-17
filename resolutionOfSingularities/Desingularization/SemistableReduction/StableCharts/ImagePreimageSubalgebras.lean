import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.TorusLocalMonomialization
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobian
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FieldRangeMonomialization

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rw [sub_add_cancel] at this
  rw [this, max_eq_right h.le]

def preimageSubalgebra {D : IntermediateField k Ω} (Q : D →ₐ[k] Ω) (V : Subalgebra k Ω) : Subalgebra k Ω :=
  (V.comap Q).map D.val

def imageSubalgebra {D : IntermediateField k Ω} (Q : D →ₐ[k] Ω) (S : Subalgebra k Ω) : Subalgebra k Ω :=
  (S.comap D.val).map Q

theorem mem_preimageSubalgebra {D : IntermediateField k Ω} {Q : D →ₐ[k] Ω} {V : Subalgebra k Ω} (y : D) (h : Q y ∈ V) :
    (y : Ω) ∈ preimageSubalgebra Q V := ⟨y, h, rfl⟩

theorem apply_mem_imageSubalgebra {D : IntermediateField k Ω} {Q : D →ₐ[k] Ω} {S : Subalgebra k Ω} (y : D) (h : (y : Ω) ∈ S) :
    Q y ∈ imageSubalgebra Q S := ⟨y, h, rfl⟩

theorem imageSubalgebra_le_of_le_preimageSubalgebra {D : IntermediateField k Ω} {Q : D →ₐ[k] Ω} {S V : Subalgebra k Ω} (h : S ≤ preimageSubalgebra Q V) :
    imageSubalgebra Q S ≤ V := by
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨y', hy', hyy⟩ := h hy
  have : y' = y := Subtype.ext hyy
  rw [← this]
  exact hy'

theorem imageSubalgebra_mono {D : IntermediateField k Ω} {Q : D →ₐ[k] Ω} {S S' : Subalgebra k Ω} (h : S ≤ S') :
    imageSubalgebra Q S ≤ imageSubalgebra Q S' := by
  rintro z ⟨y, hy, rfl⟩
  exact ⟨y, h hy, rfl⟩

theorem isGaussTuple_fin_zero (L : IntermediateField k Ω) (b : Fin 0 → Ω) (r : Fin 0 → ℝ≥0) : IsGaussTuple (normValuation Ω) L.val b r := by
  refine ⟨fun i => i.elim0, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty p]
  simp

theorem nnnorm_det_derivation_eq_mul_logJacobian [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω)) {F : IntermediateField k Ω}
    (R₁ R'' : MonomialChart (normValuation Ω) F) {J : Ω} (hJ : R₁.IsLogJacobian R'' J)
    {I : Type} [Fintype I] [DecidableEq I] (e₁ : I ≃ R₁.CoordinateIndex) (e'' : I ≃ R''.CoordinateIndex)
    (d₁ : R₁.CoordinateIndex → Derivation k F Ω) (hd₁ : R₁.IsDualDerivationBasis d₁) (d'' : R''.CoordinateIndex → Derivation k F Ω) (hd'' : R''.IsDualDerivationBasis d'')
    (τ ν : I → F) :
    ‖Matrix.det (Matrix.of fun i j => d'' (e'' j) (τ i) / (ν i : Ω))‖₊ =
      ‖J‖₊ * ‖Matrix.det (Matrix.of fun i j => d₁ (e₁ j) (τ i) / (ν i : Ω))‖₊ := by
  obtain ⟨eJ, dJ, τJ, hdJ, hτJ, rfl⟩ := hJ
  have hexp := ((Desingularization.SemistableReduction.Charts.TrivialOnBase.dualDerivationsExistUnique_of_isTrivialOnBase hw F R₁).2 d₁ hd₁).2.2.2.2
  have huniq : dJ = d'' := ((Desingularization.SemistableReduction.Charts.TrivialOnBase.dualDerivationsExistUnique_of_isTrivialOnBase hw F R'').2 d'' hd'').2.2.2.1 dJ hdJ
  subst huniq
  let A : Matrix I R₁.CoordinateIndex Ω := Matrix.of fun j l => dJ (e'' j) (τJ l) / R₁.logNormalizer l
  let B : Matrix R₁.CoordinateIndex I Ω := Matrix.of fun l i => d₁ l (τ i) / (ν i : Ω)
  have hP : (Matrix.of fun i j => dJ (e'' j) (τ i) / (ν i : Ω)).transpose = A * B := by
    ext j i
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, hexp (dJ (e'' j)) τJ hτJ (τ i),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [A, B, Matrix.of_apply]
    ring
  have hAB : A * B = A.submatrix id e₁ * B.submatrix e₁ id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hB : B.submatrix e₁ id = (Matrix.of fun i j => d₁ (e₁ j) (τ i) / (ν i : Ω)).transpose := by
    ext i j
    rfl
  have hA : A.submatrix id e₁ =
      ((Matrix.of fun i j => dJ (eJ j) (τJ i) / R₁.logNormalizer i).submatrix e₁ (e''.trans eJ.symm)).transpose := by
    ext j j'
    simp [A]
  rw [← Matrix.det_transpose, hP, hAB, hB, hA, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    nnnorm_mul, nnnorm_det_submatrix]

end
end FieldRangeMonomialization
end Desingularization.SemistableReduction.FormalFlows
