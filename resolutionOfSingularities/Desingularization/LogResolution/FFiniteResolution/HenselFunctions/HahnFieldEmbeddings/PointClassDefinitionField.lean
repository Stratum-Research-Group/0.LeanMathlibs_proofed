import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemMoves
import Desingularization.LogResolution.HahnFieldEmbeddings.MovesOnPointsOver
open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

theorem algebraicIndependent_of_subset {κ R S : Type*} [Field κ] [Field R] [Field S] [Algebra R κ] [Algebra S κ]
    {L₁ : IntermediateField R κ} {L₂ : IntermediateField S κ} (h : (L₁ : Set κ) ⊆ L₂) {ι : Type*} {a : ι → κ}
    (H : AlgebraicIndependent L₂ a) : AlgebraicIndependent L₁ a :=
  algebraicIndependent_of_ringHom_compat (Subfield.inclusion (S := L₁.toSubfield) (T := L₂.toSubfield) h) (fun _ => rfl) H

section
variable {k g κ : Type u} [Field k] [Field g] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  [Algebra k g] [Algebra g K] {ι₀ : g →ₐ[k] κ} {N : ℕ}

theorem pointClass_eq_of_isNear {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gP : HasResidueMap ι₀ P) (gQ : HasResidueMap ι₀ Q) (h : Desingularization.AbsorbingWords.IsNear P Q) : pointClass (normAbsoluteValue K) P hP gP = pointClass (normAbsoluteValue K) Q hQ gQ :=
  Subtype.ext (mkPointClassOver_eq_of_isNear hP hQ h)

theorem isNear_of_pointClass_eq {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)} {hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)}
    {gP : HasResidueMap ι₀ P} {gQ : HasResidueMap ι₀ Q} (h : pointClass (normAbsoluteValue K) P hP gP = pointClass (normAbsoluteValue K) Q hQ gQ) : Desingularization.AbsorbingWords.IsNear P Q :=
  isNear_of_mkPointClassOver_eq (hP := hP) (hQ := hQ) (congrArg Subtype.val h)

theorem pointClass_congr {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (e : P = Q) (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gP : HasResidueMap ι₀ P) (gQ : HasResidueMap ι₀ Q) : pointClass (normAbsoluteValue K) P hP gP = pointClass (normAbsoluteValue K) Q hQ gQ := by
  subst e
  rfl

variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) I N n}

theorem index_pointClass_eq_of_sameGraded [IsScalarTower k g K] (hC : IsAttachedSystem T S) {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (gQ : HasResidueMap ι₀ Q) (h : Desingularization.AbsorbingWords.SameGraded P Q) :
    S.xi (pointClass (normAbsoluteValue K) P hP gP) = S.xi (pointClass (normAbsoluteValue K) Q hQ gQ) :=
  Subtype.ext (by rw [hC.1, hC.1]; exact Quotient.sound h)

theorem defField_index_pointClass_eq_residueFieldImage [IsScalarTower k g K] (hC : IsAttachedSystem T S) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gQ : HasResidueMap ι₀ Q) : (S.L (S.xi (pointClass (normAbsoluteValue K) Q hQ gQ)) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage Q := hC.2.1 Q hQ gQ

theorem defField_index_pointClass_subset_residueField [IsScalarTower k g K] (hC : IsAttachedSystem T S) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gQ : HasResidueMap ι₀ Q) : (S.L (S.xi (pointClass (normAbsoluteValue K) Q hQ gQ)) : Set κ) ⊆ Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q := fun c hc => by
  rw [defField_index_pointClass_eq_residueFieldImage hC Q hQ gQ] at hc
  obtain ⟨f, hf, rfl⟩ := hc
  exact Desingularization.AbsorbingWords.GaussPointIsometries.mem_residueIntermediateField_iff.2 ⟨f, hf, rfl⟩

theorem residueIntermediateField_subset_defField_index [IsScalarTower k g K] (hC : IsAttachedSystem T S) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gQ : HasResidueMap ι₀ Q) : (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField Q : Set κ) ⊆ S.L (S.xi (pointClass (normAbsoluteValue K) Q hQ gQ)) := fun c hc => by
  rw [defField_index_pointClass_eq_residueFieldImage hC Q hQ gQ]
  obtain ⟨f, hf, rfl⟩ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_residueIntermediateField_iff.1 hc
  exact ⟨f, hf, rfl⟩

theorem isLegal_of_isGaussPoint [IsScalarTower k g K] (hC : IsAttachedSystem T S) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gQ : HasResidueMap ι₀ Q) {A : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : Desingularization.AbsorbingWords.IsGaussPoint Q A) :
    S.IsLegal (pointClass (normAbsoluteValue K) Q hQ gQ) (fun j => (A j).coeff 0) :=
  algebraicIndependent_of_subset (defField_index_pointClass_subset_residueField hC Q hQ gQ) (Desingularization.AbsorbingWords.GaussPointIsometries.algebraicIndependent_of_isGaussPoint h)

theorem isLegal_of_isTransformedEmbedding [IsScalarTower k g K] (hC : IsAttachedSystem T S) {i : I} {b : Bool} {A : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gQ : HasResidueMap ι₀ Q) (h : (T i).IsTransformedEmbedding b A Q Q') :
    S.IsLegal (pointClass (normAbsoluteValue K) Q hQ gQ) (fun j => (A j).coeff 0) :=
  isLegal_of_isGaussPoint hC hQ gQ (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding h)

theorem exists_move_eq_pointClass [IsScalarTower k g K] (hC : IsAttachedSystem T S) (i : I) (b : Bool) {A : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hA : ∀ j, ‖A j‖ ≤ 1) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gQ : HasResidueMap ι₀ Q)
    (hL : S.IsLegal (pointClass (normAbsoluteValue K) Q hQ gQ) (fun j => (A j).coeff 0)) :
    ∃ Q' hQ' gQ', (T i).IsTransformedEmbedding b A Q Q' ∧
      S.mv (i, b) (fun j => (A j).coeff 0) (pointClass (normAbsoluteValue K) Q hQ gQ) = pointClass (normAbsoluteValue K) Q' hQ' gQ' :=
  hC.2.2.2.2 i b Q hQ gQ A hA hL

theorem move_pointClass [IsScalarTower k g K] (hC : IsAttachedSystem T S) {i : I} {b : Bool} {A : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gQ : HasResidueMap ι₀ Q) (gQ' : HasResidueMap ι₀ Q') (h : (T i).IsTransformedEmbedding b A Q Q') :
    S.mv (i, b) (fun j => (A j).coeff 0) (pointClass (normAbsoluteValue K) Q hQ gQ) = pointClass (normAbsoluteValue K) Q' (Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h) gQ' := by
  obtain ⟨Q'', hQ'', gQ'', h1, h2⟩ := exists_move_eq_pointClass hC i b (Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_isTransformedEmbedding h).1 hQ gQ (isLegal_of_isTransformedEmbedding hC hQ gQ h)
  rw [h2]
  exact pointClass_eq_of_isNear _ _ _ _ (Desingularization.AbsorbingWords.GaussPointIsometries.isNear_of_isTransformedEmbedding h1 h (Desingularization.AbsorbingWords.IsNear.refl Q) fun _ => rfl)

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
