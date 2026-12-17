import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.SetupWithInverseBase
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.HahnFieldEmbeddings.WordExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ClosedSubringPBasis
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemMoves
import Desingularization.LogResolution.HahnFieldEmbeddings.WordLetters
import Desingularization.HahnEmbedding.FiberGroupAction
open Set MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField

section
variable {k₁ κ 𝒜 Y Ξ I : Type*} [Field k₁] [Field κ] [Algebra k₁ κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k₁ κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

def applyShapeLetter (α : Fin M → Fin N → κ) (s : κ) (y : Y) (t : ((I × Bool) × Fin M) ⊕ Bool) : Y :=
  match t with
  | .inl (l, j) => S.mv l (α j) y
  | .inr b => R.rho (if b then s else -s) y

theorem applyShapeLetter_inl (α : Fin M → Fin N → κ) (s : κ) (y : Y) (l : I × Bool) (j : Fin M) :
    applyShapeLetter R α s y (.inl (l, j)) = S.mv l (α j) y := rfl

theorem applyShapeLetter_inr (α : Fin M → Fin N → κ) (s : κ) (y : Y) (b : Bool) :
    applyShapeLetter R α s y (.inr b) = R.rho (if b then s else -s) y := rfl

theorem evalShape_cons (x : ((I × Bool) × Fin M) ⊕ Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Y) :
    S.evalShape R (x :: l) α s y = S.evalShape R l α s (applyShapeLetter R α s y x) := rfl

theorem isLegalShape_of_cons {x : ((I × Bool) × Fin M) ⊕ Bool} {l : List (((I × Bool) × Fin M) ⊕ Bool)}
    {α : Fin M → Fin N → κ} {s : κ} {y : Y} (h : S.IsLegalShape R (x :: l) α s y) :
    S.IsLegalShape R l α s (applyShapeLetter R α s y x) := by
  intro p q l' j e
  have := h (x :: p) q l' j (by rw [e]; rfl)
  rwa [evalShape_cons] at this

theorem smul_evalShape (σ : 𝒜) : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Y), S.IsLegalShape R l α s y →
    σ • S.evalShape R l α s y = S.evalShape R l (fun i j => S.res σ (α i j)) (S.res σ s) (σ • y)
  | [], _, _, _, _ => rfl
  | x :: l, α, s, y, h => by
    rw [evalShape_cons, evalShape_cons, smul_evalShape σ l α s _ (isLegalShape_of_cons R h)]
    congr 1
    rcases x with ⟨l', j⟩ | b
    · rw [applyShapeLetter_inl, applyShapeLetter_inl]
      exact S.mv_smul σ l' (α j) y (h [] l l' j rfl)
    · rw [applyShapeLetter_inr, applyShapeLetter_inr, R.rho_smul]
      cases b <;> simp [map_neg]

theorem evalShape_inj : ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (α : Fin M → Fin N → κ) (s : κ)
    (y y' : Y), S.IsLegalShape R l α s y → S.IsLegalShape R l α s y' →
    S.evalShape R l α s y = S.evalShape R l α s y' → y = y'
  | [], _, _, _, _, _, _, e => e
  | x :: l, α, s, y, y', h, h', e => by
    rw [evalShape_cons, evalShape_cons] at e
    have e' := evalShape_inj l α s _ _ (isLegalShape_of_cons R h) (isLegalShape_of_cons R h') e
    rcases x with ⟨l', j⟩ | b
    · rw [applyShapeLetter_inl, applyShapeLetter_inl] at e'
      exact S.move_injective l' (h [] l l' j rfl) (h' [] l l' j rfl) e'
    · rw [applyShapeLetter_inr, applyShapeLetter_inr] at e'
      have := congrArg (R.rho (-(if b then s else -s))) e'
      rwa [← R.rho_add, ← R.rho_add, neg_add_cancel, R.rho_zero, R.rho_zero] at this

end

section
variable {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [Algebra k κ] {ι₀ : g →ₐ[k] κ}

theorem isGenericOver_residueFieldImage_iff {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (gP : HasResidueMap ι₀ P) {J : Type*} {a : J → κ} :
    Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (Desingularization.AbsorbingWords.residueFieldImage P) a ↔ AlgebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P) a := by
  have e : (Desingularization.AbsorbingWords.residueFieldImage P : Set κ) = ((residueFieldOfPoint gP : IntermediateField ι₀.fieldRange κ) : Set κ) := rfl
  rw [e, Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent]
  exact ⟨algebraicIndependent_of_ringHom_compat (R := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P) (S := residueFieldOfPoint gP) ⟨⟨⟨fun c => ⟨c.1, c.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
      (fun _ => rfl),
    algebraicIndependent_of_ringHom_compat (R := residueFieldOfPoint gP) (S := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P) ⟨⟨⟨fun c => ⟨c.1, c.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
      (fun _ => rfl)⟩

end

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}

theorem index_eq_of_sameGraded (hc : IsAttachedSystem T S) {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v} {hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v}
    {gP : HasResidueMap ι₀ P} {gQ : HasResidueMap ι₀ Q} (h : Desingularization.AbsorbingWords.SameGraded P Q) :
    S.xi (pointClass v Q hQ gQ) = S.xi (pointClass v P hP gP) :=
  Subtype.ext (by rw [hc.1, hc.1]; exact Quotient.sound h.symm)

theorem sameGraded_of_index_eq (hc : IsAttachedSystem T S) {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v} {hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v}
    {gP : HasResidueMap ι₀ P} {gQ : HasResidueMap ι₀ Q} (h : S.xi (pointClass v Q hQ gQ) = S.xi (pointClass v P hP gP)) : Desingularization.AbsorbingWords.SameGraded P Q := by
  have h1 := congrArg Subtype.val h
  rw [hc.1, hc.1] at h1
  exact (Quotient.exact h1).symm

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation
