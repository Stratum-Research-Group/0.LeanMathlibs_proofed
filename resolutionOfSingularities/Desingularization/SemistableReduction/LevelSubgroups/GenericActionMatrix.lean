import Desingularization.SemistableReduction.LevelSubgroups.ActionMatrix
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (hR : TriangularSubstActsOnEchelonBasis.{u}) (F : WeightEchelonBasis I Cb) (hIC : ∀ G ∈ I, G ∈ Cb)

def genericMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ) := fun a b => X (a, b)

def genericActionMatrix : Matrix (Fin F.m) (Fin F.m) (MvPolynomial (Fin M × Fin M) κ) :=
  Matrix.of fun i i' => coeffPairing C (dualFunctionals hR F hIC i') (linearSubst genericMatrix (map C (F.y i)))

lemma map_genericActionMatrix_eval (g : Matrix (Fin M) (Fin M) κ) :
    (genericActionMatrix hR F hIC).map (eval fun z => g z.1 z.2) = actionMatrix hR F hIC g := by
  refine Matrix.ext fun i i' => ?_
  simp only [Matrix.map_apply, genericActionMatrix, actionMatrix, Matrix.of_apply]
  set ψ : MvPolynomial (Fin M × Fin M) κ →+* κ := eval fun z => g z.1 z.2
  have hψC : ψ.comp C = RingHom.id κ := by ext c; simp [ψ]
  have hXg : (genericMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ)).map ψ = g := by
    ext a b; simp [ψ, genericMatrix]
  rw [map_coeffPairing, hψC, map_linearSubst, hXg, map_map, hψC, MvPolynomial.map_id]

lemma stabilizesSpan_actionMatrix {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) (hu : IsUnitriangular g) :
    StabilizesSpan (RingHom.id κ) F.boundedRelations (actionMatrix hR F hIC g) := by
  obtain ⟨hTri, hdiag, -, hst⟩ := actionMatrix_spec hR F hIC hg
  refine ⟨⟨fun i => ?_, hTri⟩, hst⟩
  rw [hdiag i]
  exact Finset.prod_eq_one fun a _ => by rw [hu.1 a, one_pow]

lemma actionMatrix_eq_one_of_linearSubst_sub_mem {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : ∀ G ∈ Cb, linearSubst g G - G ∈ I) : actionMatrix hR F hIC g = 1 :=
  (actionMatrix_eq_one_iff hR F hIC hg).2 fun i => h _ (F.mem i)

lemma linearSubst_sub_mem_of_actionMatrix_eq_one {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : actionMatrix hR F hIC g = 1) : ∀ G ∈ Cb, linearSubst g G - G ∈ I :=
  linearSubst_sub_mem_of_forall_basis F hg ((actionMatrix_eq_one_iff hR F hIC hg).1 h)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (A : DeckGroupExhaustion U) (n : ℕ)
  (hι : ∀ r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', ∃ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) ∧ reduction U y = residueFieldToResidueRing U r)

lemma mem_invariantReductions_of_mem_residueIdeal : ∀ G ∈ U.I, G ∈ invariantReductions U (A.E n) hι := by
  intro G hG
  refine ⟨0, (invariantSubring U (A.E n)).zero_mem, ?_⟩
  rw [map_zero, eq_comm, ← mem_residueIdeal_iff]; exact hG

lemma map_mem_invariantSubring_of_mem_deckGroup {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (y : U.AA) (hy : (y : P) ∈ invariantSubring U (A.E n)) :
    ((θ y : U.AA) : P) ∈ invariantSubring U (A.E n) := by
  rw [mem_invariantSubring_iff] at hy ⊢
  intro ε hε
  have h1 : θ⁻¹ * ε * θ⁻¹⁻¹ ∈ A.E n := A.normal n θ⁻¹ (A.Γ.inv_mem hθ) ε hε
  rw [inv_inv] at h1
  have h2 := hy _ h1
  calc ε (θ y) = (θ * θ⁻¹) (ε (θ y)) := by rw [mul_inv_cancel]; rfl
    _ = θ ((θ⁻¹ * ε * θ) y) := rfl
    _ = θ y := by rw [h2]

lemma isTriangularPreserving_residueFrameMatrix {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) :
    IsTriangularPreserving (I := U.I) (Cb := invariantReductions U (A.E n) hι) (residueFrameMatrix U A θ) ∧ IsUnitriangular (residueFrameMatrix U A θ) := by
  obtain ⟨hu, hact⟩ := residueFrameMatrix_isUnitriangular_and_linearSubst U A hθ
  refine ⟨⟨hu.2, fun G hG => ?_, fun G hG => ?_⟩, hu⟩
  · rw [mem_residueIdeal_iff] at hG ⊢
    rw [← hact, hG, map_zero]
  · obtain ⟨y, hyC, hy⟩ := hG
    refine ⟨unitBallMap U θ (A.grp.iso θ hθ) y, ?_, ?_⟩
    · exact map_mem_invariantSubring_of_mem_deckGroup U A n hθ ⟨y, y.2.1⟩ hyC
    · rw [← hact, ← hy]; rfl

lemma linearSubst_residueFrameMatrix_sub_mem_of_mem_finiteSubgroup {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.E n) :
    ∀ G ∈ invariantReductions U (A.E n) hι, linearSubst (residueFrameMatrix U A θ) G - G ∈ U.I := by
  intro G hG
  obtain ⟨y, hyC, hy⟩ := hG
  rw [mem_residueIdeal_iff, map_sub, ← (residueFrameMatrix_isUnitriangular_and_linearSubst U A (A.le n hθ)).2, ← hy, sub_eq_zero]
  have h := (mem_invariantSubring_iff U (A.E n) ⟨y, y.2.1⟩).1 hyC θ hθ
  have h2 : ((θ ⟨y, y.2.1⟩ : U.AA) : P) = y := congrArg (fun z : U.AA => (z : P)) h
  have h' : unitBallMap U θ (A.grp.iso θ (A.le n hθ)) y = y := Subtype.ext h2
  change reduction U (unitBallMap U θ _ y) = reduction U y
  rw [h']

lemma mem_finiteSubgroup_of_linearSubst_sub_mem [Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')] {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (h : ∀ G ∈ invariantReductions U (A.E n) hι, linearSubst (residueFrameMatrix U A θ) G - G ∈ U.I) : θ ∈ A.E n := by
  apply mem_finiteSubgroup_of_residueRingMap_reduction_eq U A n hθ
  intro y hy
  obtain ⟨Gb, hGb⟩ := exists_evalResidueFrame_eq_reduction U y
  have hGbC : Gb ∈ invariantReductions U (A.E n) hι := ⟨y, hy, hGb.symm⟩
  have := h Gb hGbC
  rw [mem_residueIdeal_iff, map_sub, sub_eq_zero, ← (residueFrameMatrix_isUnitriangular_and_linearSubst U A hθ).2] at this
  rw [← hGb, this]

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
