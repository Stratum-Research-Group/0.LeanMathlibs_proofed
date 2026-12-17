import Desingularization.LogResolution.AdditivePolynomials.InducedMatrix
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

section
variable {κ : Type u} [Field κ] {M : ℕ} {I : Ideal (MvPolynomial (Fin M) κ)}
  {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (hR : TriangularSubstActsOnEchelonBasis.{u}) (F : WeightEchelonBasis I Cb) (hIC : ∀ G ∈ I, G ∈ Cb)

def genericMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ) := fun a b => X (a, b)

def genericInducedMatrix : Matrix (Fin F.m) (Fin F.m) (MvPolynomial (Fin M × Fin M) κ) :=
  Matrix.of fun i i' => coeffPairing C (coordinateFunctionals hR F hIC i') (linearSubst genericMatrix (map C (F.y i)))

lemma map_eval_genericInducedMatrix (g : Matrix (Fin M) (Fin M) κ) :
    (genericInducedMatrix hR F hIC).map (eval fun z => g z.1 z.2) = inducedMatrix hR F hIC g := by
  refine Matrix.ext fun i i' => ?_
  simp only [Matrix.map_apply, genericInducedMatrix, inducedMatrix, Matrix.of_apply]
  set ψ : MvPolynomial (Fin M × Fin M) κ →+* κ := eval fun z => g z.1 z.2
  have hψC : ψ.comp C = RingHom.id κ := by ext c; simp [ψ]
  have hXg : (genericMatrix : Matrix (Fin M) (Fin M) (MvPolynomial (Fin M × Fin M) κ)).map ψ = g := by
    ext a b; simp [ψ, genericMatrix]
  rw [map_coeffPairing, hψC, map_linearSubst, hXg, map_map, hψC, MvPolynomial.map_id]

lemma memUnitriangularStabilizer_inducedMatrix {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g) (hu : IsLowerUnitriangular g) :
    MemUnitriangularStabilizer (RingHom.id κ) F.boundedDegreeRelations (inducedMatrix hR F hIC g) := by
  obtain ⟨hTri, hdiag, -, hst⟩ := inducedMatrix_spec hR F hIC hg
  refine ⟨⟨fun i => ?_, hTri⟩, hst⟩
  rw [hdiag i]
  exact Finset.prod_eq_one fun a _ => by rw [hu.1 a, one_pow]

lemma inducedMatrix_eq_one_of_linearSubst_sub_mem {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : ∀ G ∈ Cb, linearSubst g G - G ∈ I) : inducedMatrix hR F hIC g = 1 :=
  (inducedMatrix_eq_one_iff hR F hIC hg).2 fun i => h _ (F.mem i)

lemma forall_linearSubst_sub_mem_of_inducedMatrix_eq_one {g : Matrix (Fin M) (Fin M) κ} (hg : IsTriangularPreserving (I := I) (Cb := Cb) g)
    (h : inducedMatrix hR F hIC g = 1) : ∀ G ∈ Cb, linearSubst g G - G ∈ I :=
  forall_linearSubst_sub_mem_of_basis F hg ((inducedMatrix_eq_one_iff hR F hIC hg).1 h)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (A : InfiniteDeckTower U) (n : ℕ)
  (hι : ∀ r : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K', ∃ y : unitBall U, (y : P) ∈ invariantSubring U (A.E n) ∧ reduction U y = residueFieldToResidueRing U r)

lemma mem_reducedInvariants_of_mem_residueIdeal : ∀ G ∈ U.I, G ∈ reducedInvariants U (A.E n) hι := by
  intro G hG
  refine ⟨0, (invariantSubring U (A.E n)).zero_mem, ?_⟩
  rw [map_zero, eq_comm, ← mem_residueIdeal_iff]; exact hG

lemma apply_mem_invariantSubring_of_mem_group {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) (y : U.AA) (hy : (y : P) ∈ invariantSubring U (A.E n)) :
    ((θ y : U.AA) : P) ∈ invariantSubring U (A.E n) := by
  rw [mem_invariantSubring_iff] at hy ⊢
  intro ε hε
  have h1 : θ⁻¹ * ε * θ⁻¹⁻¹ ∈ A.E n := A.normal n θ⁻¹ (A.Γ.inv_mem hθ) ε hε
  rw [inv_inv] at h1
  have h2 := hy _ h1
  calc ε (θ y) = (θ * θ⁻¹) (ε (θ y)) := by rw [mul_inv_cancel]; rfl
    _ = θ ((θ⁻¹ * ε * θ) y) := rfl
    _ = θ y := by rw [h2]

lemma isTriangularPreserving_reducedFrameMatrix {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ) :
    IsTriangularPreserving (I := U.I) (Cb := reducedInvariants U (A.E n) hι) (reducedFrameMatrix U A θ) ∧ IsLowerUnitriangular (reducedFrameMatrix U A θ) := by
  obtain ⟨hu, hact⟩ := reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hθ
  refine ⟨⟨hu.2, fun G hG => ?_, fun G hG => ?_⟩, hu⟩
  · rw [mem_residueIdeal_iff] at hG ⊢
    rw [← hact, hG, map_zero]
  · obtain ⟨y, hyC, hy⟩ := hG
    refine ⟨unitBallMap U θ (A.grp.iso θ hθ) y, ?_, ?_⟩
    · exact apply_mem_invariantSubring_of_mem_group U A n hθ ⟨y, y.2.1⟩ hyC
    · rw [← hact, ← hy]; rfl

lemma linearSubst_reducedFrameMatrix_sub_mem_of_mem_exhaustion {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.E n) :
    ∀ G ∈ reducedInvariants U (A.E n) hι, linearSubst (reducedFrameMatrix U A θ) G - G ∈ U.I := by
  intro G hG
  obtain ⟨y, hyC, hy⟩ := hG
  rw [mem_residueIdeal_iff, map_sub, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A (A.le n hθ)).2, ← hy, sub_eq_zero]
  have h := (mem_invariantSubring_iff U (A.E n) ⟨y, y.2.1⟩).1 hyC θ hθ
  have h2 : ((θ ⟨y, y.2.1⟩ : U.AA) : P) = y := congrArg (fun z : U.AA => (z : P)) h
  have h' : unitBallMap U θ (A.grp.iso θ (A.le n hθ)) y = y := Subtype.ext h2
  change reduction U (unitBallMap U θ _ y) = reduction U y
  rw [h']

lemma mem_exhaustion_of_linearSubst_sub_mem [Infinite (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')] {θ : U.AA ≃+* U.AA} (hθ : θ ∈ A.Γ)
    (h : ∀ G ∈ reducedInvariants U (A.E n) hι, linearSubst (reducedFrameMatrix U A θ) G - G ∈ U.I) : θ ∈ A.E n := by
  apply mem_exhaustion_of_residueRingMap_reduction_eq U A n hθ
  intro y hy
  obtain ⟨Gb, hGb⟩ := exists_evalReducedFrame_eq_reduction U y
  have hGbC : Gb ∈ reducedInvariants U (A.E n) hι := ⟨y, hy, hGb.symm⟩
  have := h Gb hGbC
  rw [mem_residueIdeal_iff, map_sub, sub_eq_zero, ← (reducedFrameMatrix_isLowerUnitriangular_and_linearSubst U A hθ).2] at this
  rw [← hGb, this]

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
end
