import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DegreeImageSubmodule
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DegreeImageSubmodule

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ProjectiveSpaceFinite.ProjRestrictScalarsGrading Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_comp_specMap_quotientMk_eq {A : Type u} [CommRing A] (q : Ideal A) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (hq : ∀ a ∈ q, f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) = 0) :
    ∃ g : X ⟶ Spec (CommRingCat.of (A ⧸ q)),
      g ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q)) = f := by
  let φ : A →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom
  have hφ : ∀ a ∈ q, φ a = 0 := hq
  refine ⟨X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift q φ hφ)), ?_⟩
  have e1 : f = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
    conv_lhs => rw [← Category.comp_id f, ← toSpecΓ_SpecMap_ΓSpecIso_inv,
      Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp]
    rfl
  rw [e1, Category.assoc, ← Spec.map_comp]
  congr 2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DegreeImageSubmodule

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DegreeImageSubmodule Desingularization.LogResolution.ExistenceOfResolution.ProjectiveSpaceFinite.ProjRestrictScalarsGrading Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

theorem quasiProjectiveCompFinite : QuasiProjectiveCompFinite.{u} := by
  intro A B _ _ ψ q hfin Y f ⟨N, j, hj, hjf⟩ hq
  obtain ⟨g0, hg0⟩ := exists_comp_specMap_quotientMk_eq q f hq
  have hPN := isPullback_projectiveSpaceOfDim (Ideal.Quotient.mk q) N
  let j' : Y ⟶ projectiveSpaceOfDim (A ⧸ q) N := hPN.lift j g0 (by rw [hjf, hg0])
  have : IsImmersion (j' ≫ projectiveSpaceBaseChangeMap (Ideal.Quotient.mk q) N) := by rw [hPN.lift_fst]; exact hj
  have : IsImmersion j' := IsImmersion.of_comp j' (projectiveSpaceBaseChangeMap (Ideal.Quotient.mk q) N)
  let _ : Algebra B (A ⧸ q) := ((Ideal.Quotient.mk q).comp ψ).toAlgebra
  have : Module.Finite B (A ⧸ q) := hfin
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := B) (M := A ⧸ q)
  let e : Fin (r + 1) → A ⧸ q := Fin.cons 1 s
  have he : Submodule.span B (Set.range e) = ⊤ := by
    refine eq_top_iff.2 (hs ▸ Submodule.span_mono ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨k.succ, by simp [e]⟩
  let M : ℕ := N * r + N + r
  let eqv : Fin (N + 1) × Fin (r + 1) ≃ Fin (M + 1) := finProdFinEquiv.trans (finCongr (by simp only [M]; ring))
  let g : Fin (M + 1) → MvPolynomial (Fin (N + 1)) (A ⧸ q) :=
    fun t => C (e (eqv.symm t).2) * X (eqv.symm t).1
  have hg : ∀ t, g t ∈ restrictScalarsGrading B (A ⧸ q) N 1 := fun t => by
    rw [mem_restrictScalarsGrading_iff, mem_homogeneousSubmodule]
    simpa using (isHomogeneous_C (Fin (N + 1)) (e (eqv.symm t).2)).mul (isHomogeneous_X (A ⧸ q) (eqv.symm t).1)
  have hCX : ∀ (a : A ⧸ q) i, (C a * X i : MvPolynomial (Fin (N + 1)) (A ⧸ q)) ∈ degreeImageSubmodule B g 1 := by
    refine C_mul_X_mem_degreeImageSubmodule_of_span g he ?_
    rintro _ ⟨k, rfl⟩ i
    refine (mem_degreeImageSubmodule g).2 ⟨X (eqv (i, k)), isHomogeneous_X _ _, ?_⟩
    simp [g]
  have hsurj : ∀ n, 1 ≤ n → restrictScalarsGrading B (A ⧸ q) N (n * 1) ≤
      (homogeneousSubmodule (Fin (M + 1)) B n).map (aeval g).toLinearMap := fun n hn p hp => by
    rw [mul_one, mem_restrictScalarsGrading_iff, mem_homogeneousSubmodule] at hp
    exact mem_degreeImageSubmodule_of_isHomogeneous g hCX hn hp
  have := isClosedImmersion_projToProjectiveSpace (𝒜 := restrictScalarsGrading B (A ⧸ q) N) le_rfl hg hsurj
  refine ⟨M, j' ≫ toProjRestrictScalarsGrading B (A ⧸ q) N ≫ projToProjectiveSpace (𝒜 := restrictScalarsGrading B (A ⧸ q) N) le_rfl hg hsurj, inferInstance, ?_⟩
  have key : Proj.toSpecZero (Desingularization.LogResolution.ExistenceOfResolution.ProjectiveSpaceFinite.ProjRestrictScalarsGrading.totalDegreeGrading (A ⧸ q) N) ≫ Spec.map (CommRingCat.ofHom (gradeZeroRestrictScalarsToTotalDegree B (A ⧸ q) N)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (restrictScalarsGrading B (A ⧸ q) N 0))) =
      projectiveSpaceOfDim.toSpec (A ⧸ q) N ≫ Spec.map (CommRingCat.ofHom (algebraMap B (A ⧸ q))) := by
    rw [projectiveSpaceOfDim.toSpec, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
  simp only [Category.assoc]
  rw [projToProjectiveSpace_comp_toSpec, reassoc_of% (toProjRestrictScalarsGrading_comp_toSpecZero B (A ⧸ q) N), key, hPN.lift_snd_assoc, ← hg0,
    Category.assoc, ← Spec.map_comp]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
