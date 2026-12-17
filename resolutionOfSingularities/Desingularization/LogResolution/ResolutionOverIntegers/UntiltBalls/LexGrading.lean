import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GradedEtalePresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

section
variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] {j : ℕ}
  (𝒜 : (Fin j → ℤ) → σ) [GradedRing 𝒜]

def lexGrading : Lex (Fin j → ℤ) → σ := fun i => 𝒜 (ofLex i)

noncomputable instance instGradedRingLexGrading [d : DecidableEq (Lex (Fin j → ℤ))] : GradedRing (lexGrading 𝒜) := by
  obtain rfl : d = (inferInstance : DecidableEq (Fin j → ℤ)) := Subsingleton.elim _ _
  exact ‹GradedRing 𝒜›

theorem largestHomogeneousSubideal_lexGrading_eq (I : Ideal A) : (I.homogeneousCore 𝒜).toIdeal = (I.homogeneousCore (lexGrading 𝒜)).toIdeal := by
  show I.homogeneousCore' 𝒜 = I.homogeneousCore' (lexGrading 𝒜)
  unfold Ideal.homogeneousCore'
  congr 1

theorem isPrime_largestHomogeneousSubideal {I : Ideal A} (h : I.IsPrime) :
    (I.homogeneousCore 𝒜).toIdeal.IsPrime := by
  rw [largestHomogeneousSubideal_lexGrading_eq]
  exact h.homogeneousCore (𝒜 := lexGrading 𝒜)

theorem isHomogeneous_of_mem_minimalPrimes {I P : Ideal A} (hI : I.IsHomogeneous 𝒜)
    (hP : P ∈ I.minimalPrimes) : P.IsHomogeneous 𝒜 := by
  have hPp : P.IsPrime := hP.1.1
  have hIP : I ≤ P := hP.1.2
  set Q := (P.homogeneousCore 𝒜).toIdeal
  have hQp : Q.IsPrime := isPrime_largestHomogeneousSubideal 𝒜 hPp
  have hQP : Q ≤ P := Ideal.toIdeal_homogeneousCore_le 𝒜 P
  have hIQ : I ≤ Q := by
    exact (Ideal.homogeneousCore.gc 𝒜 (⟨I, hI⟩ : HomogeneousIdeal 𝒜) P).1 hIP
  have hPQ : P ≤ Q := hP.2 ⟨hQp, hIQ⟩ hQP
  have : P = Q := le_antisymm hPQ hQP
  rw [this]
  exact (P.homogeneousCore 𝒜).isHomogeneous

end

section

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

theorem iSupIndep_of_iSupIndep_map {R M M' ι : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup M'] [Module R M]
    [Module R M'] (f : M →ₗ[R] M') (inj : Function.Injective f) {m : ι → Submodule R M}
    (h : iSupIndep fun i => (m i).map f) : iSupIndep m := by
  intro i
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx1, hx2⟩
  have h1 : f x ∈ (m i).map f := Submodule.mem_map_of_mem hx1
  have h2 : f x ∈ ⨆ (j : ι) (_ : j ≠ i), (m j).map f := by
    simp_rw [← Submodule.map_iSup]
    exact Submodule.mem_map_of_mem hx2
  have h0 := (h i).le_bot ⟨h1, h2⟩
  rw [Submodule.mem_bot] at h0 ⊢
  exact inj (h0.trans (map_zero f).symm)

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem map_subalgebraPiece_le_piece (G : TorusGrading k K j) (A : Subalgebra k K) (l : Fin j → ℤ) :
    (subalgebraPiece G A l).map A.val.toLinearMap ≤ G.pc l := by
  rintro _ ⟨a, ha, rfl⟩
  exact ha

theorem isInternal_subalgebraPiece (G : TorusGrading k K j) (A : Subalgebra k K) (hA : G.IsHomogeneous A) :
    DirectSum.IsInternal (subalgebraPiece G A) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hinj : Function.Injective A.val.toLinearMap := Subtype.val_injective
  refine ⟨iSupIndep_of_iSupIndep_map _ hinj (G.indep.mono (map_subalgebraPiece_le_piece G A)), ?_⟩
  rw [eq_top_iff]
  intro a _
  have ha : (a : K) ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hA a.2
  have hmap : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤ (⨆ l, subalgebraPiece G A l).map A.val.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun l => ?_
    rintro y ⟨hy1, hy2⟩
    exact ⟨⟨y, hy2⟩, hy1, rfl⟩
  obtain ⟨b, hb, hba⟩ := hmap ha
  have : b = a := hinj hba
  rwa [← this]

@[instance_reducible]
noncomputable def subalgebraGradedAlgebra (G : TorusGrading k K j) (A : Subalgebra k K) (hA : G.IsHomogeneous A) : GradedAlgebra (subalgebraPiece G A) :=
  { (isInternal_subalgebraPiece G A hA).chooseDecomposition with
    one_mem := by
      show ((1 : A) : K) ∈ G.pc 0
      exact G.one
    mul_mem := by
      intro l l' a b ha hb
      show ((a * b : A) : K) ∈ G.pc (l + l')
      exact G.mul l l' a b ha hb }

end
end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
