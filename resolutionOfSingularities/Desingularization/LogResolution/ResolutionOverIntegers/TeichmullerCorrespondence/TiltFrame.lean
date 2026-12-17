import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace HomogeneousGenerators

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ}

theorem pow_mem_piece (G : TorusGrading Λ K n) {x : K} {l : Fin n → ℤ} (hx : x ∈ G.pc l) :
    ∀ a : ℕ, x ^ a ∈ G.pc (a • l)
  | 0 => by simpa using G.one
  | a + 1 => by rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ (pow_mem_piece G hx a) hx

theorem prod_mem_piece (G : TorusGrading Λ K n) {ι : Type*} (s : Finset ι) (x : ι → K) (l : ι → Fin n → ℤ)
    (hx : ∀ i ∈ s, x i ∈ G.pc (l i)) : ∏ i ∈ s, x i ∈ G.pc (∑ i ∈ s, l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (hx a (Finset.mem_insert_self a s))
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem isHomogeneous_of_generators_mem_piece (G : TorusGrading Λ K n) (A : Subalgebra Λ K) {σ : Type*} (ψ : MvPolynomial σ Λ →ₐ[Λ] A)
    (hs : Function.Surjective ψ) (w : σ → Fin n → ℤ) (hw : ∀ v, ((ψ (MvPolynomial.X v) : A) : K) ∈ G.pc (w v)) :
    G.IsHomogeneous A := by
  set T : Submodule Λ K := ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A with hT
  have hmulX : ∀ y ∈ T, ∀ v, y * ((ψ (MvPolynomial.X v) : A) : K) ∈ T := by
    intro y hy v
    refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule A)
      (motive := fun y => y * ((ψ (MvPolynomial.X v) : A) : K) ∈ T) hy ?_ ?_ ?_
    · intro l z hz
      apply Submodule.mem_iSup_of_mem (l + w v)
      refine ⟨G.mul _ _ _ _ hz.1 (hw v), ?_⟩
      exact A.mul_mem hz.2 (ψ (MvPolynomial.X v)).2
    · simp
    · intro a b ha hb; rw [add_mul]; exact T.add_mem ha hb
  suffices hall : ∀ P, ((ψ P : A) : K) ∈ T by
    intro x hx
    obtain ⟨P, hP⟩ := hs ⟨x, hx⟩
    have := hall P
    rw [hP] at this
    exact this
  intro P
  induction P using MvPolynomial.induction_on with
  | C a =>
    apply Submodule.mem_iSup_of_mem 0
    refine ⟨?_, (ψ (MvPolynomial.C a)).2⟩
    have : ((ψ (MvPolynomial.C a) : A) : K) = a • (1 : K) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; simp [Algebra.smul_def]
    rw [this]; exact (G.pc 0).smul_mem a G.one
  | add p q hp hq => rw [map_add, Subalgebra.coe_add]; exact T.add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, Subalgebra.coe_mul]; exact hmulX _ hp v

end HomogeneousGenerators

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
