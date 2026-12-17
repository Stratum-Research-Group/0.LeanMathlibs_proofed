import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MatchedLogCoordinates
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K K₁ K₂ K₃ : Type u} [CommRing Λ] [Field K] [Field K₁] [Field K₂] [Field K₃] [Algebra Λ K] [Algebra Λ K₁]
  [Algebra Λ K₂] [Algebra Λ K₃] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K₂ K₃] [IsScalarTower Λ K K₁]
  [IsScalarTower Λ K₁ K₂] [IsScalarTower Λ K₂ K₃]
  {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {F₂ : EquivariantBoundaryVariety Λ K₂ (jj + r)} {F₃ : EquivariantBoundaryVariety Λ K₃ (jj + r)}
  {α : Fin r → ℕ} {X : Fin r → K₂} {ι : K →ₐ[Λ] K₃}
  {zc : BoundaryZariskiChart (k := Λ) (K := K) F.p (pullback F.X F.π) F.X}
  {zc₁ : BoundaryZariskiChart (k := Λ) (K := K₁) F₁.p (pullback F₁.X F₁.π) F₁.X}
  {zc₂ : BoundaryZariskiChart (k := Λ) (K := K₂) F₂.p (pullback F₂.X F₂.π) F₂.X}
  {zh : BoundaryZariskiChart (k := Λ) (K := K₃) F₃.p (pullback F₃.X F₃.π) F₃.X}
  {A₁ : Subalgebra Λ K₁} {a : K₁} {h : K} {e₁ e₂ : ℕ} {f : Fin (e₁ + e₂) → K₁} {h₂ : K₂} {e₃ e₄ : ℕ}
  {z : Fin (e₃ + e₄) → K₃} {I : Finset (Fin r)} {J₁ : Finset (Fin zc₁.n)} {μ₁ : {i // i ∈ I} ≃ {l // l ∈ J₁}}
  {lam : Fin r → K₂} {σ₁ : Fin zc₁.n ≃ Fin zc.n ⊕ Fin (e₁ + e₂)}
  {σ₂ : Fin zc₂.n ≃ Fin r ⊕ {l // l ∉ J₁} ⊕ {i // i ∈ I}} {σ₃ : Fin zh.n ≃ Fin zc₂.n ⊕ Fin (e₃ + e₄)}

theorem eq_zero_of_eval₂_eq_zero (hι : ∀ x : K, ι x = algebraMap K₂ K₃ (algebraMap K₁ K₂ (algebraMap K K₁ x)))
    (hfi : AlgebraicIndependent K f)
    (hind₂ : AlgebraicIndependent K₁ (fun i : Fin r => if i ∈ I then lam i else X i))
    (hzi : AlgebraicIndependent K₂ z) :
    ∀ P : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin (e₁ + e₂ + (e₃ + e₄))) K,
      MvPolynomial.eval₂ ι.toRingHom
        (Sum.elim (fun i => algebraMapFamily K₃ lam i.1) (Sum.elim (fun i => algebraMapFamily K₃ X i.1) (fiberCoords K₂ f z))) P = 0 → P = 0 := by
  classical
  letI i02 : Algebra K K₂ := ((algebraMap K₁ K₂).comp (algebraMap K K₁)).toAlgebra
  haveI t012 : IsScalarTower K K₁ K₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI i03 : Algebra K K₃ := ((algebraMap K₂ K₃).comp (algebraMap K K₂)).toAlgebra
  haveI t023 : IsScalarTower K K₂ K₃ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 := hfi.sumElim_comp (A := K₂) hind₂
  have h2 := h1.sumElim_comp (A := K₃) hzi
  let g : ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin (e₁ + e₂ + (e₃ + e₄))) → (Fin (e₃ + e₄) ⊕ (Fin r ⊕ Fin (e₁ + e₂))) :=
    Sum.elim (fun i => Sum.inr (Sum.inl i.1)) (Sum.elim (fun i => Sum.inr (Sum.inl i.1))
      (fun k => Sum.elim (fun k => Sum.inr (Sum.inr k)) Sum.inl (finSumFinEquiv.symm k)))
  have hg : Function.Injective g := by
    have hk : ∀ k k' : Fin (e₁ + e₂ + (e₃ + e₄)),
        Sum.elim (fun k => (Sum.inr (Sum.inr k) : Fin (e₃ + e₄) ⊕ (Fin r ⊕ Fin (e₁ + e₂)))) Sum.inl
          (finSumFinEquiv.symm k) = Sum.elim (fun k => Sum.inr (Sum.inr k)) Sum.inl (finSumFinEquiv.symm k') →
        k = k' := by
      intro k k' hkk
      apply finSumFinEquiv.symm.injective
      rcases hA : finSumFinEquiv.symm k with a | a <;> rcases hB : finSumFinEquiv.symm k' with b | b <;>
        rw [hA, hB] at hkk <;> simp at hkk <;> rw [hkk]
    rintro (⟨a, ha⟩ | ⟨a, ha⟩ | a) (⟨b, hb⟩ | ⟨b, hb⟩ | b) hab <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at hab
    · simp at hab; subst hab; rfl
    · simp at hab; subst hab; exact absurd ha hb
    · rcases hA : finSumFinEquiv.symm b with c | c <;> rw [hA] at hab <;> simp at hab
    · simp at hab; subst hab; exact absurd hb ha
    · simp at hab; subst hab; rfl
    · rcases hA : finSumFinEquiv.symm b with c | c <;> rw [hA] at hab <;> simp at hab
    · rcases hA : finSumFinEquiv.symm a with c | c <;> rw [hA] at hab <;> simp at hab
    · rcases hA : finSumFinEquiv.symm a with c | c <;> rw [hA] at hab <;> simp at hab
    · rw [hk a b hab]
  have h3 := h2.comp g hg
  have hfun : (Sum.elim z (algebraMap K₂ K₃ ∘ Sum.elim (fun i : Fin r => if i ∈ I then lam i else X i)
      (algebraMap K₁ K₂ ∘ f))) ∘ g =
      Sum.elim (fun i => algebraMapFamily K₃ lam i.1) (Sum.elim (fun i => algebraMapFamily K₃ X i.1) (fiberCoords K₂ f z)) := by
    funext x
    rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ | k
    · simp [g, algebraMapFamily, ha]
    · simp [g, algebraMapFamily, ha]
    · simp only [g, fiberCoords, Function.comp_apply, Sum.elim_inr]
      rcases finSumFinEquiv.symm k with c | c <;> simp
  rw [hfun] at h3
  intro P hP
  have halg : ι.toRingHom = algebraMap K K₃ := by
    ext x; simp [hι]; rfl
  rw [halg] at hP
  exact (injective_iff_map_eq_zero _).1 h3 P hP

noncomputable def matchedLogCoordsEquiv (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs) :
    {l // l ∈ matchedLogCoords J₁ σ₁} ≃ {l // l ∈ J₁} :=
  Equiv.ofBijective (fun l => ⟨σ₁.symm (Sum.inl l.1), (Finset.mem_filter.1 l.2).2⟩) (by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at hab
      exact Subtype.ext hab
    · rintro ⟨l₁, hl₁⟩
      obtain ⟨l', he, -⟩ := (hσ₁x _).1 (hJ₁ hl₁)
      have hs : σ₁.symm (Sum.inl l') = l₁ := by rw [← he, Equiv.symm_apply_apply]
      refine ⟨⟨l', Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hs]; exact hl₁⟩⟩, ?_⟩
      exact Subtype.ext hs)

theorem matchedLogCoordsEquiv_apply (hσ₁x : ∀ l, l ∈ zc₁.C.xs ↔ ∃ l', σ₁ l = Sum.inl l' ∧ l' ∈ zc.C.xs) (hJ₁ : J₁ ⊆ zc₁.C.xs)
    (l : {l // l ∈ matchedLogCoords J₁ σ₁}) : ((matchedLogCoordsEquiv hσ₁x hJ₁ l : {l // l ∈ J₁}) : Fin zc₁.n) = σ₁.symm (Sum.inl l.1) := rfl

theorem eq_of_mem_piece_of_ne_zero {j : ℕ} {L : Type u} [Field L] [Algebra Λ L] (G : TorusGrading Λ L j) {x : L} (hx : x ≠ 0)
    {l l' : Fin j → ℤ} (h : x ∈ G.pc l) (h' : x ∈ G.pc l') : l = l' := by
  by_contra hne
  exact hx ((Submodule.disjoint_def.1 (G.indep.pairwiseDisjoint hne)) x h h')

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
