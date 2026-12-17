import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {R : Type u} [CommRing R]

theorem isPIndependent_of_isPBasis {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R} (h : IsPBasis p t) :
    IsPIndependent p t := by
  intro a ha
  obtain ⟨a0, -, hu⟩ := h 0
  have h1 := hu a ha.symm
  have h2 := hu 0 (by simp [zero_pow hp.out.ne_zero])
  intro I
  rw [h1, ← h2]; rfl

theorem isPBasis_of_forall_eq_sum_of_isPIndependent [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → R}
    (hs : ∀ f : R, ∃ a : (ι → Fin p) → R, f = ∑ I, pMonomial p t I * a I ^ p) (hi : IsPIndependent p t) :
    IsPBasis p t := by
  intro f
  obtain ⟨a, ha⟩ := hs f
  refine ⟨a, ha, fun b hb => ?_⟩
  funext I
  have h0 : ∑ J, pMonomial p t J * (b J - a J) ^ p = 0 := by
    simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← ha, sub_self]
  exact sub_eq_zero.mp (hi (fun J => b J - a J) h0 I)

end

theorem isPBasis_comp_equiv_symm {R : Type u} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {t : ι → R} (ht : IsPBasis p t) : IsPBasis p (t ∘ e.symm) := by
  let E : (ι → Fin p) ≃ (κ → Fin p) := e.arrowCongr (Equiv.refl _)
  have hE : ∀ I, pMonomial p (t ∘ e.symm) (E I) = pMonomial p t I := by
    intro I
    simp only [pMonomial, E, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  have hS : ∀ b : (κ → Fin p) → R, ∑ J, pMonomial p (t ∘ e.symm) J * b J ^ p = ∑ I, pMonomial p t I * b (E I) ^ p := by
    intro b
    rw [← E.sum_comp]; simp_rw [hE]
  intro f
  obtain ⟨a, ha, hu⟩ := ht f
  refine ⟨fun J => a (E.symm J), ?_, fun b hb => ?_⟩
  · beta_reduce; rw [hS]; simpa using ha
  · beta_reduce at hb; rw [hS] at hb
    have := hu _ hb
    funext J
    rw [← this]; simp

theorem hasPDegreeOfUniqueComponents : HasPDegreeOfUniqueComponents.{u} p := by
  intro k Ω _ _ _ _ K ι _ _ t htK hu
  let tK : ι → K := fun j => ⟨t j, htK j⟩
  have hmon : ∀ I, ((pMonomial p tK I : K) : Ω) = pMonomial p t I := by
    intro I; simp [pMonomial, tK]
  have hsum : ∀ b : (ι → Fin p) → K, ((∑ I, pMonomial p tK I * b I ^ p : K) : Ω) = ∑ I, pMonomial p t I * (b I : Ω) ^ p := by
    intro b; simp [hmon]
  have hb : IsPBasis p tK := by
    intro f
    obtain ⟨a, ⟨haK, ha⟩, hau⟩ := hu f f.2
    refine ⟨fun I => ⟨a I, haK I⟩, ?_, fun b hb' => ?_⟩
    · apply Subtype.ext; rw [hsum]; exact ha
    · have : (fun I => (b I : Ω)) = a := hau _ ⟨fun I => (b I).2, by rw [← hsum, ← hb']⟩
      funext I; apply Subtype.ext; exact congrFun this I
  exact ⟨_, isPBasis_comp_equiv_symm p (Fintype.equivFin ι) hb⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
