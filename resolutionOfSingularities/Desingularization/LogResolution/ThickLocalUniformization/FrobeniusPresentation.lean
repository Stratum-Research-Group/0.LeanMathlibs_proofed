import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox

theorem exists_generators_frobenius_presentation (p : ℕ) [hp : Fact p.Prime] (κ K : Type u) [Field κ] [CharP κ p] [Field K] [Algebra κ K] [CharP K p]
    [hE : Algebra.EssFiniteType κ K] (hκ : IsFrobeniusFinite p κ) {D : ℕ} (t : Fin D → K) (ht : IsPBasis p t) :
    ∃ (s : Finset κ) (f : κ → κ → κ) (M : ℕ) (h : Fin M → K) (σ : κ → Fin M)
      (P : Fin M → (Fin D → Fin p) → MvPolynomial (Fin M) κ),
      (∀ c, c = ∑ u ∈ s, f c u ^ p * u) ∧ (∀ u ∈ s, h (σ u) = algebraMap κ K u) ∧
      (∀ i, h i = ∑ I, pMonomial p t I * MvPolynomial.aeval h (P i I) ^ p) ∧
      ∀ x : K, ∃ a ∈ Algebra.adjoin κ (Set.range h), ∃ b ∈ Algebra.adjoin κ (Set.range h), b ≠ 0 ∧ x * b = a := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite hκ
  choose f hf using hs
  obtain ⟨g0, hg0⟩ := (Algebra.essFiniteType_iff κ K).1 hE
  let G0 : Finset K := g0 ∪ s.image (algebraMap κ K) ∪ Finset.univ.image t
  let generatedAlgebra := Algebra.adjoin κ (G0 : Set K)
  have hle : Algebra.adjoin κ (g0 : Set K) ≤ generatedAlgebra := Algebra.adjoin_mono fun x hx => by
    simp only [G0, Finset.coe_union, Set.mem_union]; exact Or.inl (Or.inl hx)
  have hfr : ∀ x : K, ∃ b ∈ generatedAlgebra, b ≠ 0 ∧ x * b ∈ generatedAlgebra := fun x => by
    obtain ⟨b, hb, hu, hx⟩ := hg0 x
    exact ⟨b, hle hb, hu.ne_zero, hle hx⟩
  choose d hdA hd0 hdx using hfr
  choose a ha _ using ht
  let T : Finset (K × (Fin D → Fin p)) := G0 ×ˢ Finset.univ
  let j : K := ∏ z ∈ T, d (a z.1 z.2)
  have hj0 : j ≠ 0 := Finset.prod_ne_zero_iff.2 fun z _ => hd0 _
  have hjA : j ∈ generatedAlgebra := Subalgebra.prod_mem _ fun z _ => hdA _
  let H : Finset K := insert j⁻¹ G0
  let B := Algebra.adjoin κ (H : Set K)
  have hAB : generatedAlgebra ≤ B := Algebra.adjoin_mono (by simp only [H, Finset.coe_insert]; exact Set.subset_insert _ _)
  have hjB : j⁻¹ ∈ B := Algebra.subset_adjoin (by simp [H])
  have htB : ∀ i, t i ∈ B := fun i => hAB (Algebra.subset_adjoin (by simp [G0]))
  have hG : ∀ g ∈ G0, HasPBasisComponentsIn p t B g := by
    intro g hg
    refine ⟨a g, fun I => ?_, ha g⟩
    have hz : (g, I) ∈ T := by simp [T, hg]
    have h1 : a g I * j ∈ generatedAlgebra := by
      rw [show j = d (a g I) * ∏ z ∈ T.erase (g, I), d (a z.1 z.2) from
        (Finset.mul_prod_erase T (fun z => d (a z.1 z.2)) hz).symm, ← mul_assoc]
      exact generatedAlgebra.mul_mem (hdx _) (Subalgebra.prod_mem _ fun z _ => hdA _)
    have : a g I = a g I * j * j⁻¹ := by field_simp
    rw [this]; exact B.mul_mem (hAB h1) hjB
  have hA : ∀ x ∈ generatedAlgebra, HasPBasisComponentsIn p t B x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hG x hx
    | algebraMap c =>
      rw [hf c, map_sum]
      refine hasPBasisComponentsIn_sum t B _ _ fun u hu => ?_
      rw [map_mul, map_pow, mul_comm]
      exact hasPBasisComponentsIn_mul_pow t B (hG _ (by simp only [G0, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨u, hu, rfl⟩)))
        (B.algebraMap_mem _)
    | add x y _ _ hx hy => exact hasPBasisComponentsIn_add t B hx hy
    | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul t B htB hx hy
  have hH : ∀ g ∈ H, HasPBasisComponentsIn p t B g := by
    intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hg
    · have : j⁻¹ = j ^ (p - 1) * j⁻¹ ^ p := by
        obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
        rw [inv_pow, hm, Nat.add_sub_cancel, pow_succ]; field_simp
      rw [this]
      exact hasPBasisComponentsIn_mul_pow t B (hA _ (generatedAlgebra.pow_mem hjA _)) hjB
    · exact hG g hg
  let h : Fin H.card → K := fun i => (H.equivFin.symm i : K)
  have hr : Set.range h = (H : Set K) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (H.equivFin.symm i).2
    · intro hx; exact ⟨H.equivFin ⟨x, hx⟩, by simp [h]⟩
  have hσ : ∀ u : κ, ∃ i : Fin H.card, u ∈ s → h i = algebraMap κ K u := by
    intro u
    by_cases hu : u ∈ s
    · have : algebraMap κ K u ∈ Set.range h := by
        rw [hr]
        exact Finset.mem_insert_of_mem (by simp only [G0, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨u, hu, rfl⟩))
      obtain ⟨i, hi⟩ := this
      exact ⟨i, fun _ => hi⟩
    · exact ⟨H.equivFin ⟨j⁻¹, Finset.mem_insert_self _ _⟩, fun h' => absurd h' hu⟩
  choose σ hσ using hσ
  have hP : ∀ i, ∃ P : (Fin D → Fin p) → MvPolynomial (Fin H.card) κ,
      h i = ∑ I, pMonomial p t I * MvPolynomial.aeval h (P I) ^ p := by
    intro i
    obtain ⟨b, hb, e⟩ := hH (h i) (H.equivFin.symm i).2
    have hb' : ∀ I, ∃ P : MvPolynomial (Fin H.card) κ, MvPolynomial.aeval h P = b I := fun I => by
      have := hb I
      change b I ∈ Algebra.adjoin κ (H : Set K) at this
      rw [← hr, Algebra.adjoin_range_eq_range_aeval] at this
      exact this
    choose P hP using hb'
    exact ⟨P, by simpa only [hP] using e⟩
  choose P hP using hP
  refine ⟨s, f, H.card, h, σ, P, hf, hσ, hP, fun x => ?_⟩
  rw [hr]
  exact ⟨_, hAB (hdx x), _, hAB (hdA x), hd0 x, rfl⟩

end Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox
