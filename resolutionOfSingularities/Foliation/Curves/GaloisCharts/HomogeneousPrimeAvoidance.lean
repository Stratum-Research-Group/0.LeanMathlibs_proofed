import Mathlib

open AlgebraicGeometry

namespace Foliation.Curves.GaloisCharts

section Avoid

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem projSpec_exists_pos_not_mem (x : ProjectiveSpectrum 𝒜) :
    ∃ n, 0 < n ∧ ∃ g ∈ 𝒜 n, g ∉ x.asHomogeneousIdeal := by
  by_contra! H
  exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le _).2 fun i hi g hg => H i hi g hg)

theorem homogeneous_exists_mem_not_mem (P : HomogeneousIdeal 𝒜) (Q : Ideal A) (h : ¬ P.toIdeal ≤ Q) :
    ∃ n, ∃ a ∈ 𝒜 n, a ∈ P.toIdeal ∧ a ∉ Q := by
  classical
  by_contra! H
  apply h
  intro a ha
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  exact Q.sum_mem fun i _ =>
    H i _ (SetLike.coe_mem _) ((Ideal.IsHomogeneous.mem_iff 𝒜 P.isHomogeneous).1 ha i)

theorem projSpec_exists_homogeneous_avoid (s : Finset (ProjectiveSpectrum 𝒜)) :
    ∃ n, 0 < n ∧ ∃ f ∈ 𝒜 n, ∀ x ∈ s, f ∉ x.asHomogeneousIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, zero_mem _, by simp⟩
  | insert p s hps ih =>
    obtain ⟨d, hd, f, hf, hfs⟩ := ih
    by_cases hfp : f ∈ p.asHomogeneousIdeal.toIdeal
    swap
    · refine ⟨d, hd, f, hf, ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hfp
      · exact hfs x hx
    obtain ⟨e, he, g, hg, hgp⟩ := projSpec_exists_pos_not_mem 𝒜 p
    let t := s.filter (fun x => ¬ x.asHomogeneousIdeal.toIdeal ≤ p.asHomogeneousIdeal.toIdeal)
    have hch : ∀ y : t, ∃ m, ∃ a ∈ 𝒜 m, a ∈ (y : ProjectiveSpectrum 𝒜).asHomogeneousIdeal.toIdeal ∧
        a ∉ p.asHomogeneousIdeal.toIdeal := fun y =>
      homogeneous_exists_mem_not_mem 𝒜 _ _ (Finset.mem_filter.1 y.2).2
    choose m a ha hay hap using hch
    let H := ∏ y ∈ t.attach, a y
    let M := ∑ y ∈ t.attach, m y
    have hH : H ∈ 𝒜 M := SetLike.prod_mem_graded 𝒜 m a (fun y _ => ha y)
    have hHx : ∀ x (hx : x ∈ t), H ∈ x.asHomogeneousIdeal.toIdeal := fun x hx =>
      Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_attach _ ⟨x, hx⟩)) (hay ⟨x, hx⟩)
    have hHp : H ∉ p.asHomogeneousIdeal.toIdeal := by
      intro hmem
      obtain ⟨y, -, hy⟩ := (Ideal.IsPrime.prod_mem_iff (p := p.asHomogeneousIdeal.toIdeal)).1 hmem
      exact hap y hy
    have hHg : H * g ∉ p.asHomogeneousIdeal.toIdeal := by
      intro hmem
      rcases p.isPrime.mem_or_mem hmem with h1 | h1
      · exact hHp h1
      · exact hgp h1
    have h1 : f ^ (M + e) ∈ 𝒜 ((M + e) * d) := by
      have := SetLike.pow_mem_graded (M + e) hf
      rwa [smul_eq_mul] at this
    have h2 : (H * g) ^ d ∈ 𝒜 ((M + e) * d) := by
      have := SetLike.pow_mem_graded d (SetLike.mul_mem_graded hH hg)
      rwa [smul_eq_mul, mul_comm] at this
    have hFp : f ^ (M + e) + (H * g) ^ d ∉ p.asHomogeneousIdeal.toIdeal := by
      intro hF
      have h3 : (H * g) ^ d ∈ p.asHomogeneousIdeal.toIdeal := by
        have := sub_mem hF (Ideal.pow_mem_of_mem _ hfp (M + e) (by omega))
        simpa using this
      exact hHg (p.isPrime.mem_of_pow_mem d h3)
    refine ⟨(M + e) * d, Nat.mul_pos (by omega) hd, f ^ (M + e) + (H * g) ^ d, add_mem h1 h2, ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hFp
    · by_cases hxp : x.asHomogeneousIdeal.toIdeal ≤ p.asHomogeneousIdeal.toIdeal
      · exact fun hF => hFp (hxp hF)
      · have hxt : x ∈ t := Finset.mem_filter.2 ⟨hx, hxp⟩
        intro hF'
        have hF : f ^ (M + e) + (H * g) ^ d ∈ x.asHomogeneousIdeal.toIdeal := hF'
        have h4 : (H * g) ^ d ∈ x.asHomogeneousIdeal.toIdeal :=
          Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right g _ (hHx x hxt)) d hd
        have h5 : f ^ (M + e) ∈ x.asHomogeneousIdeal.toIdeal := by
          have := sub_mem hF h4
          simpa using this
        exact hfs x hx (x.isPrime.mem_of_pow_mem _ h5)

end Avoid

end Foliation.Curves.GaloisCharts
