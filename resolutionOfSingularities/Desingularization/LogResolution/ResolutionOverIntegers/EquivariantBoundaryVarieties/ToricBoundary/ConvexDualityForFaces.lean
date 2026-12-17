import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrimitiveFunctionals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityFacets
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

theorem convexDualityForFaces : ConvexDualityForFaces := by
  intro r Q U hT h0 hF a ha
  classical
  obtain ⟨hfg, hsat, hgp⟩ := hT
  obtain ⟨s, hs, -⟩ := hfg.exists_minimal_closure_eq
  have hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ)) := hs ▸ AddSubmonoid.subset_closure
  by_contra hno
  have hex : ∃ lam, IsSeparatingFunctional s U a lam := by
    by_contra hnl
    obtain ⟨d, hd, P, hP, N, hN, hw⟩ := exists_nsmul_add_mem_faceSubmonoid_of_nonneg Q U h0 hF s hsQ a (fun lam h1 h2 => by
      by_contra h; push Not at h; exact hnl ⟨lam, h1, h2, h⟩)
    apply hno
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hmem : (d' + 1) • (a + N) ∈ Q := by
      have : (d' + 1) • (a + N) = P + d' • N := by
        rw [← hw, smul_add, add_smul, one_smul, add_smul _ _ N, one_smul]; abel
      rw [this]; exact Q.add_mem hP (Q.nsmul_mem hN.1 d')
    exact ⟨a + N, hsat _ _ (by omega) hmem, N, hN.1, hN.2, by abel⟩
  let good := fun n => ∃ lam, IsSeparatingFunctional s U a lam ∧ n ≤ (vanishingGenerators s lam).card
  obtain ⟨lam₁, hlam₁⟩ := hex
  have hn₀ : good (Nat.findGreatest good s.card) :=
    Nat.findGreatest_spec (P := good) (m := 0) (Nat.zero_le _) ⟨lam₁, hlam₁, Nat.zero_le _⟩
  obtain ⟨lam, hgood, hcard⟩ := hn₀
  have hmax : ∀ lam', IsSeparatingFunctional s U a lam' → (vanishingGenerators s lam').card ≤ (vanishingGenerators s lam).card := by
    intro lam' h'
    have := Nat.le_findGreatest (P := good) (n := s.card) (m := (vanishingGenerators s lam').card)
      (Finset.card_filter_le _ _) ⟨lam', h', le_rfl⟩
    omega
  have hgen := span_castToRat_eq_top_of_closure_eq_top hs hgp
  have hspan : ∀ y, ratLinearExtension lam y = 0 → y ∈ Submodule.span ℚ (castToRat '' (vanishingGenerators s lam : Set (Fin r → ℤ))) := by
    intro y hy
    by_contra hyZ
    obtain ⟨lam', h', hlt⟩ := exists_isSeparatingFunctional_card_vanishingGenerators_lt hgen hgood hy hyZ
    have := hmax lam' h'
    omega
  have hQ0 : ∀ q ∈ Q, 0 ≤ lam q := by
    intro q hq
    rw [← hs] at hq
    induction hq using AddSubmonoid.closure_induction with
    | mem g hg => exact hgood.1 g hg
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; omega
  have hQU : ∀ q ∈ Q, q ∈ U → lam q = 0 := by
    intro q hq
    have hq' := hq
    rw [← hs] at hq'
    induction hq' using AddSubmonoid.closure_induction with
    | mem g hg => exact hgood.2.1 g hg
    | zero => intro _; simp
    | add x y hxc hyc hx hy =>
      intro hxy
      have hxQ : x ∈ Q := hs ▸ hxc
      have hyQ : y ∈ Q := hs ▸ hyc
      obtain ⟨hxU, hyU⟩ := (hF x hxQ y hyQ).1 hxy
      rw [map_add, hx hxQ hxU, hy hyQ hyU, add_zero]
  obtain ⟨g₀, hg₀s, hg₀⟩ : ∃ g ∈ s, 0 < lam g := by
    by_contra hall
    push Not at hall
    have h0Q : ∀ q ∈ Q, lam q = 0 := by
      intro q hq
      rw [← hs] at hq
      induction hq using AddSubmonoid.closure_induction with
      | mem g hg => have := hgood.1 g hg; have := hall g hg; omega
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    obtain ⟨c₁, hc₁, c₂, hc₂, hac⟩ := exists_eq_sub_of_closure_eq_top hgp a
    have := hgood.2.2
    rw [hac, map_sub, h0Q c₁ hc₁, h0Q c₂ hc₂] at this
    omega
  set Z := vanishingGenerators s lam
  have hZs : Z ⊆ s := Finset.filter_subset _ _
  have hZ0 : ∀ z ∈ Z, lam z = 0 := fun z hz => (Finset.mem_filter.1 hz).2
  have hw0 : lam (∑ z ∈ Z, z) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero hZ0
  have hwQ : (∑ z ∈ Z, z) ∈ Q := Q.sum_mem fun z hz => hsQ (hZs hz)
  have hshift := exists_add_nsmul_sum_mem_of_nonneg hsat hsQ hZs hZ0 hspan hg₀s hg₀
  obtain ⟨ψ, d, hd, hlamψ, xd, hxd⟩ := exists_eq_mul_primitive_of_exists_pos lam ⟨g₀, hg₀⟩
  have hψ0 : ∀ x, lam x = 0 → ψ x = 0 := fun x hx => by
    rw [hlamψ] at hx
    rcases mul_eq_zero.1 hx with h | h
    · omega
    · exact h
  have hfac : IsFacetFunctional (Q : Set (Fin r → ℤ)) ψ := by
    refine ⟨fun q hq => ?_, ?_, fun b hb => ?_⟩
    · have := hQ0 q hq; rw [hlamψ] at this
      exact nonneg_of_mul_nonneg_right (by linarith) hd
    · have hxd0 : 0 ≤ lam xd := by rw [hlamψ, hxd]; omega
      obtain ⟨N, hN⟩ := hshift xd hxd0
      refine ⟨xd + N • (∑ z ∈ Z, z), hN, ?_⟩
      rw [map_add, map_nsmul, hψ0 _ hw0, hxd]; simp
    · have hlb : lam b = 0 := by rw [hlamψ, hb, mul_zero]
      obtain ⟨N, hN⟩ := hshift b (by rw [hlb])
      refine ⟨b + N • (∑ z ∈ Z, z), hN, N • (∑ z ∈ Z, z), Q.nsmul_mem hwQ N, ?_, ?_, by abel⟩
      · rw [map_add, hb, map_nsmul, hψ0 _ hw0]; simp
      · rw [map_nsmul, hψ0 _ hw0]; simp
  have h1 := ha ψ hfac (fun u hu huU => hψ0 u (hQU u hu huU))
  have h2 := hgood.2.2
  rw [hlamψ] at h2
  nlinarith

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
