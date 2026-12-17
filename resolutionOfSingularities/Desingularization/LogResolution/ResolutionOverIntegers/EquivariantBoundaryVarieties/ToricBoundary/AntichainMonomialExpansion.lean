import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialIdealExpansion
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {p : k} {S : Type u}
  [CommRing S] [Algebra (AddMonoidAlgebra k Q) S] {z : Ideal S} [z.IsPrime] {FF : S}

theorem isFaceSaturatedIdeal_sInter {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {F : Set (Fin r → ℤ)}
    (c : Set (Set (Fin r → ℤ))) (hc : ∀ E ∈ c, IsFaceSaturatedIdeal Q F E) (hne : c.Nonempty) :
    IsFaceSaturatedIdeal Q F (⋂₀ c) := by
  obtain ⟨E0, hE0⟩ := hne
  refine ⟨⟨fun x hx => (hc E0 hE0).1.1 (Set.mem_sInter.mp hx E0 hE0), ?_⟩, ?_⟩
  · intro a ha b hb
    exact Set.mem_sInter.mpr (fun E hE => (hc E hE).1.2 a (Set.mem_sInter.mp ha E hE) b hb)
  · intro x hx f hf hxf
    exact Set.mem_sInter.mpr (fun E hE => (hc E hE).2 x hx f hf (Set.mem_sInter.mp hxf E hE))

theorem exists_minimal_isFaceSaturatedIdeal_mem_monomialIdeal (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (f : LocalizationQuotient z FF) :
    ∃ E, Minimal (· ∈ {E | IsFaceSaturatedIdeal Q (unitFace k Q S z) E ∧ f ∈ monomialIdeal k Q (LocalizationQuotient z FF) E}) E := by
  have hQ : (Q : Set (Fin r → ℤ)) ∈ {E | IsFaceSaturatedIdeal Q (unitFace k Q S z) E ∧ f ∈ monomialIdeal k Q (LocalizationQuotient z FF) E} := by
    refine ⟨⟨⟨subset_refl _, fun a ha b hb => Q.add_mem ha hb⟩, fun x hx _ _ _ => hx⟩, ?_⟩
    have h1 : (1 : LocalizationQuotient z FF) ∈ monomialIdeal k Q (LocalizationQuotient z FF) Q := by
      rw [← monomial_zero (k := k) (Q := Q) (LocalizationQuotient z FF)]; exact monomial_mem_monomialIdeal _ 0 Q.zero_mem
    rw [(Ideal.eq_top_iff_one _).mpr h1]; exact Submodule.mem_top
  obtain ⟨E, -, hE⟩ := zorn_superset_nonempty
    {E | IsFaceSaturatedIdeal Q (unitFace k Q S z) E ∧ f ∈ monomialIdeal k Q (LocalizationQuotient z FF) E} (fun c hc hch hne =>
    ⟨⋂₀ c, ⟨isFaceSaturatedIdeal_sInter c (fun E hE => (hc hE).1) hne, mem_monomialIdeal_sInter_of_isChain hyp f c (fun E hE => hc hE) hch hne⟩,
      fun s hs => Set.sInter_subset_of_mem hs⟩) _ hQ
  exact ⟨E, hE⟩

theorem exists_isAntichainModFace_monomial_expansion (hyp : FlatToricBoundaryHypotheses k Q p S z FF) (f : LocalizationQuotient z FF) :
    ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LocalizationQuotient z FF),
      (↑s ⊆ (Q : Set (Fin r → ℤ))) ∧ IsAntichainModFace Q (unitFace k Q S z) s ∧
      (∀ q ∈ s, h q ∉ monomialIdeal k Q (LocalizationQuotient z FF) (nonUnitExponents k Q S z)) ∧ f = ∑ q ∈ s, monomialOrZero k Q (LocalizationQuotient z FF) q * h q := by
  classical
  have hF := isFaceOfSaturated_unitFace hyp
  set F := unitFace k Q S z with hFdef
  obtain ⟨E, hmin⟩ := exists_minimal_isFaceSaturatedIdeal_mem_monomialIdeal hyp f
  obtain ⟨⟨hEi, hEs⟩, hfE⟩ := hmin.1
  obtain ⟨h0, hs0, hf0⟩ := exists_finsupp_sum_eq_of_mem_monomialIdeal (LocalizationQuotient z FF) hfE
  obtain ⟨T, hT, hanti, h', hsum⟩ := exists_isAntichainModFace_sum_monomialOrZero_eq hyp _ h0.support rfl (fun q hq => hEi.1 (hs0 hq)) h0
  have hTE : ∀ q ∈ T, q ∈ E := fun q hq => hs0 (hT hq)
  have hTQ : ∀ q ∈ T, q ∈ Q := fun q hq => hEi.1 (hTE q hq)
  have hfT : f = ∑ q ∈ T, monomialOrZero k Q (LocalizationQuotient z FF) q * h' q := hf0.trans hsum
  refine ⟨T, h', fun q hq => hTQ q hq, hanti, ?_, hfT⟩
  intro q0 hq0 haa
  let E' : Set (Fin r → ℤ) := {x | x ∈ Q ∧ ((∃ t ∈ T, t ≠ q0 ∧ ∃ b ∈ Q, ∃ g ∈ F, t + b = x + g) ∨
      (∃ n ∈ nonUnitExponents k Q S z, ∃ b ∈ Q, ∃ g ∈ F, q0 + n + b = x + g))}
  have hE'sat : IsFaceSaturatedIdeal Q F E' := by
    refine ⟨⟨fun x hx => hx.1, ?_⟩, ?_⟩
    · rintro x ⟨hxQ, hx⟩ b' hb'
      refine ⟨Q.add_mem hxQ hb', ?_⟩
      rcases hx with ⟨t, ht, htn, b, hb, g, hg, he⟩ | ⟨n, hn, b, hb, g, hg, he⟩
      · exact Or.inl ⟨t, ht, htn, b + b', Q.add_mem hb hb', g, hg, by rw [← add_assoc, he]; abel⟩
      · exact Or.inr ⟨n, hn, b + b', Q.add_mem hb hb', g, hg, by rw [← add_assoc, he]; abel⟩
    · rintro x hxQ g' hg' ⟨-, hx⟩
      refine ⟨hxQ, ?_⟩
      rcases hx with ⟨t, ht, htn, b, hb, g, hg, he⟩ | ⟨n, hn, b, hb, g, hg, he⟩
      · exact Or.inl ⟨t, ht, htn, b, hb, g' + g, hF.add _ hg' _ hg, by rw [he]; abel⟩
      · exact Or.inr ⟨n, hn, b, hb, g' + g, hF.add _ hg' _ hg, by rw [he]; abel⟩
  have hfE' : f ∈ monomialIdeal k Q (LocalizationQuotient z FF) E' := by
    rw [hfT]
    refine Ideal.sum_mem _ (fun t ht => ?_)
    by_cases htq : t = q0
    · subst htq
      refine Submodule.span_induction (p := fun y _ => monomialOrZero k Q (LocalizationQuotient z FF) t * y ∈ monomialIdeal k Q (LocalizationQuotient z FF) E')
        ?_ ?_ ?_ ?_ haa
      · rintro _ ⟨n, hn, rfl⟩
        have hnQ : (n : Fin r → ℤ) ∈ Q := n.2
        rw [← monomialOrZero_eq_monomial_of_mem _ hnQ, ← monomialOrZero_add _ (hTQ t ht) hnQ, monomialOrZero_eq_monomial_of_mem _ (Q.add_mem (hTQ t ht) hnQ)]
        exact monomial_mem_monomialIdeal _ _ ⟨Q.add_mem (hTQ t ht) hnQ,
          Or.inr ⟨n, hn, 0, Q.zero_mem, 0, hF.zero, by simp⟩⟩
      · rw [mul_zero]; exact zero_mem _
      · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
      · intro a x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx
    · apply Ideal.mul_mem_right
      rw [monomialOrZero_eq_monomial_of_mem _ (hTQ t ht)]
      exact monomial_mem_monomialIdeal _ _ ⟨hTQ t ht, Or.inl ⟨t, ht, htq, 0, Q.zero_mem, 0, hF.zero, rfl⟩⟩
  have hE'E : E' ⊆ E := by
    rintro x ⟨hxQ, hx⟩
    rcases hx with ⟨t, ht, -, b, hb, g, hg, he⟩ | ⟨n, hn, b, hb, g, hg, he⟩
    · exact hEs x hxQ g hg (he ▸ hEi.2 t (hTE t ht) b hb)
    · exact hEs x hxQ g hg (he ▸ hEi.2 _ (hEi.2 q0 (hTE q0 hq0) n hn.1) b hb)
  have hq0E' : q0 ∈ E' := hmin.2 ⟨hE'sat, hfE'⟩ hE'E (hTE q0 hq0)
  obtain ⟨-, hx⟩ := hq0E'
  rcases hx with ⟨t, ht, htn, b, hb, g, hg, he⟩ | ⟨n, hn, b, hb, g, hg, he⟩
  · exact htn (hanti t ht q0 hq0 ⟨b, hb, g, hg, he.symm⟩)
  · have hnb : n + b = g := by
      have : q0 + (n + b) = q0 + g := by rw [← add_assoc]; exact he
      exact add_left_cancel this
    exact hn.2 (hF.face n hn.1 b hb (hnb ▸ hg))

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
