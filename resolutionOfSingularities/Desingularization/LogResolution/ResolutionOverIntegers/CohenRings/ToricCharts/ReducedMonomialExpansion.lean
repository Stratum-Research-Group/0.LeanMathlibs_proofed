import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialExpansionAtBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

namespace MonomialIdealExpansion

variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

theorem monomial_mul_mem_monomialIdeal (T : Type u) [CommRing T] [Algebra (AddMonoidAlgebra ULiftInt.{u} Q) T] (q : Q) (E1 E2 : Set (Fin r → ℤ))
    (h : ∀ b : Q, (b : Fin r → ℤ) ∈ E1 → (q : Fin r → ℤ) + b ∈ E2) (x : T) (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q T E1) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q T q * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q T E2 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b, hb, rfl⟩
    have e1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q T q * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q T b = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q T (q + b) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
    rw [e1]
    exact Ideal.subset_span ⟨q + b, h b hb, rfl⟩
  · rw [mul_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
  · intro a x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx

theorem isAntichainModFace_mono {F : Set (Fin r → ℤ)} {s s' : Finset (Fin r → ℤ)} (hs : s' ⊆ s) (h : IsAntichainModFace Q F s) : IsAntichainModFace Q F s' :=
  fun q hq q' hq' hx => h q (hs hq) q' (hs hq') hx

section
variable {pz : ULiftInt.{u}} {S : Type u} [CommRing S] [Algebra (AddMonoidAlgebra ULiftInt.{u} Q) S] {z : Ideal S} [z.IsPrime]
  {FF : S}

theorem mem_monomialIdeal_of_sum_eq_zero (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) (s : Finset (Fin r → ℤ)) (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ)))
    (hanti : IsAntichainModFace Q (unitFace ULiftInt.{u} Q S z) s) (d : (Fin r → ℤ) → LocalizationQuotient z FF)
    (h0 : ∑ q ∈ s, monomialOrZero ULiftInt.{u} Q (LocalizationQuotient z FF) q * d q = 0) :
    ∀ q ∈ s, d q ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) (nonUnitExponents ULiftInt.{u} Q S z) := by
  classical
  have hA := quotientMonomialIdealProperties ULiftInt.{u} Q pz S z FF H
  by_contra hne
  push_neg at hne
  obtain ⟨q0, hq0, hd0⟩ := hne
  set N := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) (nonUnitExponents ULiftInt.{u} Q S z)
  let E : Set (Fin r → ℤ) := {x | ∃ q ∈ s, d q ∈ N ∧ ∃ b ∈ nonUnitExponents ULiftInt.{u} Q S z, ∃ c ∈ Q, x = q + b + c}
  have hE : IsMonoidIdeal Q E := by
    refine ⟨?_, ?_⟩
    · rintro x ⟨q, hq, -, b, hb, c, hc, rfl⟩
      exact Q.add_mem (Q.add_mem (hsQ hq) hb.1) hc
    · rintro x ⟨q, hq, hdq, b, hb, c, hc, rfl⟩ b' hb'
      exact ⟨q, hq, hdq, b, hb, c + b', Q.add_mem hc hb', by rw [add_assoc]⟩
  have hs' : s.filter (fun q => d q ∉ N) ⊆ s := Finset.filter_subset _ _
  have hsum : ∑ q ∈ s.filter (fun q => d q ∉ N), monomialOrZero ULiftInt.{u} Q (LocalizationQuotient z FF) q * d q ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) E := by
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun q => d q ∉ N)
      (fun q => monomialOrZero ULiftInt.{u} Q (LocalizationQuotient z FF) q * d q)
    rw [h0] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit]
    refine neg_mem (Ideal.sum_mem _ fun q hq => ?_)
    obtain ⟨hqs, hdq⟩ := Finset.mem_filter.1 hq
    have hdq' : d q ∈ N := not_not.1 hdq
    rw [monomialOrZero_of_mem q (hsQ hqs)]
    refine monomial_mul_mem_monomialIdeal (LocalizationQuotient z FF) ⟨q, hsQ hqs⟩ _ E (fun b hb => ⟨q, hqs, hdq', b, hb, 0, Q.zero_mem, by rw [add_zero]⟩) _ hdq'
  have hall := (hA.2.2.2 E hE (s.filter (fun q => d q ∉ N)) d (fun x hx => hsQ (hs' hx)) (isAntichainModFace_mono hs' hanti)
    (fun q hq => (Finset.mem_filter.1 hq).2)).1 hsum
  have hq0' : q0 ∈ s.filter (fun q => d q ∉ N) := Finset.mem_filter.2 ⟨hq0, hd0⟩
  have hc0 := hall q0 hq0'
  rw [monomialOrZero_of_mem q0 (hsQ hq0), hA.2.1 E hE ⟨q0, hsQ hq0⟩] at hc0
  obtain ⟨f, hf, q, hq, hdq, b, hb, c, hc, hx⟩ := hc0
  have hqq : q = q0 := hanti q hq q0 hq0 ⟨b + c, Q.add_mem hb.1 hc, f, hf, hx.trans (add_assoc q b c)⟩
  rw [hqq] at hdq
  exact hd0 hdq

variable (H : FlatToricBoundaryHypotheses ULiftInt.{u} Q pz S z FF) {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R : Subalgebra Λ K)
  [IsLocalRing R] (e : Fin r → Kˣ) (φ : R →+* LocalizationQuotient z FF) [IsLocalHom φ] (hf : φ.Flat) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R)
  (hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) q)

include H hf hchi in
theorem exists_reducedExpansion_at_boundary : ∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧
    f = ∑ q ∈ s, unitMonomial e q * h q := by
  classical
  intro f hfR hf0
  have := isLocalRing_localizationQuotient H
  have hA := quotientMonomialIdealProperties ULiftInt.{u} Q pz S z FF H
  have hB := quotientIsDomainWithMonomialValuations ULiftInt.{u} Q pz S z FF H
  have hφ0 : φ ⟨f, hfR⟩ ≠ 0 := fun h0 =>
    hf0 (congrArg Subtype.val (injective_of_flat φ hf (h0.trans (map_zero φ).symm)))
  obtain ⟨s, h', hsQ, hanti, hnm, hexp⟩ := hB.2.1 _ hφ0
  let v : s → R := fun q => ⟨unitMonomial e q, hQR q (hsQ q.2)⟩
  have hmem : (⟨f, hfR⟩ : R) ∈ Ideal.span (Set.range v) := by
    apply mem_of_map_mem_map_of_flat φ hf
    rw [Ideal.map_span, hexp]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
    refine ⟨v ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, ?_⟩
    rw [monomialOrZero_of_mem q (hsQ hq)]
    exact hchi ⟨q, hsQ hq⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  let g : (Fin r → ℤ) → K := fun q => if hq : q ∈ s then (c ⟨q, hq⟩ : K) else 0
  have hg : ∀ q (hq : q ∈ s), g q = (c ⟨q, hq⟩ : K) := fun q hq => dif_pos hq
  have hgR : ∀ q ∈ s, g q ∈ R := fun q hq => by rw [hg q hq]; exact (c _).2
  have hfsum : f = ∑ q ∈ s, unitMonomial e q * g q := by
    calc f = ((⟨f, hfR⟩ : R) : K) := rfl
      _ = ((∑ i, c i * v i : R) : K) := by rw [hc]
      _ = ∑ q ∈ s, unitMonomial e q * g q := by
        rw [AddSubmonoidClass.coe_finsetSum, ← Finset.sum_coe_sort s (fun q => unitMonomial e q * g q)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hg i i.2, mul_comm]
        rfl
  obtain ⟨y, hy, hφy⟩ := exists_expansion_map_eq_sum R e φ hQR hchi s g hsQ hgR
  have hyf : y = ⟨f, hfR⟩ := Subtype.ext (hy.trans hfsum.symm)
  have h0 : ∑ q ∈ s, monomialOrZero ULiftInt.{u} Q (LocalizationQuotient z FF) q * (coeffPushforward R φ g q - h' q) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← hφy, hyf, ← hexp, sub_self]
  have hd := mem_monomialIdeal_of_sum_eq_zero H s hsQ hanti _ h0
  refine ⟨s, g, ⟨hsQ, ?_, fun q hq => ⟨hgR q hq, ?_⟩⟩, hfsum⟩
  · intro q hq q' hq' hrat
    let E1 : Set (Fin r → ℤ) := {x | ∃ b ∈ Q, x = q + b}
    have hE1 : IsMonoidIdeal Q E1 := by
      refine ⟨?_, ?_⟩
      · rintro x ⟨b, hb, rfl⟩; exact Q.add_mem (hsQ hq) hb
      · rintro x ⟨b, hb, rfl⟩ b' hb'; exact ⟨b + b', Q.add_mem hb hb', by rw [add_assoc]⟩
    have hsplit : (⟨unitMonomial e q', hQR q' (hsQ hq')⟩ : R) = ⟨_, hrat⟩ * ⟨unitMonomial e q, hQR q (hsQ hq)⟩ :=
      Subtype.ext (show unitMonomial e q' = unitMonomial e q' / unitMonomial e q * unitMonomial e q by
        rw [div_mul_cancel₀ _ (unitMonomial_ne_zero e q)])
    have hin : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z FF) ⟨q', hsQ hq'⟩ ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{u} Q (LocalizationQuotient z FF) E1 := by
      rw [← hchi ⟨q', hsQ hq'⟩]
      erw [hsplit]
      rw [map_mul, hchi ⟨q, hsQ hq⟩]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨q, hsQ hq⟩, ⟨0, Q.zero_mem, (add_zero q).symm⟩, rfl⟩)
    obtain ⟨f', hf', b, hb, hx⟩ := (hA.2.1 E1 hE1 ⟨q', hsQ hq'⟩).1 hin
    exact hanti q hq q' hq' ⟨b, hb, f', hf', hx⟩
  · intro hmax
    have h1 := (mem_nonunitMonomialIdeal_iff_map_mem H R e φ hf hQR hchi ⟨g q, hgR q hq⟩).1 hmax
    rw [← coeffPushforward_of_mem R φ g q (hgR q hq)] at h1
    apply hnm q hq
    have h2 := sub_mem h1 (hd q hq)
    rwa [sub_sub_cancel] at h2

end
end MonomialIdealExpansion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
