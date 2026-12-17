import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SimpleEtaleTransfer
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SimpleEtaleTransferSupplement
open Polynomial

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.exists_finite_subalgebra_of_unique_prime_over {O B : Type u} [CommRing O] [CommRing B] [Algebra O B] [Algebra.FiniteType O B]
    (q : Ideal B) [q.IsPrime]
    (huniq : ∀ q' : Ideal B, q'.IsPrime → q'.comap (algebraMap O B) = q.comap (algebraMap O B) → q' = q) :
    ∃ S' : Subalgebra O B, Module.Finite O S' ∧ ∃ r ∈ S', r ∉ q ∧ ∀ b : B, ∃ n : ℕ, r ^ n * b ∈ S' := by
  have hQF : Algebra.QuasiFiniteAt O q := by
    refine Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (q := ⟨q, inferInstance⟩) ?_
    convert isOpen_univ
    ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
    apply Subtype.ext
    apply PrimeSpectrum.ext
    exact huniq _ x.2 (congrArg PrimeSpectrum.asIdeal hx)
  obtain ⟨S', hfg, r, hr, hbij⟩ :=
    (Algebra.ZariskisMainProperty.of_finiteType (R := O) q).exists_fg_and_exists_notMem_and_awayMap_bijective
  refine ⟨S', ⟨(Submodule.fg_top _).mpr hfg⟩, r.1, r.2, hr, fun b => ?_⟩
  obtain ⟨c, m, hc⟩ := Localization.awayMap_surjective_iff.mp hbij.2 b
  refine ⟨m, ?_⟩
  have : (c : B) = (r : B) ^ m * b := hc
  rw [← this]
  exact c.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.mem_of_monic_eval₂_eq_zero {O C : Type u} [CommRing O] [Field C] (VC : ValuationSubring C) (g : O →+* C)
    (hg : ∀ x, g x ∈ VC) (p : O[X]) (hp : p.Monic) (y : C) (hy : p.eval₂ g y = 0) : y ∈ VC := by
  let φ : O →+* VC := g.codRestrict VC hg
  have hint : IsIntegral VC y := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map]
    have heq : (algebraMap VC C).comp φ = g := by ext x; rfl
    rw [heq]
    exact hy
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact z.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.mem_valuationSubring_and_valuation_lt_one_of_pow_mul_mem {O B C : Type u} [CommRing O] [CommRing B] [Algebra O B] [Field C]
    (VC : ValuationSubring C) (ψ : B →+* C) (S' : Subalgebra O B) (q : Ideal B)
    (hmax : (q.comap S'.val.toRingHom).IsMaximal)
    (hS : ∀ s ∈ S', ψ s ∈ VC) (hq : ∀ s ∈ S', s ∈ q → VC.valuation (ψ s) < 1)
    (r : B) (hrS : r ∈ S') (hrq : r ∉ q) (hrb : ∀ b : B, ∃ n : ℕ, r ^ n * b ∈ S') :
    (∀ b : B, ψ b ∈ VC) ∧ (∀ b ∈ q, VC.valuation (ψ b) < 1) := by
  have hr1 : VC.valuation (ψ r) = 1 := by
    refine le_antisymm ((VC.valuation_le_one_iff _).mpr (hS r hrS)) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv (x := (⟨r, hrS⟩ : S')) (by simpa using hrq)
    have h1 : ψ y.1 * ψ r + ψ i.1 = 1 := by
      have := congrArg (fun z : S' => ψ z.1) hyi
      simpa using this
    have hlt2 : VC.valuation (ψ y.1 * ψ r + ψ i.1) < 1 := by
      refine Valuation.map_add_lt _ ?_ (hq _ i.2 (by simpa using hi))
      rw [map_mul]
      exact mul_lt_of_le_one_of_lt ((VC.valuation_le_one_iff _).mpr (hS _ y.2)) hlt
    rw [h1, map_one] at hlt2
    exact lt_irrefl _ hlt2
  have key : ∀ b : B, ∃ s ∈ S', VC.valuation (ψ b) = VC.valuation (ψ s) ∧ (b ∈ q → s ∈ q) := by
    intro b
    obtain ⟨n, hn⟩ := hrb b
    refine ⟨_, hn, ?_, fun hb => q.mul_mem_left _ hb⟩
    rw [map_mul, map_pow, map_mul, map_pow, hr1, one_pow, one_mul]
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · obtain ⟨s, hs, he, -⟩ := key b
    rw [← VC.valuation_le_one_iff, he, VC.valuation_le_one_iff]
    exact hS s hs
  · obtain ⟨s, hs, he, hq'⟩ := key b
    rw [he]
    exact hq s hs (hq' hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_injective {O B : Type u} [CommRing O] [CommRing B] [Algebra O B] (a : B) (f : O[X])
    (hfa : aeval a f = 0) (hdiv : ∀ g : O[X], aeval a g = 0 → f ∣ g) :
    Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval a f hfa) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hdiv g hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.comap_quotientSpanAeval {O B : Type u} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B] (a : B)
    (f : O[X]) (hfa : aeval a f = 0) (q : Ideal B) [q.IsPrime]
    (hq : q.comap (algebraMap O B) = IsLocalRing.maximalIdeal O) (ha : a ∈ q) :
    q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval a f hfa) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f := by
  apply le_antisymm
  · intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk] at hx
    have hsplit := X_mul_divX_add g
    have h0 : g.coeff 0 ∈ IsLocalRing.maximalIdeal O := by
      rw [← hq, Ideal.mem_comap]
      have : aeval a g = a * aeval a g.divX + algebraMap O B (g.coeff 0) := by
        have h2 := congrArg (aeval a) hsplit
        simp only [map_add, map_mul, aeval_X, aeval_C] at h2
        exact h2.symm
      rw [this] at hx
      exact (Ideal.add_mem_iff_right q (q.mul_mem_right _ ha)).mp hx
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin
    apply Ideal.mem_map_of_mem
    rw [← hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self X)))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem C h0))
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, sup_le_iff]
    constructor
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval a f hfa (Ideal.Quotient.mk _ (C x)) ∈ q
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk, aeval_C, ← Ideal.mem_comap, hq]
      exact hx
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval a f hfa (Ideal.Quotient.mk _ X) ∈ q
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk, aeval_X]
      exact ha

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SimpleEtaleTransferSupplement
