import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.ToricTeichmullerGenerators
universe u

open WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

theorem mem_liftingSubring_of_forall_mem_frobeniusTeichmullerSubring {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] {e : ℕ} {s : Fin e → R}
    {x : WittVector p R} (h : ∀ n, x ∈ frobeniusTeichmullerSubring p s n) : x ∈ liftingSubring p s :=
  (mem_liftingSubring_iff s).2 (fun n => ⟨x, h n, by rw [sub_self]; exact zero_mem _⟩)

theorem range_equivFin_symm_eq_coe {M : Type*} (G : Finset M) :
    Set.range (fun j : Fin G.card => (G.equivFin.symm j : M)) = (G : Set M) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact (G.equivFin.symm j).2
  · intro hx
    exact ⟨G.equivFin ⟨x, hx⟩, by simp⟩

theorem exists_torsionFree_adicComplete_lift_of_isRelativelyPerfect (p : ℕ) [hp : Fact p.Prime] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (hQ : Q.FG)
    (B : Type u) [CommRing B] [CharP B p] [IsReduced B] [Algebra (ToricPolynomialRing (ZMod p) Q c) B]
    [CharP (ToricPolynomialRing (ZMod p) Q c) p] (hrel : IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q c) B) :
    ∃ (S : Type u) (_ : CommRing S) (χ : Multiplicative Q →* S) (y : Fin c → S)
      (ψ : S ⧸ Ideal.span {(p : S)} ≃+* B),
      (∀ s : S, (p : S) * s = 0 → s = 0) ∧ IsAdicComplete (Ideal.span {(p : S)}) S ∧
      (∀ q : Q, ψ (Ideal.Quotient.mk _ (χ (Multiplicative.ofAdd q))) =
        algebraMap (ToricPolynomialRing (ZMod p) Q c) B (toricMonomial (ZMod p) Q c q)) ∧
      ∀ i, ψ (Ideal.Quotient.mk _ (y i)) = algebraMap (ToricPolynomialRing (ZMod p) Q c) B (MvPolynomial.X i) := by
  haveI : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  obtain ⟨G, hG, -⟩ := (AddMonoid.FG.fg_top : (⊤ : AddSubmonoid Q).FG).exists_minimal_closure_eq
  let g : Fin G.card → Q := fun j => (G.equivFin.symm j : Q)
  have hg : AddSubmonoid.closure (Set.range g) = ⊤ := by rw [range_equivFin_symm_eq_coe]; exact hG
  have hGen := isTeichmullerGeneratingSet_monomialSet (p := p) (c := c) (B := B) g hg
  have hC := constantCoeffSurjectiveOnSubrings_of_isTeichmullerGeneratingSet hGen hrel
  have hK := constantCoeffZeroDivisibleByP_of_isTeichmullerGeneratingSet hGen hrel
  set s := algebraMapGenerators B (toricGenerators (p := p) (c := c) g) with hs
  let χS : Multiplicative Q →* liftingSubring p s :=
    { toFun := fun x => ⟨teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd x))),
        mem_liftingSubring_of_forall_mem_frobeniusTeichmullerSubring (fun n => teichmuller_algebraMap_toricMonomial_mem_frobeniusTeichmullerSubring g hg n _)⟩
      map_one' := Subtype.ext (show teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c
          (Multiplicative.toAdd (1 : Multiplicative Q)))) = 1 by
        rw [toAdd_one, toricMonomial_zero, map_one, map_one])
      map_mul' := fun x y => Subtype.ext (show teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c
          (Multiplicative.toAdd (x * y)))) =
          teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd x))) *
          teichmuller p (algebraMap _ B (toricMonomial (ZMod p) Q c (Multiplicative.toAdd y))) by
        rw [toAdd_mul, toricMonomial_add, map_mul, map_mul]) }
  let yS : Fin c → liftingSubring p s := fun i =>
    ⟨teichmuller p (algebraMap _ B (MvPolynomial.X i)), mem_liftingSubring_of_forall_mem_frobeniusTeichmullerSubring (fun n => teichmuller_algebraMap_X_mem_frobeniusTeichmullerSubring g n i)⟩
  refine ⟨liftingSubring p s, inferInstance, χS, yS, quotientSpanPEquiv hC hK, fun a h => eq_zero_of_p_mul_eq_zero a h, isAdicComplete_span_p hK, fun q => ?_, fun i => ?_⟩
  · rw [quotientSpanPEquiv_mk]
    exact teichmuller_coeff_zero p _
  · rw [quotientSpanPEquiv_mk]
    exact teichmuller_coeff_zero p _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift
