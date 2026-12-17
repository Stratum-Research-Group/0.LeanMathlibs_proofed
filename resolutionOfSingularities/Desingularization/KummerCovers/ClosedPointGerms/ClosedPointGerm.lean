import Desingularization.KummerCovers.ToricChart

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem closedPoint_iff_germ_mem {O : Type u} [CommRing O] [IsLocalRing O] {ϖ : O}
    (hϖ : maximalIdeal O = Ideal.span {ϖ}) {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of O)) (z : W) :
    g z = closedPoint O ↔ (W.presheaf.germ ⊤ z trivial).hom (globalSection g ϖ) ∈ maximalIdeal (W.presheaf.stalk z) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen_top, globalSection, ← Scheme.preimage_basicOpen_top,
    Scheme.Hom.mem_preimage, basicOpen_eq_of_affine]
  suffices H : ∀ p : PrimeSpectrum O, p = closedPoint O ↔ ¬ (p ∈ PrimeSpectrum.basicOpen ϖ) from H (g z)
  intro p
  rw [PrimeSpectrum.mem_basicOpen, not_not]
  constructor
  · intro h
    rw [h]
    show ϖ ∈ maximalIdeal O
    rw [hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  · intro h
    apply PrimeSpectrum.ext
    refine le_antisymm (le_maximalIdeal p.isPrime.ne_top) ?_
    show maximalIdeal O ≤ p.asIdeal
    rw [hϖ, Ideal.span_le, Set.singleton_subset_iff]
    exact h

theorem mem_prime_iff_germ_mem {W : Scheme.{u}} {U : W.Opens} (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(W, U))
    (h : hU.fromSpec q ∈ U) (s : Γ(W, U)) :
    s ∈ q.asIdeal ↔ (W.presheaf.germ U (hU.fromSpec q) h).hom s ∈ maximalIdeal (W.presheaf.stalk (hU.fromSpec q)) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen W s _ h]
  have : hU.fromSpec q ∈ W.basicOpen s ↔ q ∈ hU.fromSpec ⁻¹ᵁ W.basicOpen s := Iff.rfl
  rw [this, hU.fromSpec_preimage_basicOpen]
  suffices H : ∀ p : PrimeSpectrum Γ(W, U), s ∈ p.asIdeal ↔ ¬ (p ∈ PrimeSpectrum.basicOpen s) from H q
  intro p
  rw [PrimeSpectrum.mem_basicOpen, not_not]

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
