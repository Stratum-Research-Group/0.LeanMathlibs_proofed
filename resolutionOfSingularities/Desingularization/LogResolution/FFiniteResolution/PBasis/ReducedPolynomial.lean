import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness MvPolynomial

universe u v

section
variable {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def reducedPoly (p : ℕ) (a : (ι → Fin p) → R) : MvPolynomial ι R :=
  ∑ I, (∏ i, X i ^ (I i : ℕ)) * C (a I)

noncomputable def pthPowerRelationsIdeal (p : ℕ) (t : ι → R) : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i => X i ^ p - C (t i))

theorem reducedPoly_add (p : ℕ) (a b : (ι → Fin p) → R) : reducedPoly p (a + b) = reducedPoly p a + reducedPoly p b := by
  simp [reducedPoly, mul_add, Finset.sum_add_distrib]

theorem reducedPoly_zero (p : ℕ) : reducedPoly p (0 : (ι → Fin p) → R) = 0 := by
  simp [reducedPoly]

theorem exists_sub_reducedPoly_mem_pthPowerRelationsIdeal (p : ℕ) (hp : 0 < p) (t : ι → R) (P : MvPolynomial ι R) :
    ∃ a : (ι → Fin p) → R, P - reducedPoly p a ∈ pthPowerRelationsIdeal p t := by
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    let I : ι → Fin p := fun i => ⟨u i % p, Nat.mod_lt _ hp⟩
    refine ⟨Pi.single I (c * ∏ i, t i ^ (u i / p)), ?_⟩
    rw [← Ideal.Quotient.eq]
    have hred : reducedPoly p (Pi.single I (c * ∏ i, t i ^ (u i / p))) =
        (∏ i, X i ^ (I i : ℕ)) * C (c * ∏ i, t i ^ (u i / p)) := by
      unfold reducedPoly
      rw [Finset.sum_eq_single I]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hred, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    have hX : ∀ i, Ideal.Quotient.mk (pthPowerRelationsIdeal p t) (C (t i)) = Ideal.Quotient.mk (pthPowerRelationsIdeal p t) (X i) ^ p := by
      intro i; rw [← map_pow, Ideal.Quotient.eq]
      have : X i ^ p - C (t i) ∈ pthPowerRelationsIdeal p t := Ideal.subset_span ⟨i, rfl⟩
      rw [← neg_sub]; exact neg_mem this
    have key : ∀ i, Ideal.Quotient.mk (pthPowerRelationsIdeal p t) (X i) ^ u i =
        Ideal.Quotient.mk (pthPowerRelationsIdeal p t) (X i) ^ (I i : ℕ) * Ideal.Quotient.mk (pthPowerRelationsIdeal p t) (C (t i)) ^ (u i / p) := by
      intro i; rw [hX, ← pow_mul, ← pow_add]; congr 1; exact (Nat.mod_add_div _ _).symm
    simp only [map_mul, map_prod, map_pow]
    rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib]
    ring
  | add P Q hP hQ =>
    obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb⟩ := hQ
    refine ⟨a + b, ?_⟩
    rw [reducedPoly_add]
    have : P + Q - (reducedPoly p a + reducedPoly p b) = (P - reducedPoly p a) + (Q - reducedPoly p b) := by ring
    rw [this]; exact add_mem ha hb

theorem eval₂Hom_reducedPoly {S : Type v} [CommRing S] (p : ℕ) (f : R →+* S) (w : ι → S) (a : (ι → Fin p) → R) :
    eval₂Hom f w (reducedPoly p a) = ∑ I, (∏ i, w i ^ (I i : ℕ)) * f (a I) := by
  simp [reducedPoly, map_sum]

theorem apply_eq_zero_of_injective_on_reducedPoly {S T : Type v} [CommRing S] [CommRing T] (p : ℕ) (hp : 0 < p) (t : ι → R)
    (Ψ : MvPolynomial ι R →+* S) (θ : MvPolynomial ι R →+* T)
    (hΨ : ∀ i, Ψ (X i ^ p - C (t i)) = 0) (hθ : ∀ i, θ (X i ^ p - C (t i)) = 0)
    (hind : ∀ a : (ι → Fin p) → R, Ψ (reducedPoly p a) = 0 → ∀ I, a I = 0)
    (P : MvPolynomial ι R) (hP : Ψ P = 0) : θ P = 0 := by
  obtain ⟨a, ha⟩ := exists_sub_reducedPoly_mem_pthPowerRelationsIdeal p hp t P
  have hJΨ : pthPowerRelationsIdeal p t ≤ RingHom.ker Ψ := by
    rw [pthPowerRelationsIdeal, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hΨ i
  have hJθ : pthPowerRelationsIdeal p t ≤ RingHom.ker θ := by
    rw [pthPowerRelationsIdeal, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hθ i
  have h1 : Ψ (reducedPoly p a) = 0 := by
    have := hJΨ ha; rw [RingHom.mem_ker, map_sub, hP, zero_sub, neg_eq_zero] at this; exact this
  have h2 : a = 0 := funext (hind a h1)
  have := hJθ ha
  rwa [RingHom.mem_ker, h2, reducedPoly_zero, sub_zero] at this

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
