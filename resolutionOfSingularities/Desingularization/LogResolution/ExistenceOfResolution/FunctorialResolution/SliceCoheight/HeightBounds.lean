import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightConditions
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.HeightBounds
open Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.height_le_comap_height_add_one {R : Type u} [CommRing R] [IsNoetherianRing R] {n : Type u} [Finite n]
    (f : MvPolynomial n R) (P : Ideal (MvPolynomial n R)) [P.IsPrime] (hfP : f ∈ P)
    (hmax : ∀ Q : Ideal (MvPolynomial n R), Q.IsPrime → Q ≤ P →
      Q.comap (algebraMap R (MvPolynomial n R)) = P.comap (algebraMap R (MvPolynomial n R)) → f ∈ Q → Q = P) :
    P.height ≤ (P.comap (algebraMap R (MvPolynomial n R))).height + 1 := by
  set p := P.comap (algebraMap R (MvPolynomial n R))
  have : P.LiesOver p := ⟨rfl⟩
  refine (Ideal.height_le_height_add_of_liesOver p P).trans (add_le_add le_rfl ?_)
  set J := p.map (algebraMap R (MvPolynomial n R))
  let mk := Ideal.Quotient.mk J
  have hJP : J ≤ P := Ideal.map_comap_le
  have hker : RingHom.ker mk = J := Ideal.mk_ker
  have hsurj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have hPbar : (P.map mk).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj (by rw [hker]; exact hJP)
  have hcm : (P.map mk).comap mk = P := by
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, hker]
    exact sup_eq_left.mpr hJP
  refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {mk f}) _ ?_
  refine ⟨⟨hPbar, ?_⟩, fun Q ⟨hQ, hfQ⟩ hQP => ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hfP
  · have hQ' : (Q.comap mk).IsPrime := Ideal.comap_isPrime mk Q
    have hle : Q.comap mk ≤ P := hcm ▸ Ideal.comap_mono hQP
    have hJQ : J ≤ Q.comap mk := by
      intro y hy
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hy]
      exact Q.zero_mem
    have hover : (Q.comap mk).comap (algebraMap R (MvPolynomial n R)) = p := by
      refine le_antisymm (Ideal.comap_mono hle) ?_
      exact fun x hx => hJQ (Ideal.mem_map_of_mem _ hx)
    have hfQ' : f ∈ Q.comap mk := by
      rw [Ideal.span_le, Set.singleton_subset_iff] at hfQ
      exact hfQ
    have h := hmax _ hQ' hle hover hfQ'
    rw [← h, Ideal.map_comap_of_surjective _ hsurj]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.HeightBounds
