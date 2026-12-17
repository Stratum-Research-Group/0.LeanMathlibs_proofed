import Mathlib
open Polynomial

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver
universe u

noncomputable def quotientSpanAeval {O B : Type u} [CommRing O] [CommRing B] [Algebra O B] (a : B) (f : O[X])
    (hfa : aeval a f = 0) : O[X] ⧸ Ideal.span {f} →+* B :=
  Ideal.Quotient.lift _ (aeval a).toRingHom (fun g hg => by
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hg
    simp [hfa])

theorem quotientSpanAeval_mk {O B : Type u} [CommRing O] [CommRing B] [Algebra O B] (a : B) (f : O[X])
    (hfa : aeval a f = 0) (g : O[X]) :
    quotientSpanAeval a f hfa (Ideal.Quotient.mk (Ideal.span {f}) g) = aeval a g := rfl

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver
