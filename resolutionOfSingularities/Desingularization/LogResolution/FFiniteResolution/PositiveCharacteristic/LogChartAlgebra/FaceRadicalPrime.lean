import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.FFiniteReduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace FaceIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem localizationAt_antitone {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q :=
  Algebra.adjoin_le (Set.union_subset (le_localizationAt A q) (by
    rintro _ ⟨b, hb, rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (h h'), rfl⟩)))

theorem not_isUnitIn_localizationAt {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {b : A} (hb : b ∈ q) :
    ¬ IsUnitIn (localizationAt A q) (b : K) := by
  rintro ⟨-, hb0, hinv⟩
  obtain ⟨a, s, hs, he⟩ := (mem_localizationAt hq).1 hinv
  apply hs
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_notMem hs
  rw [eq_div_iff hs0] at he
  have hsb : s = b * a := Subtype.ext (by
    show (s : K) = (b : K) * (a : K)
    rw [← he, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul])
  rw [hsb]
  exact q.mul_mem_right a hb

theorem laurentMonomial_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · subst h0
    simp [laurentMonomial]
  · have h : laurentMonomial C.e a ∈ nonUnitsIn R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact h.1

def toIdeal (R : Subalgebra k K) (N : Submodule R K) : Ideal R := N.comap (Algebra.linearMap R K)

theorem mem_toIdeal {R : Subalgebra k K} {N : Submodule R K} {x : R} : x ∈ toIdeal R N ↔ (x : K) ∈ N := Iff.rfl
end FaceIdeals

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.FaceIdeals in
theorem faceRadicalIsPrime_of_faceComplementSpanIsPrime (k : Type u) [Field k] (hFP : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FaceComplementSpanIsPrime k) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FaceRadicalIsPrime k := by
  intro K _ _ π R hR C F hFQ hface
  have hC := hFP K π R hR (ReductionToFFinite.forgetExpChar C) F hFQ hface
  let S : Set K := {m | ∃ a ∈ C.Q, a ∉ F ∧ m = laurentMonomial C.e a}
  have h1 : (1 : K) ∉ Submodule.span R S := hC.1
  have hpr : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ Submodule.span R S → x ∈ Submodule.span R S ∨ y ∈ Submodule.span R S :=
    hC.2
  let P : Ideal R := toIdeal R (Submodule.span R S)
  have hP : P.IsPrime := by
    refine ⟨?_, fun {x y} hxy => hpr x x.2 y y.2 hxy⟩
    rw [Ideal.ne_top_iff_one]
    exact h1
  refine ⟨localizationAt R P, ⟨P, hP, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  constructor
  · intro h
    apply localizationAt_antitone
    intro x hx
    have hle : Submodule.span R S ≤ Submodule.map (Algebra.linearMap R K) q := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, haF, rfl⟩
      have hm := laurentMonomial_mem C ha
      refine ⟨⟨laurentMonomial C.e a, hm⟩, ?_, rfl⟩
      by_contra hn
      exact h a ha haF (isUnitIn_localizationAt hn)
    obtain ⟨y, hy, hyx⟩ := hle (mem_toIdeal.1 hx)
    have hyx' : y = x := Subtype.ext hyx
    exact hyx' ▸ hy
  · intro hle a ha haF hU
    have hm := laurentMonomial_mem C ha
    have hmem : (⟨laurentMonomial C.e a, hm⟩ : R) ∈ P := mem_toIdeal.2 (Submodule.subset_span ⟨a, ha, haF, rfl⟩)
    exact not_isUnitIn_localizationAt hP hmem ⟨hle hU.1, hU.2.1, hle hU.2.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
