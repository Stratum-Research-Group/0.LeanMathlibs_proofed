import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.FacePrimeIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace FaceProjection
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem localizationAt_antitone {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : Desingularization.LogRegularModels.localizationAt A p ≤ Desingularization.LogRegularModels.localizationAt A q :=
  Algebra.adjoin_le (Set.union_subset (le_localizationAt A q) (by
    rintro _ ⟨b, hb, rfl⟩
    exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (h h'), rfl⟩)))

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {b : A} (hb : b ∈ q) :
    ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A q) (b : K) := by
  rintro ⟨-, hb0, hinv⟩
  obtain ⟨a, s, hs, he⟩ := (mem_localizationAt_iff hq).1 hinv
  apply hs
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem hs
  rw [eq_div_iff hs0] at he
  have hsb : s = b * a := Subtype.ext (by
    show (s : K) = (b : K) * (a : K)
    rw [← he, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul])
  rw [hsb]
  exact q.mul_mem_right a hb
end FaceProjection

theorem logChartFaceGeneralization (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : LogChartFaceGeneralization k := by
  intro K _ _ π A r c d e Q F y W a₀ hC hFQ hface R hR hunit
  obtain ⟨-, -, -, -, ⟨hPA, het⟩, hind, -⟩ := hC
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨pF, hpF, hmem, hle⟩ := FaceProjection.exists_isPrime_laurentMonomial_mem_iff_not_mem_face hind hFQ hface
  letI : Algebra (monomialSubalgebra (k := k) e Q y W) A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale (monomialSubalgebra (k := k) e Q y W) A := het
  have hle2 : pF ≤ p.comap (algebraMap (monomialSubalgebra (k := k) e Q y W) A) := by
    refine hle.trans (Ideal.span_le.2 ?_)
    rintro x ⟨a, ha, haF, hx⟩
    show algebraMap _ A x ∈ p
    by_contra h
    exact haF (hunit a ha (by rw [← hx]; exact isUnitIn_localizationAt h))
  have : (p.comap (algebraMap (monomialSubalgebra (k := k) e Q y W) A)).IsPrime := Ideal.IsPrime.comap _
  have : p.LiesOver (p.comap (algebraMap (monomialSubalgebra (k := k) e Q y W) A)) := ⟨rfl⟩
  obtain ⟨q, hqp, hq, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := pF) p hle2
  refine ⟨Desingularization.LogRegularModels.localizationAt A q, ⟨q, hq, rfl⟩, FaceProjection.localizationAt_antitone hqp, fun a ha => ?_⟩
  have hm : (⟨laurentMonomial e a, FaceProjection.laurentMonomial_mem_monomialSubalgebra k e Q y W ha⟩ : monomialSubalgebra (k := k) e Q y W) ∈ pF ↔
      algebraMap (monomialSubalgebra (k := k) e Q y W) A ⟨laurentMonomial e a, FaceProjection.laurentMonomial_mem_monomialSubalgebra k e Q y W ha⟩ ∈ q := by
    rw [hlies.over]
    rfl
  constructor
  · intro hU
    by_contra haF
    exact FaceProjection.not_isUnitIn_localizationAt_of_mem hq (hm.1 ((hmem a ha).2 haF)) hU
  · intro haF
    exact isUnitIn_localizationAt (fun h => (hmem a ha).1 (hm.2 h) haF)
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
