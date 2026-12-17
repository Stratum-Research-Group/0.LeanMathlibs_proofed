import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryPrime
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BoundaryPrimeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularOfFlatFormallyEtale
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceComplementIdeal
universe w

theorem boundaryPrimeFlatToricHypotheses_of_flatOfFlatModRegularElement (hL : FlatOfFlatModRegularElement.{w}) (hE : RegularOfFlatFormallyEtaleOverRegular.{0, w}) : BoundaryPrimeFlatToricHypotheses.{w} := by
  intro p _ r c Q S _ T z _ h
  letI := algebraMonoidAlgebra T.toToricFPair
  have hαn : ((T.α : Q) : Fin r → ℤ) ∈ nonUnitExponents ULiftInt.{w} Q S z := by
    refine ⟨T.α.2, fun ⟨_, hn⟩ => hn ?_⟩
    rw [monomial_eq_character T.toToricFPair]
    exact h.αz
  have hnzd : ∀ s : S, (p : S) * s ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q S (nonUnitExponents ULiftInt Q S z) → s ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt.{w} Q S (nonUnitExponents ULiftInt Q S z) := by
    have hptf := eq_zero_of_natCast_mul_eq_zero_quotient_face (Fact.out : p.Prime).ne_zero (toricFPairFlatOverMonoidAlgebra hL) T.toToricFPair (isFace_unitFaceSubmonoid ULiftInt.{w} Q S z)
    rw [faceComplementIdeal_eq T.toToricFPair z] at hptf
    intro s hs
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hs ⊢
    apply hptf
    rwa [← map_natCast (Ideal.Quotient.mk _), ← map_mul]
  refine ⟨isDomain_uLiftInt, isNoetherianRing_uLiftInt, uLiftInt_natCast_ne_zero p, uLiftInt_span_natCast_isMaximal p, T.toric, T.noeth, toricFPairFlatOverMonoidAlgebra hL Q S T.toToricFPair, ?_, ⟨_, hαn⟩, ?_,
    ?_, isDomain_localization_quotient_faceComplementIdeal hE T.toToricFPair z h.pz⟩
  · rw [ToricAdicChartPair.boundaryEquation]
    exact z.sub_mem h.pz (z.mul_mem_right _ h.αz)
  · rw [const_natCast, ToricAdicChartPair.boundaryEquation, show ∀ a b : S, a - b - a = -b from fun a b => by ring]
    refine neg_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨T.α, hαn, ?_⟩))
    rw [monomial_eq_character T.toToricFPair]
    rfl
  · intro x hx
    rw [const_natCast, ← monomialIdeal_map_algebraMap S (LocalizationAt z), ← map_natCast (algebraMap S (LocalizationAt z))] at hx
    rw [← monomialIdeal_map_algebraMap S (LocalizationAt z)]
    exact mem_map_atPrime_of_mul_mem_map z _ (p : S) hnzd x hx

theorem boundaryPrimeFlatToricHypotheses : BoundaryPrimeFlatToricHypotheses.{w} :=
  boundaryPrimeFlatToricHypotheses_of_flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{w} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, w}

variable {p : ℕ} [Fact p.Prime] {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem flatness_of_isBoundaryPrime (T : ToricAdicChartPair p Q c S) (z : Ideal S) [z.IsPrime] (h : IsBoundaryPrime T z) :
    letI := algebraMonoidAlgebra T.toToricFPair
    (∀ E, IsMonoidIdeal Q E → ∀ x : LocalizationAt z, algebraMap S (LocalizationAt z) T.boundaryEquation * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) E → x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationAt z) E) ∧
    (∀ E, IsMonoidIdeal Q E → ∀ q : Q,
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) E ↔ ∃ f ∈ unitFace ULiftInt Q S z, (q : Fin r → ℤ) + f ∈ E) ∧
    (∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) E ⊓ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) E' = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) (E ∩ E') ∧
      ∀ q : Q, ∀ f : LocalizationQuotient z T.boundaryEquation, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q * f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) E ↔
        f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) {b | b ∈ Q ∧ (q : Fin r → ℤ) + b ∈ E}) ∧
    (∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (g : (Fin r → ℤ) → LocalizationQuotient z T.boundaryEquation),
      (↑s ⊆ (Q : Set (Fin r → ℤ))) → IsAntichainModFace Q (unitFace ULiftInt Q S z) s →
      (∀ q ∈ s, g q ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) (nonUnitExponents ULiftInt Q S z)) →
      ((∑ q ∈ s, monomialOrZero ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q * g q) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) E ↔
        ∀ q ∈ s, monomialOrZero ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) E)) := by
  letI := algebraMonoidAlgebra T.toToricFPair
  exact quotientMonomialIdealProperties ULiftInt.{w} Q _ S z T.boundaryEquation (boundaryPrimeFlatToricHypotheses p Q S T z h)

theorem regularity_of_isBoundaryPrime (T : ToricAdicChartPair p Q c S) (z : Ideal S) [z.IsPrime] (h : IsBoundaryPrime T z) :
    letI := algebraMonoidAlgebra T.toToricFPair
    IsDomain (LocalizationQuotient z T.boundaryEquation) ∧
    (∀ f : LocalizationQuotient z T.boundaryEquation, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (g : (Fin r → ℤ) → LocalizationQuotient z T.boundaryEquation),
      (↑s ⊆ (Q : Set (Fin r → ℤ))) ∧ IsAntichainModFace Q (unitFace ULiftInt Q S z) s ∧
      (∀ q ∈ s, g q ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) (nonUnitExponents ULiftInt Q S z)) ∧ f = ∑ q ∈ s, monomialOrZero ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q * g q) ∧
    (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ unitFace ULiftInt Q S z, lam q = 0) →
      (∀ q ∈ nonUnitExponents ULiftInt Q S z, 0 < lam q) →
      ∃ v : LocalizationQuotient z T.boundaryEquation → WithTop ℤ, (∀ f g, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
        (∀ f, v f = ⊤ ↔ f = 0) ∧
        ∀ (s : Finset (Fin r → ℤ)) (g : (Fin r → ℤ) → LocalizationQuotient z T.boundaryEquation), (↑s ⊆ (Q : Set (Fin r → ℤ))) →
          IsAntichainModFace Q (unitFace ULiftInt Q S z) s → (∀ q ∈ s, g q ∉ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal ULiftInt Q (LocalizationQuotient z T.boundaryEquation) (nonUnitExponents ULiftInt Q S z)) →
          v (∑ q ∈ s, monomialOrZero ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q * g q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))) ∧
    (∀ m m' : LocalizationQuotient z T.boundaryEquation, ∀ q₀ : Q, m * m' = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q₀ →
      ∃ q : Q, ∃ u : (LocalizationQuotient z T.boundaryEquation)ˣ, m = (u : LocalizationQuotient z T.boundaryEquation) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q) := by
  letI := algebraMonoidAlgebra T.toToricFPair
  exact quotientIsDomainWithMonomialValuations ULiftInt.{w} Q _ S z T.boundaryEquation (boundaryPrimeFlatToricHypotheses p Q S T z h)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
