import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherentIdealsOfBalls
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem coe_mem_spanIn_of_mem_span {A : Subalgebra k K} (S : Set K) {y : A}
    (hy : y ∈ Ideal.span {a : A | (a : K) ∈ S}) {R : Subalgebra k K} (hR : R ∈ spec A) :
    (y : K) ∈ spanIn R S := by
  have hAR : A ≤ R := le_of_mem_spec hR
  show (y : K) ∈ Submodule.span R S
  induction hy using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => simp
  | add y z _ _ hy hz => push_cast; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
      have e : ((c • y : A) : K) = (⟨c, hAR c.2⟩ : R) • (y : K) := by
        rw [smul_eq_mul, Subalgebra.coe_mul]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ hy

theorem exists_uniform_pow_mem_spanIn {A : Subalgebra k K} (S : Set K) (hSA : S ⊆ A) {x : K} (hxA : x ∈ A)
    (h : ∀ R ∈ spec A, ∃ n : ℕ, x ^ n ∈ spanIn R S) : ∃ M : ℕ, ∀ R ∈ spec A, x ^ M ∈ spanIn R S := by
  classical
  let I : Ideal A := Ideal.span {a : A | (a : K) ∈ S}
  let x' : A := ⟨x, hxA⟩
  have hrad : x' ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro q ⟨hIq, hq⟩
    by_contra hx
    have h1 : (1 : A) ∉ q := (Ideal.ne_top_iff_one q).1 hq.ne_top
    obtain ⟨n, hn⟩ := h (localizationAt A q) ⟨q, hq, rfl⟩
    have key : ∀ y ∈ Submodule.span (localizationAt A q) S, ∃ a b : A, a ∈ q ∧ b ∉ q ∧ y = a / b := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact ⟨⟨y, hSA hy⟩, 1, hIq (Ideal.subset_span hy), h1, by simp⟩
      | zero => exact ⟨0, 1, q.zero_mem, h1, by simp⟩
      | add y z _ _ hy hz =>
          obtain ⟨a, b, ha, hb, rfl⟩ := hy
          obtain ⟨a', b', ha', hb', rfl⟩ := hz
          refine ⟨a * b' + b * a', b * b', q.add_mem (Ideal.mul_mem_right _ q ha) (Ideal.mul_mem_left q _ ha'),
            fun hm => (hq.mem_or_mem hm).elim hb hb', ?_⟩
          push_cast
          rw [div_add_div _ _ (NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb) (NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb')]
      | smul c y _ hy =>
          obtain ⟨a, b, ha, hb, rfl⟩ := hy
          obtain ⟨c1, c2, hc2, hc⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hq).1 c.2
          refine ⟨c1 * a, c2 * b, Ideal.mul_mem_left q _ ha, fun hm => (hq.mem_or_mem hm).elim hc2 hb, ?_⟩
          rw [Subalgebra.smul_def, hc]
          push_cast
          rw [smul_eq_mul, div_mul_div_comm]
    obtain ⟨a, b, ha, hb, he⟩ := key _ hn
    have hab : x' ^ n * b = a := by
      apply Subtype.ext
      push_cast
      rw [he]
      field_simp [NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb]
    have hmem : x' ^ n * b ∈ q := by rw [hab]; exact ha
    rcases hq.mem_or_mem hmem with h2 | h2
    · exact hx (hq.mem_of_pow_mem n h2)
    · exact hb h2
  obtain ⟨M, hM⟩ := hrad
  refine ⟨M, fun R hR => ?_⟩
  have := coe_mem_spanIn_of_mem_span S hM hR
  simpa [x'] using this

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
