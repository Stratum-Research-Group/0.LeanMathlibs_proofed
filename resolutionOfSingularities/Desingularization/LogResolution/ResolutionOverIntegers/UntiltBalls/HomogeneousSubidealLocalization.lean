import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousParameters
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem localizationAt_le_of_le {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q := by
  apply Algebra.adjoin_mono
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨b, fun hq => hb (h hq), rfl⟩

theorem isPrime_largestHomogeneousSubideal_and_isUnitIn_iff [FaithfulSMul k K] (hb : ChartAxioms k) (G : TorusGrading k K j) {A : Subalgebra k K}
    [GradedAlgebra (subalgebraPiece G A)] (q : Ideal A) (hq : q.IsPrime) :
    (q.homogeneousCore (subalgebraPiece G A)).toIdeal.IsPrime ∧ localizationAt A (q.homogeneousCore (subalgebraPiece G A)).toIdeal ∈ spec A ∧
      localizationAt A (q.homogeneousCore (subalgebraPiece G A)).toIdeal ∈ spec (localizationAt A q) ∧
      localizationAt A q ≤ localizationAt A (q.homogeneousCore (subalgebraPiece G A)).toIdeal ∧
      ∀ (l : Fin j → ℤ) (a : K), a ∈ A → a ∈ G.pc l →
        (IsUnitIn (localizationAt A (q.homogeneousCore (subalgebraPiece G A)).toIdeal) a ↔ IsUnitIn (localizationAt A q) a) := by
  classical
  have hqs : (q.homogeneousCore (subalgebraPiece G A)).toIdeal.IsPrime := isPrime_largestHomogeneousSubideal (subalgebraPiece G A) hq
  set qs := (q.homogeneousCore (subalgebraPiece G A)).toIdeal
  have hle : qs ≤ q := Ideal.homogeneousCore'_le (subalgebraPiece G A) q
  have hRs : localizationAt A qs ∈ spec A := ⟨qs, hqs, rfl⟩
  have hRRs : localizationAt A q ≤ localizationAt A qs := localizationAt_le_of_le hle
  refine ⟨hqs, hRs, hb.mid hRs (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec ⟨q, hq, rfl⟩) hRRs, hRRs, ?_⟩
  intro l a haA hal
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hqs ⟨a, haA⟩
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hq ⟨a, haA⟩
  simp only at h1 h2
  rw [h1, h2]
  constructor
  · intro h hm
    exact h (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨l, hal⟩ hm)
  · intro h hm
    exact h (hle hm)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
