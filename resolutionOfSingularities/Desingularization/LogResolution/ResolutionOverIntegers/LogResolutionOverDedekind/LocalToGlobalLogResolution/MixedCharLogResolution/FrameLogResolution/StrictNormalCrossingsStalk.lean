import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IndependentInCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpen
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationOfNotIntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentPolynomialRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus

theorem independentInCotangent_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n x) : IndependentInCotangent x := by
  have hx : ∀ i, x i ∈ maximalIdeal R := fun i => h.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  refine (linearIndependent_toCotangent_iff_independentInCotangent x hx).mp ?_
  have hspan : Submodule.span R (Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact h.1
  have hspan' : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff).mpr hspan
  rw [← Set.range_comp] at hspan'
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge ?_
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  rw [← h.2] at h1
  simp only [Fintype.card_fin]
  exact_mod_cast h1.symm

theorem independentInCotangent_comp_injective {R : Type*} [CommRing R] [IsLocalRing R] {n k : ℕ} (x : Fin n → R)
    (h : IndependentInCotangent x) (ι : Fin k → Fin n) (hι : Function.Injective ι) : IndependentInCotangent (fun j => x (ι j)) := by
  have hx := h.1
  have := ((linearIndependent_toCotangent_iff_independentInCotangent x hx).mpr h).comp ι hι
  have h2 : IndependentInCotangent (x ∘ ι) := (linearIndependent_toCotangent_iff_independentInCotangent _ (fun j => hx (ι j))).mp this
  simpa only [Function.comp_def] using h2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus
