import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FormIdealProperties
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open scoped Pointwise
universe u

namespace FormIdeal
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.idealNorm_formIdeal_eq_max (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) {D : MvPolynomial (Fin (S.N + 1)) Λ} {e : ℕ} (hD : D.IsHomogeneous e) (m : ℕ)
    {w' : LocalSeminorm Λ S.K} {b : Fin (S.N + 1)} {x : S.e.η}
    (hx : (x : S.KY) = MvPolynomial.aeval (fun i => S.s i / S.s b) D)
    (hR : ∃ R ∈ S.F.X, w'.IsCentredAt R ∧ ∀ i, ∃ y : S.e.η, (y : S.KY) = S.s i / S.s b ∧ S.e.ρ y ∈ R) :
    idealNorm S.F.X (formIdealSupBoundaryPow S m D) w' = max (w'.v (S.e.ρ x)) (idealNorm S.F.X S.F.π w' ^ m) := by
  obtain ⟨R, hR, hc, hy⟩ := hR
  choose y hy hyR using hy
  have hxy : x = MvPolynomial.aeval y D := by
    apply Subtype.ext
    have hf : (fun i => (y i : S.KY)) = fun i => S.s i / S.s b := funext hy
    rw [coe_aeval, hf, hx]
  have hxR : S.e.ρ x ∈ R := by
    rw [hxy, rho_aeval]
    have hmem : MvPolynomial.aeval (fun i => S.e.ρ (y i)) D ∈
        (MvPolynomial.aeval (fun i => S.e.ρ (y i))).range := ⟨D, rfl⟩
    rw [MvPolynomial.aeval_range] at hmem
    exact Algebra.adjoin_le (Set.range_subset_iff.2 hyR) hmem
  obtain ⟨T, hTf, hTR, ⟨f0, hf0, -⟩, hπT⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.exists_finite_spanIn_eq S.F.var S.F.idl hR
  obtain ⟨g, hgT, hgmax⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.exists_generator_max_toFun_spanIn hc hTf ⟨f0, hf0⟩ hTR
  have hgπ : g ∈ S.F.π R := by rw [hπT]; exact Submodule.subset_span hgT
  have hπv : idealNorm S.F.X S.F.π w' = w'.v g :=
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.idealNorm_eq_of_le_toFun S.F.var hR hc hgπ (fun f hf => (hgmax f (hπT ▸ hf)).2)
  rw [hπv, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.idealNorm_eq_sSup S.F.var hR hc]
  have hP0 : 0 ≤ w'.v g := w'.nonneg g
  have hM0 : 0 ≤ max (w'.v (S.e.ρ x)) (w'.v g ^ m) := le_max_of_le_right (pow_nonneg hP0 m)
  have hJR : formIdealSupBoundaryPow S m D R =
      (Submodule.span R (formGenerators S D R ∪ (Submodule.span R (T ^ m) : Set S.K)) : Set S.K) := by
    unfold formIdealSupBoundaryPow spanIn; rw [idealPow_eq_span_pow S.F.π m hπT]
  have hA : ∀ f ∈ formGenerators S D R ∪ (Submodule.span R (T ^ m) : Set S.K),
      f ∈ R ∧ w'.v f ≤ max (w'.v (S.e.ρ x)) (w'.v g ^ m) := by
    rintro f (hf | hf)
    · obtain ⟨h1, h2⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.toFun_le_of_mem_span hc (Set.singleton_subset_iff.2 hxR) (w'.nonneg _)
        (fun z hz => by rw [Set.mem_singleton_iff.1 hz]) f (formGenerators_subset_span S hD hx hf)
      exact ⟨h1, h2.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.toFun_le_of_mem_span hc (pow_subset_of_subset hTR m) (pow_nonneg hP0 m)
        (toFun_le_pow_of_mem_pow hc hTR hP0 (fun z hz => (hgmax z (Submodule.subset_span hz)).2) m) f hf
      exact ⟨h1, h2.trans (le_max_right _ _)⟩
  have hub : ∀ f ∈ formIdealSupBoundaryPow S m D R, w'.v f ≤ max (w'.v (S.e.ρ x)) (w'.v g ^ m) := fun f hf =>
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.toFun_le_of_mem_span hc (fun z hz => (hA z hz).1) hM0 (fun z hz => (hA z hz).2) f
      (by rw [hJR] at hf; exact hf)).2
  have hxJ : S.e.ρ x ∈ formIdealSupBoundaryPow S m D R := by
    rw [hJR]; exact Submodule.subset_span (Or.inl ⟨b, x, hx, fun i => ⟨y i, hy i, hyR i⟩, rfl⟩)
  have hgJ : g ^ m ∈ formIdealSupBoundaryPow S m D R := by
    rw [hJR]; exact Submodule.subset_span (Or.inr (Submodule.subset_span (pow_mem_pow hgT m)))
  have hvg : w'.v (g ^ m) = w'.v g ^ m := toFun_pow (hc.1 (hTR hgT)) m
  rcases le_total (w'.v (S.e.ρ x)) (w'.v g ^ m) with h | h
  · rw [max_eq_right h] at hub ⊢
    exact IsGreatest.csSup_eq ⟨⟨g ^ m, hgJ, hvg⟩, by rintro _ ⟨f, hf, rfl⟩; exact hub f hf⟩
  · rw [max_eq_left h] at hub ⊢
    exact IsGreatest.csSup_eq ⟨⟨_, hxJ, rfl⟩, by rintro _ ⟨f, hf, rfl⟩; exact hub f hf⟩

end FormIdeal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.formIdeal_isIdeal_and_norm_eq_max (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : FormIdealNormContinuous Λ p κ red s t φ := by
  intro hFrobeniusLiftBase
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hFrobeniusLiftBase; haveI := hFrobeniusLiftBase.isDomain; haveI := hFrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase; haveI := hFrobeniusLiftBase.charZero
  intro S e m D hD
  exact ⟨FormIdeal.formIdealSupBoundaryPow S m D, FormIdeal.isIdeal_formIdeal S hD m, FormIdeal.isCosupportedIn_formIdealSupBoundaryPow S D m,
    fun w' _ b x hx hR => FormIdeal.idealNorm_formIdeal_eq_max S hD m hx hR⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
