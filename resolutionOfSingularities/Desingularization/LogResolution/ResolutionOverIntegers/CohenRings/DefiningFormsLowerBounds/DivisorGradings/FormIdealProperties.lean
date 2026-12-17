import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormPlusPowIdealCoherent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open scoped Pointwise
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.exists_chart_mem (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) {R : Subalgebra Λ S.K} (hR : R ∈ S.F.X) :
    ∃ b : Fin (S.N + 1), ∃ y : Fin (S.N + 1) → S.e.η, (∀ i, (y i : S.KY) = S.s i / S.s b) ∧ ∀ i, S.e.ρ (y i) ∈ R := by
  obtain ⟨RY, hRY, h, rfl⟩ := (S.e.pts R).1 hR
  have hP := S.isOpenInProjectiveSpace.2.1.1 hRY
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hP
  have hle := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_of_mem_spec hb
  have hmem : ∀ i, S.s i / S.s b ∈ RY := fun i => hle (Algebra.subset_adjoin ⟨i, rfl⟩)
  refine ⟨b, fun i => ⟨S.s i / S.s b, h (hmem i)⟩, fun i => rfl, fun i => ?_⟩
  exact Subalgebra.mem_map.2 ⟨_, hmem i, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.coe_aeval (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (D : MvPolynomial (Fin (S.N + 1)) Λ) (y : Fin (S.N + 1) → S.e.η) :
    ((MvPolynomial.aeval y D : S.e.η) : S.KY) = MvPolynomial.aeval (fun i => (y i : S.KY)) D := by
  exact MvPolynomial.comp_aeval_apply (f := y) S.e.η.val D

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.rho_aeval (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (D : MvPolynomial (Fin (S.N + 1)) Λ) (y : Fin (S.N + 1) → S.e.η) :
    S.e.ρ (MvPolynomial.aeval y D) = MvPolynomial.aeval (fun i => S.e.ρ (y i)) D := by
  exact MvPolynomial.comp_aeval_apply (f := y) S.e.ρ D

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.formGenerators_subset_span (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) {D : MvPolynomial (Fin (S.N + 1)) Λ} {e : ℕ} (hD : D.IsHomogeneous e)
    {R : Subalgebra Λ S.K} {b : Fin (S.N + 1)} {xb : S.e.η}
    (hxb : (xb : S.KY) = MvPolynomial.aeval (fun i => S.s i / S.s b) D) :
    formGenerators S D R ⊆ (Submodule.span R {S.e.ρ xb} : Set S.K) := by
  rintro g ⟨c, xc, hxc, hy, rfl⟩
  obtain ⟨z, hz, hzR⟩ := hy b
  rw [chartForm_eq_pow_mul S hD hxb hxc hz, map_mul, map_pow]
  exact Submodule.mem_span_singleton.2 ⟨⟨_, pow_mem hzR e⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.genOn_formIdeal (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) {D : MvPolynomial (Fin (S.N + 1)) Λ} {e : ℕ} (hD : D.IsHomogeneous e) (m : ℕ)
    {A : Subalgebra Λ S.K} {b : Fin (S.N + 1)} {y : Fin (S.N + 1) → S.e.η} (hy : ∀ i, (y i : S.KY) = S.s i / S.s b)
    (hyA : ∀ i, S.e.ρ (y i) ∈ A) {T : Set S.K} (hTA : T ⊆ (A : Set S.K))
    (hT : ∀ R' ∈ spec A, S.F.π R' = spanIn R' T) :
    IsGeneratedOn A (formIdealSupBoundaryPow S m D) ({S.e.ρ (MvPolynomial.aeval y D)} ∪ T ^ m) := by
  set xb : S.e.η := MvPolynomial.aeval y D with hxbdef
  have hxb : (xb : S.KY) = MvPolynomial.aeval (fun i => S.s i / S.s b) D := by
    rw [hxbdef, coe_aeval]
    have hf : (fun i => (y i : S.KY)) = fun i => S.s i / S.s b := funext hy
    rw [hf]
  refine ⟨Set.union_subset (Set.singleton_subset_iff.2 ?_) (pow_subset_of_subset hTA m), fun R' hR' => ?_⟩
  · rw [hxbdef, rho_aeval]
    have : MvPolynomial.aeval (fun i => S.e.ρ (y i)) D ∈ (MvPolynomial.aeval (fun i => S.e.ρ (y i))).range := ⟨D, rfl⟩
    rw [MvPolynomial.aeval_range] at this
    exact (Algebra.adjoin_le (Set.range_subset_iff.2 hyA)) this
  · have hle := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_of_mem_spec hR'
    unfold formIdealSupBoundaryPow spanIn
    rw [idealPow_eq_span_pow S.F.π m (hT R' hR')]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      refine Set.union_subset ((formGenerators_subset_span S hD hxb).trans (Submodule.span_mono Set.subset_union_left)) ?_
      exact Submodule.span_mono Set.subset_union_right
    · rw [Submodule.span_le]
      refine Set.union_subset (Set.singleton_subset_iff.2 (Submodule.subset_span
        (Or.inl ⟨b, xb, hxb, fun i => ⟨y i, hy i, hle (hyA i)⟩, rfl⟩))) ?_
      exact fun z hz => Submodule.subset_span (Or.inr (Submodule.subset_span hz))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.isIdeal_formIdeal [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ] (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t)
    {D : MvPolynomial (Fin (S.N + 1)) Λ} {e : ℕ} (hD : D.IsHomogeneous e) (m : ℕ) : IsCoherentIdeal S.F.X (formIdealSupBoundaryPow S m D) := by
  classical
  refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).loc (fun R hR => ?_)
  obtain ⟨b, y, hy, hyR⟩ := exists_chart_mem S hR
  obtain ⟨normalChart, hA0, hRA0, hA0X⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.exists_isNormalAffineChart_of_mem S.F.var hR
  have hBfg : (Algebra.adjoin Λ (Set.range fun i => S.e.ρ (y i))).FG :=
    ⟨Finset.univ.image fun i => S.e.ρ (y i), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  obtain ⟨f, hf, hu, hBle⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_isUnitIn_le_away_of_fg hRA0 hBfg (Algebra.adjoin_le (Set.range_subset_iff.2 hyR))
  obtain ⟨hAc, hAspec⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isNormalAffineChart_away hA0 hf hu.2.1
  have hAX : spec (away normalChart f) ⊆ S.F.X := by rw [hAspec]; exact fun R' h => hA0X h.1
  obtain ⟨T, -, hTA, ⟨f0, hf0, hf00⟩, hT⟩ := S.F.idl _ hAc hAX
  exact ⟨away normalChart f, _, hAc, by rw [hAspec]; exact ⟨hRA0, hu⟩,
    genOn_formIdeal S hD m hy (fun i => hBle (Algebra.subset_adjoin ⟨i, rfl⟩)) hTA hT,
    f0 ^ m, Or.inr (pow_mem_pow hf0 m), pow_ne_zero _ hf00⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.isCosupportedIn_formIdealSupBoundaryPow (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (D : MvPolynomial (Fin (S.N + 1)) Λ) (m : ℕ) :
    IsCosupportedIn S.F.X (formIdealSupBoundaryPow S m D) S.F.π := by
  intro R hR f hf
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal S.F.var S.F.idl hR hf, m, ?_⟩
  apply Submodule.subset_span
  apply Submodule.subset_span
  exact Or.inr (Submodule.pow_mem_pow _ (Submodule.subset_span hf) m)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal
