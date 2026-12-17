import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealLevelPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealPullbackSucc
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

section
variable {L : Type u} [Field L] [Algebra Λ L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.spanIn_induction {R0 : Subalgebra Λ L} {S : Set L} (P : L → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsm : ∀ r ∈ R0, ∀ x, P x → P (r * x)) (hS : ∀ s ∈ S, P s) : ∀ x ∈ spanIn R0 S, P x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx => exact hsm r r.2 x hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.spanIn_subset_of_subset {R : Subalgebra Λ L} {S T : Set L} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T :=
  spanIn_induction (fun x => x ∈ spanIn R T) (Submodule.zero_mem _) (fun _ _ a b => Submodule.add_mem _ a b)
    (fun r hr _ h => Submodule.smul_mem _ (⟨r, hr⟩ : R) h) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.spanIn_subset_spanIn_of_le {R R' : Subalgebra Λ L} (h : R ≤ R') (S : Set L) : spanIn R S ⊆ spanIn R' S :=
  spanIn_induction (fun x => x ∈ spanIn R' S) (Submodule.zero_mem _) (fun _ _ a b => Submodule.add_mem _ a b)
    (fun r hr _ hx => Submodule.smul_mem _ (⟨r, h hr⟩ : R') hx) (fun _ hs => Submodule.subset_span hs)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.mem_and_map_mem_spanIn {M : Type u} [Field M] [Algebra Λ M] {η : Subalgebra Λ L} (φ : η →ₐ[Λ] M)
    {R0 : Subalgebra Λ L} {R1 : Subalgebra Λ M} (h0 : R0 ≤ η) (h1 : ∀ x : η, (x : L) ∈ R0 → φ x ∈ R1)
    {S : Set L} {T : Set M} (hS : ∀ s ∈ S, ∃ hs : s ∈ η, φ ⟨s, hs⟩ ∈ spanIn R1 T) :
    ∀ x ∈ spanIn R0 S, ∃ hx : x ∈ η, φ ⟨x, hx⟩ ∈ spanIn R1 T := by
  refine spanIn_induction _ ⟨η.zero_mem, ?_⟩ ?_ ?_ hS
  · rw [show (⟨0, η.zero_mem⟩ : η) = 0 from rfl, map_zero]; exact Submodule.zero_mem _
  · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨η.add_mem hx hy, ?_⟩
    rw [show (⟨x + y, η.add_mem hx hy⟩ : η) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact Submodule.add_mem _ hx' hy'
  · rintro r hr x ⟨hx, hx'⟩
    refine ⟨η.mul_mem (h0 hr) hx, ?_⟩
    rw [show (⟨r * x, η.mul_mem (h0 hr) hx⟩ : η) = ⟨r, h0 hr⟩ * ⟨x, hx⟩ from rfl, map_mul]
    exact Submodule.smul_mem _ (⟨_, h1 ⟨r, h0 hr⟩ hr⟩ : R1) hx'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.map_mem_spanIn {M : Type u} [Field M] [Algebra Λ M] (φ : L →ₐ[Λ] M)
    {R0 : Subalgebra Λ L} {R1 : Subalgebra Λ M} (h1 : ∀ x ∈ R0, φ x ∈ R1)
    {S : Set L} {T : Set M} (hS : ∀ s ∈ S, φ s ∈ spanIn R1 T) :
    ∀ x ∈ spanIn R0 S, φ x ∈ spanIn R1 T := by
  refine spanIn_induction _ ?_ ?_ ?_ hS
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r hr x hx; rw [map_mul]; exact Submodule.smul_mem _ (⟨_, h1 r hr⟩ : R1) hx

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.not_isUnitIn_map_of_not_isUnitIn {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M] {η : Subalgebra Λ L}
    (ρ : η →ₐ[Λ] M) (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {RY : Subalgebra Λ L} (hle : RY ≤ η)
    (hL : IsLocalSubalgebra RY) (x : η) (hx : (x : L) ∈ RY) (hn : ¬ IsUnitIn RY (x : L)) :
    ¬ IsUnitIn ((RY.comap η.val).map ρ) (ρ x) := by
  rintro ⟨-, hne, ⟨y, hy, hye⟩⟩
  have hy' : ((y : η) : L) ∈ RY := hy
  have hρ : ρ (x * y - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    show ρ x * ρ y - 1 = 0
    rw [show ρ y = (ρ x)⁻¹ from hye, mul_inv_cancel₀ hne, sub_self]
  have hnu : ¬ IsUnitIn η ((x : L) * y - 1) := (hker _).1 hρ
  have hmem : (x : L) * y ∈ RY := RY.mul_mem hx hy'
  rcases hL _ hmem with h | h
  · apply hn
    refine ⟨hx, fun h0 => h.2.1 (by rw [h0, zero_mul]), ?_⟩
    have : (x : L)⁻¹ = y * ((x : L) * y)⁻¹ := by
      have hx0 : (x : L) ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_mul])
      have hy0 : ((y : η) : L) ≠ 0 := fun h0 => h.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [this]; exact RY.mul_mem hy' h.2.2
  · apply hnu
    have h2 : IsUnitIn RY ((x : L) * y - 1) := by
      refine ⟨by rw [← neg_sub]; exact RY.neg_mem h.1, fun h0 => h.2.1 (by rw [← neg_sub, h0, neg_zero]), ?_⟩
      rw [← neg_sub, inv_neg]; exact RY.neg_mem h.2.2
    exact ⟨hle h2.1, h2.2.1, hle h2.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.ideal_subset_of_le_of_dominates [IsDomain Λ] [IsNoetherianRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    {Y : PointSpace Λ KY} (hY : IsNormalVariety Y) {J : IdealSheaf Λ KY} (hJ : IsCoherentIdeal Y J) {Q RY RYA : Subalgebra Λ KY}
    (hQ : IsLocalSubalgebra Q) (hRY : RY ∈ Y) (hRYA : RYA ∈ Y) (hle : RY ≤ Q) (hdom : Dominates Q RYA) : J RY ⊆ J RYA := by
  have hb := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨AY, hAY, hRYs, hAYsub⟩ := VarietyProperties.exists_chart_mem_spec_subset hY hRY
  have hAR : AY ≤ RY := VarietyProperties.le_of_mem_spec hRYs
  obtain ⟨R2, ⟨h2, hd2⟩, -⟩ := hb.centre hQ (hAR.trans hle)
  have heq : R2 = RYA := VarietyProperties.eq_of_dominates_common hb hY (hAYsub h2) hRYA hQ hd2 hdom
  have hAR2 : AY ≤ R2 := VarietyProperties.le_of_mem_spec h2
  have hle2 : RY ≤ R2 := by
    intro x hx
    obtain ⟨-, hloc⟩ := hb.spec_iff.1 hRYs
    obtain ⟨a, ha, b, hbA, hbu, rfl⟩ := hloc.2 x hx
    have hb2 : IsUnitIn R2 b := by
      by_contra hn
      have := hd2.2 ⟨hAR2 hbA, hn⟩
      exact this.2 ⟨hle hbu.1, hbu.2.1, hle hbu.2.2⟩
    rw [div_eq_mul_inv]; exact R2.mul_mem (hAR2 ha) hb2.2.2
  obtain ⟨S, -, -, -, hS⟩ := hJ AY hAY hAYsub
  rw [← heq, hS RY hRYs, hS R2 h2]
  exact spanIn_subset_spanIn_of_le hle2 S

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination
