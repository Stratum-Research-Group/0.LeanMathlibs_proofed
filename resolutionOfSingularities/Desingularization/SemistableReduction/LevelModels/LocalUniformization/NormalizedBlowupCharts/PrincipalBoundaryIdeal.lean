import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizationLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationLocalization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isIntegral_map (hb : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {C : Subalgebra vk.integer K} {C' : Subalgebra vk.integer K'}
    (hC : ∀ x ∈ C, i x ∈ C') {x : K} (hx : IsIntegral C x) : IsIntegral C' (i x) := by
  refine hb.normal_val.2 fun O hO hCO => ?_
  have hO0 : IsValuationSubalgebra (O.comap (i.restrictScalars vk.integer)) := fun y => by
    rcases hO (i y) with h | h
    · exact Or.inl h
    · right
      show i y⁻¹ ∈ O
      rw [map_inv₀]
      exact h
  exact hb.normal_val.1 hx (O.comap (i.restrictScalars vk.integer)) hO0 fun y hy => hCO (hC y hy)

theorem map_mem_normalization (hb : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {C : Subalgebra vk.integer K} {C' : Subalgebra vk.integer K'}
    (hC : ∀ x ∈ C, i x ∈ C') {x : K} (hx : x ∈ GlobalPrincipalization.normalization C) : i x ∈ GlobalPrincipalization.normalization C' :=
  mem_normalization.2 (isIntegral_map hb i hC (mem_normalization.1 hx))
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_span_of_le {R₀ R : Subalgebra vk.integer K} (h : R₀ ≤ R) (S : Set K) :
    span R (span R₀ S) = span R S := by
  unfold span
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul r x _ a =>
      have : ((⟨(r : K), h r.2⟩ : R) • x) ∈ Submodule.span R S := Submodule.smul_mem _ _ a
      exact this
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_boundaryIdeal_eq_span_singleton (L : CubeTowers.AlgebraicLemmas vk) (A : LocalizedFrame vk) {s : IdealSheaf vk A.K} {R : Subalgebra vk.integer A.K} (hR : R ∈ normalizedBlowup A.variety s) :
    ∃ p : A.K, ∀ S : Subalgebra vk.integer A.K, IsLocalSubalgebra S → Dominates S R → A.boundaryIdeal S = span S {p} := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  obtain ⟨p, hp⟩ := A.pp R₀ hR₀
  refine ⟨p, fun S hS hSR => ?_⟩
  have hd' : Dominates S R₀ := ⟨hd.1.trans hSR.1, hd.2.trans hSR.2⟩
  show pullback A.F.X A.F.π S = _
  rw [L.idls.pull_at A.F.var hR₀ hS hd', hp, span_span_of_le hd'.1]
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationLocalization
