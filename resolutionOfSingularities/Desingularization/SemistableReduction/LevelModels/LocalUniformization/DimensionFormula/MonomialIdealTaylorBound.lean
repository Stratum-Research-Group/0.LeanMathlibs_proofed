import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitsWithCoeffsIn
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialTermNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace UnitsWithCoefficients
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_radical_singleton_of_radical_eq {R : Subalgebra vk.integer K} {πR : Set K} {g m : K} (hg : g ∈ R)
    (hb : radical R πR = radical R {g}) (hm : πR ⊆ radical R {m}) : g ∈ radical R {m} := by
  have h1 : g ∈ radical R πR := by
    rw [hb]; exact ⟨hg, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := h1
  have h2 : g ^ n ∈ radical R {m} := MonomialRadicals.span_radical_singleton_subset R m (Submodule.span_mono hm hn)
  obtain ⟨-, l, hl⟩ := h2
  exact ⟨hg, n * l, by rw [pow_mul]; exact hl⟩

theorem hasCoeffsIn_span_of_mem_span (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {R : Subalgebra vk.integer K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K} (hT : ∀ m ∈ T, HasCoeffsIn (span R {m}) (τ m)) :
    ∀ f ∈ span R T, HasCoeffsIn (span R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro d; exact Submodule.span_mono (Set.singleton_subset_iff.2 hx) (hT x hx d)
  | zero => intro d; rw [map_zero, map_zero]; exact (Submodule.span R T).zero_mem
  | add x y _ _ hx hy =>
    intro d; rw [map_add, map_add]; exact (Submodule.span R T).add_mem (hx d) (hy d)
  | smul a x _ hx =>
    show HasCoeffsIn _ (τ ((a : K) * x))
    rw [map_mul]
    exact hSA.coefIn_mul (hR _ a.2) hx

theorem span_coeff_eq_span (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {R : Subalgebra vk.integer K} {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) {T : Set K}
    (hT : ∀ m ∈ T, HasCoeffsIn (span R {m}) (τ m)) :
    span R {g | ∃ f ∈ span R T, ∃ d, g = coeff d (τ f)} = span R T := by
  apply Set.Subset.antisymm
  · intro x hx
    have : Submodule.span R {g | ∃ f ∈ span R T, ∃ d, g = coeff d (τ f)} ≤ Submodule.span R T := by
      rw [Submodule.span_le]
      rintro g ⟨f, hf, d, rfl⟩
      exact hasCoeffsIn_span_of_mem_span hSA τ hR hT f hf d
    exact this hx
  · intro x hx
    apply Submodule.subset_span
    exact ⟨x, hx, 0, by rw [coeff_zero_eq_constantCoeff_apply, h0]⟩

theorem hasCoeffsIn_of_isLogTranslation (hTP : TaylorMapExistsUnique vk) {R : Subalgebra vk.integer K} {π : IdealSheaf vk K} (hpt : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ₀, h00, hτ₀, hk⟩ := (hTP K π R hpt c).1 1
  have e : τ = τ₀ := (hTP K π R hpt c).2 τ τ₀ h0 h00 (fun i => by rw [hτ.1 i, hτ₀.1 i])
    (fun i => by rw [hτ.2.1 i, hτ₀.2.1 i]) (fun i => by rw [hτ.2.2 i, hτ₀.2.2 i])
  subst e; exact hk R.one_mem

theorem hasCoeffsIn_span_of_mem_monomials (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) {R : Subalgebra vk.integer K} {π : IdealSheaf vk K}
    (hpt : IsPoint R) (c : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTranslation c 1 τ) (hR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {m : K} (hm : m ∈ monomials π R) : HasCoeffsIn (span R {m}) (τ m) := by
  obtain ⟨ϖ, hϖ0, hϖ1, hb⟩ := c.bdry
  have hg : algebraMap k K ϖ ∈ R := R.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  have hcg : HasCoeffsIn (span R {algebraMap k K ϖ}) (τ (algebraMap k K ϖ)) := by
    rw [τ.commutes]
    first
      | (rw [MvPowerSeries.algebraMap_apply]; exact hasCoeffsIn_span_C R _)
      | exact _root_.Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.UnitsWithCoefficients.hasCoeffsIn_span_C R (algebraMap k K ϖ)
      | (rw [MvPowerSeries.algebraMap_apply']; exact _root_.Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.UnitsWithCoefficients.hasCoeffsIn_span_C R _)
  exact hTaylorCoeffSpanOfMemRadical K R hpt τ (algebraMap k K ϖ) m h0 hR hg ((map_ne_zero _).2 hϖ0) hcg hm.1 hm.2.1
    (mem_radical_singleton_of_radical_eq hg hb hm.2.2)

end UnitsWithCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.UnitsWithCoefficients

theorem monomialIdealTaylorBounded (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk)
    (hMod : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hTP : TaylorMapExistsUnique vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk)
    (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) (hGs : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.MonomialIdealTaylorBounded vk := by
  intro K _ _ j F W R T hW hRW hgood hT
  have hpt : IsPoint R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties.isPoint_of_isSeparatedVariety (hMod.var hW).1 hRW
  have hmono : ∀ c : LogCoordinates R (pullback F.X F.π R),
      ∀ τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K, (∀ f, constantCoeff (τ f) = f) →
      IsLogTranslation c 1 τ → (∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) ∧ ∀ m ∈ T, HasCoeffsIn (span R {m}) (τ m) :=
    fun c τ h0 hτ => ⟨hasCoeffsIn_of_isLogTranslation hTP hpt c τ h0 hτ,
      fun m hm => hasCoeffsIn_span_of_mem_monomials hSA hTaylorCoeffSpanOfMemRadical hpt c τ h0 hτ (hasCoeffsIn_of_isLogTranslation hTP hpt c τ h0 hτ) (hT hm)⟩
  refine ⟨?_, ?_⟩
  · intro B hBm
    obtain ⟨c, τ, h0, hτ, hBeq⟩ := hBm
    obtain ⟨hR, hTm⟩ := hmono c τ h0 hτ
    exact hBeq.trans (span_coeff_eq_span hSA τ h0 hR hTm)
  · intro w _ hcen t ht hTt
    obtain ⟨c⟩ := hgood
    obtain ⟨τ, h0, hτ, -⟩ := (hTP K _ R hpt c).1 1
    obtain ⟨hR, hTm⟩ := hmono c τ h0 hτ
    refine ⟨c, τ, h0, hτ, fun f hf => ?_⟩
    have hsn := hGs.isBoundedMulSeminorm_toFun_of_hasCenter hcen
    have hTR : T ⊆ R := fun m hm => (hT hm).1
    show (⨆ d, w.v (coeff d (τ f))) ≤ t
    apply ciSup_le
    intro d
    exact (hGs.span_le hsn hTR ht hTt).1 _ (hasCoeffsIn_span_of_mem_span hSA τ hR hTm f hf d)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
