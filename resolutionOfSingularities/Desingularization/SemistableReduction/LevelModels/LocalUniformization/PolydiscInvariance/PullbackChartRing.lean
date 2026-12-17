import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IndependentValuesAndResidues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PartialDerivativeOption
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormOfAlgebraMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

theorem aeval_mem_of_coeff_le_one {k A : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [CommRing A] [Algebra k A] (S : Subalgebra vk.integer A) {ι : Type}
    (t : ι → A) (ht : ∀ i, t i ∈ S) (p : MvPolynomial ι k) (hp : ∀ d, vk (p.coeff d) ≤ 1) : aeval t p ∈ S := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (ht i) _)
  exact S.algebraMap_mem (⟨p.coeff d, hp d⟩ : vk.integer)

theorem isPrimitive_rename {k : Type u} [Field k] {vk : Valuation k NNReal} {σ τ : Type} (e : σ ≃ τ) {p : MvPolynomial σ k}
    (hp : IsPrimitive vk p) : IsPrimitive vk (rename e p) := by
  have h : ∀ m : τ →₀ ℕ, (rename e p).coeff m = p.coeff (m.mapDomain e.symm) := by
    intro m
    have hm : m = (m.mapDomain e.symm).mapDomain e := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    conv_lhs => rw [hm]
    exact coeff_rename_mapDomain e e.injective p _
  refine ⟨fun m => by rw [h]; exact hp.1 _, ?_⟩
  obtain ⟨m, hm⟩ := hp.2
  exact ⟨m.mapDomain e, by rw [coeff_rename_mapDomain e e.injective]; exact hm⟩

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

def pullbackSubalgebra (P : K →ₐ[k] Ω) (S : Subalgebra (groundValuationRing k (normValuation Ω)) Ω) : Subalgebra vk.integer K :=
  Algebra.adjoin vk.integer {f | P f ∈ S}

theorem mem_pullbackSubalgebra (hc : ∀ c : k, normValuation Ω (algebraMap k Ω c) = vk c) (S : Subalgebra (groundValuationRing k (normValuation Ω)) Ω) {f : K} :
    f ∈ pullbackSubalgebra (vk := vk) P S ↔ P f ∈ S := by
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap r =>
      have hr : normValuation Ω (algebraMap k Ω r.1) ≤ 1 := by rw [hc]; exact r.2
      have : P (algebraMap vk.integer K r) = algebraMap (groundValuationRing k (normValuation Ω)) Ω ⟨r.1, hr⟩ := P.commutes r.1
      rw [this]; exact S.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · intro hf; exact Algebra.subset_adjoin hf

def pullbackChartRing (P : K →ₐ[k] Ω) (C' : ValuationChart (normValuation Ω) L) : Subalgebra vk.integer K := pullbackSubalgebra P C'.R

theorem exists_apply_eq_of_mem_ring (hL : IsImageField P L) (C' : ValuationChart (normValuation Ω) L) {z : Ω} (hz : z ∈ C'.R) : ∃ f, P f = z :=
  (hL z).1 (mem_field_of_mem_ring C' z hz)

theorem apply_partialInv_of_mem_ring (hL : IsImageField P L) (C' : ValuationChart (normValuation Ω) L) {z : Ω} (hz : z ∈ C'.R) : P (partialInv P z) = z :=
  apply_partialInv_of_exists_eq P (exists_apply_eq_of_mem_ring hL C' hz)

section
variable (hc : ∀ c : k, normValuation Ω (algebraMap k Ω c) = vk c)
include hc

theorem mem_pullbackChartRing (C' : ValuationChart (normValuation Ω) L) {f : K} : f ∈ pullbackChartRing (vk := vk) P C' ↔ P f ∈ C'.R := mem_pullbackSubalgebra hc C'.R

theorem partialInv_mem_pullbackChartRing (hL : IsImageField P L) (C' : ValuationChart (normValuation Ω) L) {z : Ω} (hz : z ∈ C'.R) : partialInv P z ∈ pullbackChartRing (vk := vk) P C' := by
  rw [mem_pullbackChartRing hc, apply_partialInv_of_mem_ring hL C' hz]; exact hz

theorem isUnitIn_pullbackChartRing_iff (C' : ValuationChart (normValuation Ω) L) {f : K} (hf : f ∈ pullbackChartRing (vk := vk) P C') : IsUnitIn (pullbackChartRing (vk := vk) P C') f ↔ normValuation Ω (P f) = 1 := by
  have hf0 := hf
  rw [mem_pullbackChartRing hc] at hf
  constructor
  · rintro ⟨-, h0, hi⟩
    rw [mem_pullbackChartRing hc, map_inv₀] at hi
    exact eq_one_of_inv_mem_ring C' hf hi (by simpa using h0)
  · intro h1
    have h0 : P f ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
    refine ⟨hf0, fun h => h0 (by rw [h, map_zero]), ?_⟩
    rw [mem_pullbackChartRing hc, map_inv₀]; exact inv_mem_ring_of_eq_one C' _ hf h1

theorem mem_nonunitsIn_pullbackChartRing_iff (C' : ValuationChart (normValuation Ω) L) {f : K} : f ∈ nonunitsIn (pullbackChartRing (vk := vk) P C') ↔ f ∈ pullbackChartRing (vk := vk) P C' ∧ normValuation Ω (P f) < 1 := by
  constructor
  · rintro ⟨hf, hu⟩
    refine ⟨hf, lt_of_le_of_ne (le_one_of_mem_ring C' _ ((mem_pullbackChartRing hc C').1 hf)) fun h => hu ((isUnitIn_pullbackChartRing_iff hc C' hf).2 h)⟩
  · rintro ⟨hf, hl⟩
    exact ⟨hf, fun hu => absurd ((isUnitIn_pullbackChartRing_iff hc C' hf).1 hu) (ne_of_lt hl)⟩
end

theorem hasCenter_pullbackChartRing (hP : IsIsometricEmbedding η P) (C' : ValuationChart (normValuation Ω) L) : η.HasCenter (pullbackChartRing (vk := vk) P C') := by
  have hc := hP.normValuation_algebraMap
  refine ⟨by rw [hP.1]; exact le_top, fun f hf => ⟨?_, ?_⟩⟩
  · rw [toFun_eq_normValuation_of_isIsometricEmbedding hP]; exact_mod_cast le_one_of_mem_ring C' _ ((mem_pullbackChartRing hc C').1 hf)
  · rw [toFun_eq_normValuation_of_isIsometricEmbedding hP, isUnitIn_pullbackChartRing_iff hc C' hf]
    constructor
    · intro h h'; rw [h'] at h; simp at h
    · intro h
      have := le_one_of_mem_ring C' _ ((mem_pullbackChartRing hc C').1 hf)
      exact_mod_cast lt_of_le_of_ne this h
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
