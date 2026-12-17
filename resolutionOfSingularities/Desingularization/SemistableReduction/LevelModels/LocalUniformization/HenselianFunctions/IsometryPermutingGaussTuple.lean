import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem eqOn_localHenselization_of_eqOn {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) {g g' : Ω ≃ₐ[k] Ω}
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖) (hB : ∀ f ∈ B, g f = g' f) :
    ∀ y ∈ localHenselization (normValuation Ω) B, g y = g' y := by
  have hc : ∀ y ∈ localizationAtCenter (normValuation Ω) B, g y = g' y := by
    rintro _ ⟨p, hp, q, hq, -, rfl⟩
    rw [map_div₀, map_div₀, hB p hp, hB q hq]
  have hc1 : ∀ y ∈ localizationAtCenter (normValuation Ω) B, normValuation Ω y ≤ 1 := by
    rintro _ ⟨p, hp, q, hq, h1, rfl⟩
    rw [map_div₀, h1, div_one]
    change ‖p‖₊ ≤ 1
    exact_mod_cast hB1 p hp
  rintro y ⟨G, θ₀, θ, hm, hco, h0, he, hd, hθ, hy⟩
  let gr : Ω →+* Ω := (g : Ω ≃+* Ω)
  let gr' : Ω →+* Ω := (g' : Ω ≃+* Ω)
  have hGm : G.map gr = G.map gr' := by
    ext i
    rw [coeff_map, coeff_map]
    exact hc _ (hco i)
  have hθeq : g θ = g' θ := by
    by_contra hne
    have hroot : (G.map gr).eval (g θ) = 0 := by
      have := HenselizationSubalgebra.map_eval_eq_eval_map gr G θ
      rw [he, map_zero] at this
      exact this.symm
    have hroot' : (G.map gr).eval (g' θ) = 0 := by
      have := HenselizationSubalgebra.map_eval_eq_eval_map gr' G θ
      rw [he, map_zero, ← hGm] at this
      exact this.symm
    have hd' : normValuation Ω ((derivative (G.map gr)).eval (g θ)) = 1 := by
      rw [derivative_map]
      have : ((derivative G).map gr).eval (g θ) = g ((derivative G).eval θ) :=
        (HenselizationSubalgebra.map_eval_eq_eval_map gr _ θ).symm
      rw [this, normValuation_apply_eq_of_isometry hg, hd]
    have hc' : ∀ i, normValuation Ω ((G.map gr).coeff i) ≤ 1 := fun i => by
      rw [coeff_map]
      change normValuation Ω (g (G.coeff i)) ≤ 1
      rw [normValuation_apply_eq_of_isometry hg]
      exact hc1 _ (hco i)
    have h1 := PrimitiveHenselRoot.valuation_sub_eq_one_of_roots (w := normValuation Ω) (hm.map gr) hc' hroot hd' hroot' (Ne.symm hne)
    have e1 : g' θ - g θ = g' (θ - θ₀) - g (θ - θ₀) := by
      rw [map_sub, map_sub, hc θ₀ h0]
      ring
    have h2 : normValuation Ω (g' θ - g θ) < 1 := by
      rw [e1]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [normValuation_apply_eq_of_isometry hg', normValuation_apply_eq_of_isometry hg, max_self]
      exact hθ
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hle : B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) {θ} ≤ AlgHom.equalizer ((g : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
      ((g' : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) := by
    refine sup_le (fun f hf => hB f hf) (Algebra.adjoin_le ?_)
    rintro _ rfl
    exact hθeq
  obtain ⟨p, hp, q, hq, -, rfl⟩ := hy
  have ep : g p = g' p := hle hp
  have eq : g q = g' q := hle hq
  rw [map_div₀, map_div₀, ep, eq]

theorem isStableUnder_congr {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (H : HenselizationSubalgebra.HenselizationSubalgebra (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) {g g' : Ω ≃ₐ[k] Ω}
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖)
    (hB : ∀ f ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a), g f = g' f) (h : IsStableUnder C a g) : IsStableUnder C a g' := by
  have hB1 : ∀ f ∈ C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a), ‖f‖ ≤ 1 := fun f hf => by
    have := H.le_one f (H.le hf)
    change ‖f‖₊ ≤ 1 at this
    exact_mod_cast this
  have hag := eqOn_localHenselization_of_eqOn hB1 hg hg' hB
  refine ⟨?_, fun i => ?_⟩
  · exact (Set.image_congr fun y hy => (hag y hy).symm).trans h.1
  · rw [← hB _ ((le_sup_left : C.R ≤ _) (C.x_mem i).1)]
    exact h.2 i

theorem mem_adjoinParams (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinParams K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_isometry_permuting_isGaussTuple (hB : IsLargeExtension k Ω) (K : IntermediateField k Ω) (hK : Algebra.EssFiniteType k K) {N : ℕ}
    {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) K.val a 1) (e : Fin N ≃ Fin N) :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ z, ‖σ z‖ = ‖z‖) ∧ (∀ f ∈ K, σ f = f) ∧ ∀ i, σ (a i) = a (e i) := by
  obtain ⟨ψ, h1, h2, h3⟩ := AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) le_rfl
    (ρ := 1) (fun _ => one_pos) hG (φ := K.val) (fun x => rfl) (ApproximableElements.isGaussTuple_comp_perm hG e)
  obtain ⟨j, hj, hjψ⟩ := hB.ext (adjoinParams K a) (AbsorbingWords.ExtendedAction.trdeg_adjoinParams_lt_countable_cardinal K a hK) ψ h3
  refine ⟨j, hj, fun f hf => ?_, fun i => ?_⟩
  · have := hjψ (inclusion le_sup_left ⟨f, hf⟩)
    rw [h1] at this
    exact this
  · have := hjψ ⟨a i, mem_adjoinParams K a i⟩
    rw [h2] at this
    exact this

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
