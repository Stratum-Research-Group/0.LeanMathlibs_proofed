import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def equalizerField (g g' : Ω →ₐ[k] Ω) : IntermediateField k Ω where
  carrier := {x | g x = g' x}
  mul_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; rw [map_mul, map_mul, hx, hy]
  add_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; rw [map_add, map_add, hx, hy]
  algebraMap_mem' := by intro c; simp only [Set.mem_ofPred_eq, AlgHom.commutes]
  inv_mem' := by intro x hx; simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, map_inv₀, hx]

theorem eq_on_adjoinParams_of_algHom (g g' : Ω →ₐ[k] Ω) (K : IntermediateField k Ω) (u : Ω) {m : ℕ} (b : Fin m → Ω)
    (hK : ∀ f ∈ K, g f = g' f) (hu : g u = g' u) (hb : ∀ i, g (b i) = g' (b i)) :
    ∀ f ∈ adjoinParams (adjoinParams K ![u]) b, g f = g' f := by
  have hle : adjoinParams (adjoinParams K ![u]) b ≤ equalizerField g g' := by
    refine sup_le (sup_le (fun f hf => hK f hf) ?_) ?_
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; fin_cases i; exact hu
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hb i
  intro f hf; exact hle hf

theorem eq_on_henselization_of_isometry (g g' : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (hg' : ∀ z, ‖g' z‖ = ‖z‖)
    (F : IntermediateField k Ω) (hF : ∀ f ∈ F, g f = g' f) : ∀ z ∈ henselization (normValuation Ω) F, g z = g' z := by
  intro z hz
  by_contra hne
  have hpos : 0 < ‖g z - g' z‖₊ := by rw [nnnorm_pos]; exact sub_ne_zero.mpr hne
  obtain ⟨c, hc, hlt⟩ := hz.2 _ hpos
  have e1 : g z - g' z = g (z - c) - g' (z - c) := by rw [map_sub, map_sub, hF c hc]; ring
  have hle : ‖g z - g' z‖ ≤ max ‖g (z - c)‖ ‖g' (z - c)‖ := by
    rw [e1, sub_eq_add_neg]
    have := IsUltrametricDist.isNonarchimedean_norm (R := Ω) (g (z - c)) (-(g' (z - c)))
    simp only [norm_neg] at this; exact this
  rw [hg, hg', max_self] at hle
  have hlt' : ‖z - c‖ < ‖g z - g' z‖ := by exact_mod_cast hlt
  linarith

theorem mem_henselization_of_mem (F : IntermediateField k Ω) (f : Ω) (hf : f ∈ F) : f ∈ henselization (normValuation Ω) F := by
  refine ⟨?_, fun ε hε => ⟨f, hf, by simpa using hε⟩⟩
  have := isSeparable_algebraMap (F := F) (K := Ω) ⟨f, hf⟩
  simpa using this

theorem mem_of_mem_valuationChart_ring {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : ∀ f ∈ C.R, f ∈ K' := by
  obtain ⟨B, hB, hRB⟩ := C.aff
  have hBK : ∀ g ∈ B, g ∈ K' := fun g hg => (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  intro f hf
  have hf' : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact div_mem (hBK g hg) (hBK h hh)

theorem isStable_congr {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') {N : ℕ} (a : Fin N → Ω)
    (g g' : Ω ≃ₐ[k] Ω) (h : ∀ f ∈ K', g f = g' f ∧ g.symm f = g'.symm f) (hs : IsStable C a g) : IsStable C a g' := by
  refine ⟨fun f hf => ?_, fun i => ?_⟩
  · rw [← (h f (mem_of_mem_valuationChart_ring C f hf)).1, ← (h f (mem_of_mem_valuationChart_ring C f hf)).2]; exact hs.1 f hf
  · rw [← (h _ (mem_of_mem_valuationChart_ring C _ (C.x_mem i).1)).1]; exact hs.2 i

section
variable (w : Valuation Ω ℝ≥0)

theorem le_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : B ≤ localizationAtCenterSubalgebra w B := fun b hb => ⟨b, hb, 1, one_mem _, map_one w, (div_one b).symm⟩

theorem localizationAtCenter_mono {B B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (h : B ≤ B') : localizationAtCenter w B ⊆ localizationAtCenter w B' := by
  rintro f ⟨g, hg, h', hh, h1, rfl⟩; exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem localizationAtCenter_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : localizationAtCenter w (localizationAtCenterSubalgebra w B) = localizationAtCenter w B := by
  refine Set.Subset.antisymm ?_ (localizationAtCenter_mono w (le_centerSubalgebra w B))
  rintro f ⟨g, ⟨g1, hg1, h1, hh1, w1, rfl⟩, h, ⟨g2, hg2, h2, hh2, w2, rfl⟩, wh, rfl⟩
  have h10 : h1 ≠ 0 := by rintro rfl; simp at w1
  have h20 : h2 ≠ 0 := by rintro rfl; simp at w2
  have wg2 : w g2 = 1 := by rw [map_div₀, w2, div_one] at wh; exact wh
  have g20 : g2 ≠ 0 := by rintro rfl; simp at wg2
  refine ⟨g1 * h2, mul_mem hg1 hh2, h1 * g2, mul_mem hh1 hg2, by rw [map_mul, w1, wg2, one_mul], ?_⟩
  field_simp

theorem localHenselization_centerSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) : localHenselization w (localizationAtCenterSubalgebra w B) = localHenselization w B := by
  have key : ∀ θ : Ω, localizationAtCenter w (localizationAtCenterSubalgebra w B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) = localizationAtCenter w (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) := by
    intro θ
    refine Set.Subset.antisymm ?_ (localizationAtCenter_mono w (sup_le_sup_right (le_centerSubalgebra w B) _))
    have hle : localizationAtCenterSubalgebra w B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ} ≤ localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) :=
      sup_le (fun f hf => localizationAtCenter_mono w le_sup_left hf) (le_sup_right.trans (le_centerSubalgebra w _))
    exact (localizationAtCenter_mono w hle).trans (localizationAtCenter_centerSubalgebra w _).subset
  ext g
  simp only [localHenselization, Set.mem_ofPred_eq]
  have hc : localizationAtCenter w (localizationAtCenterSubalgebra w B) = localizationAtCenter w B := localizationAtCenter_centerSubalgebra w B
  constructor
  · rintro ⟨G, θ₀, θ, hm, hco, h0, he, hd, hθ, hg⟩
    exact ⟨G, θ₀, θ, hm, fun i => hc ▸ hco i, hc ▸ h0, he, hd, hθ, key θ ▸ hg⟩
  · rintro ⟨G, θ₀, θ, hm, hco, h0, he, hd, hθ, hg⟩
    exact ⟨G, θ₀, θ, hm, fun i => hc.symm ▸ hco i, hc.symm ▸ h0, he, hd, hθ, (key θ).symm ▸ hg⟩
end

end BallNormStability

namespace BallNormStability
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem eq_on_adjoinParams_of_algEquiv (g g' : Ω ≃ₐ[k] Ω) (K : IntermediateField k Ω) (u : Ω) {m : ℕ} (b : Fin m → Ω)
    (hK : ∀ f ∈ K, g f = g' f) (hu : g u = g' u) (hb : ∀ i, g (b i) = g' (b i)) :
    ∀ f ∈ adjoinParams (adjoinParams K ![u]) b, g f = g' f :=
  eq_on_adjoinParams_of_algHom (g : Ω →ₐ[k] Ω) (g' : Ω →ₐ[k] Ω) K u b hK hu hb

theorem eq_and_symm_eq_on_adjoinParams_of_parameterFamily {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) (g g' : Ω ≃ₐ[k] Ω)
    (hi : ∀ z, ‖g z‖ = ‖z‖) (hi' : ∀ z, ‖g' z‖ = ‖z‖) (hg : ∀ f ∈ adjoinParams K a, g f = Φ.g f)
    (hg' : ∀ f ∈ adjoinParams K a, g' f = Φ.g f) (u : Ω) {m : ℕ} (b : Fin m → Ω) (gu : g u = u) (gu' : g' u = u)
    (gb : ∀ i, g (b i) = b i) (gb' : ∀ i, g' (b i) = b i) :
    ∀ f ∈ adjoinParams (adjoinParams K ![u]) b, g f = g' f ∧ g.symm f = g'.symm f := by
  have hK : ∀ f ∈ K, f ∈ adjoinParams K a := fun f hf => (le_sup_left : K ≤ adjoinParams K a) hf
  have sym : ∀ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) → (∀ f ∈ adjoinParams K a, h f = Φ.g f) →
      ∀ f ∈ K, h.symm f = Φ.g.symm f := by
    intro h hh hhg f hf
    have hfH : f ∈ henselization (normValuation Ω) (adjoinParams K a) := mem_henselization_of_mem _ f (hK f hf)
    have hy : Φ.g.symm f ∈ henselization (normValuation Ω) (adjoinParams K a) := by
      have : f ∈ Φ.g '' henselization (normValuation Ω) (adjoinParams K a) := by rw [Φ.hens_eq]; exact hfH
      obtain ⟨y, hy, rfl⟩ := this; simpa using hy
    have e := eq_on_henselization_of_isometry h Φ.g hh Φ.iso (adjoinParams K a) hhg _ hy
    rw [AlgEquiv.symm_apply_eq, e, AlgEquiv.apply_symm_apply]
  intro f hf
  refine ⟨eq_on_adjoinParams_of_algEquiv g g' K u b (fun f hf => by rw [hg f (hK f hf), hg' f (hK f hf)]) (by rw [gu, gu'])
    (fun i => by rw [gb, gb']) f hf, ?_⟩
  refine eq_on_adjoinParams_of_algEquiv g.symm g'.symm K u b (fun f hf => by rw [sym g hi hg f hf, sym g' hi' hg' f hf]) ?_ ?_ f hf
  · rw [(AlgEquiv.symm_apply_eq _).mpr gu.symm, (AlgEquiv.symm_apply_eq _).mpr gu'.symm]
  · intro i; rw [(AlgEquiv.symm_apply_eq _).mpr (gb i).symm, (AlgEquiv.symm_apply_eq _).mpr (gb' i).symm]

theorem symm_eq_of_isNormPreservingTorusAction {L z : Set Ω} {N : ℕ} {a : Fin N → Ω} (g g' : Ω ≃ₐ[k] Ω) (hg : IsNormPreservingTorusAction L z a g)
    (hg' : IsNormPreservingTorusAction L z a g') (v : Ω) (hv : v ∈ z) (he : g v = g' v) : g.symm v = g'.symm v := by
  rcases hg.2.2.2 v hv with h0 | ⟨l, hl⟩
  · have h0' : g' v = v := he ▸ h0
    rw [(AlgEquiv.symm_apply_eq _).mpr h0.symm, (AlgEquiv.symm_apply_eq _).mpr h0'.symm]
  · have hl' : g' v = v * (1 + a l) := he ▸ hl
    by_cases hz : 1 + a l = 0
    · have : v = 0 := by
        have : g v = 0 := by rw [hl, hz, mul_zero]
        exact (map_eq_zero_iff g g.injective).mp this
      subst this; simp
    · have key : ∀ h : Ω ≃ₐ[k] Ω, IsNormPreservingTorusAction L z a h → h v = v * (1 + a l) → h.symm v = v / (1 + a l) := by
        intro h hh hv'
        rw [AlgEquiv.symm_apply_eq, map_div₀, hv', map_add, map_one, hh.2.1 l]
        field_simp
      rw [key g hg hl, key g' hg' hl']

theorem eq_and_symm_eq_on_adjoinParams_of_torusAction {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (u : Ω) {m : ℕ} (b : Fin m → Ω)
    (g g' : Ω ≃ₐ[k] Ω) (hg : IsNormPreservingTorusAction (K : Set Ω) (insert u (Set.range b)) a g)
    (hg' : IsNormPreservingTorusAction (K : Set Ω) (insert u (Set.range b)) a g') (hu : g u = g' u) (hb : ∀ i, g (b i) = g' (b i)) :
    ∀ f ∈ adjoinParams (adjoinParams K ![u]) b, g f = g' f ∧ g.symm f = g'.symm f := by
  have fixK : ∀ h : Ω ≃ₐ[k] Ω, IsNormPreservingTorusAction (K : Set Ω) (insert u (Set.range b)) a h → ∀ f ∈ K, h.symm f = f :=
    fun h hh f hf => (AlgEquiv.symm_apply_eq _).mpr (hh.2.2.1 f hf).symm
  intro f hf
  refine ⟨eq_on_adjoinParams_of_algEquiv g g' K u b (fun f hf => by rw [hg.2.2.1 f hf, hg'.2.2.1 f hf]) hu hb f hf, ?_⟩
  refine eq_on_adjoinParams_of_algEquiv g.symm g'.symm K u b (fun f hf => by rw [fixK g hg f hf, fixK g' hg' f hf]) ?_ ?_ f hf
  · exact symm_eq_of_isNormPreservingTorusAction g g' hg hg' u (Set.mem_insert _ _) hu
  · intro i; exact symm_eq_of_isNormPreservingTorusAction g g' hg hg' (b i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩) (hb i)

theorem exists_subalgebra_eq_localHenselization_sup_adjoin (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (K' : IntermediateField k Ω) (R₀ : ValuationChart (normValuation Ω) K')
    {N : ℕ} (a : Fin N → Ω) (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) :
    ∃ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := by
  obtain ⟨C', hC', -⟩ := hP1 K' R₀ N a hGa
  obtain ⟨⟨S, hS, -⟩, -⟩ := hLF (adjoinParams K' a) C'
  exact ⟨S, by rw [hS, hC']; exact localHenselization_centerSubalgebra _ _⟩

end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
