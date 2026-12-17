import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdaptedToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace HenselizationSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def PointExtendsToHenselization (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (C : ValuationChart w K) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (h : C.R ≤ S), (S : Set Ω) = localHenselization w C.R →
    ∀ π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω, (∀ f : C.R, w (π f - f) < 1) →
    ∃ π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω, (∀ f : S, w (π' f - f) < 1) ∧ π'.comp (Subalgebra.inclusion h) = π

theorem hasParameters_trans {K₁ K₂ : IntermediateField k Ω} {C₁ : ValuationChart w K₁} {C₂ : ValuationChart w K₂}
    {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h₁ : C₁.HasParameters C₂.x C₂.y) (h₂ : C₂.HasParameters x y) :
    C₁.HasParameters x y := by
  obtain ⟨hr1, hc1, hx1, hy1⟩ := h₁
  obtain ⟨hr2, hc2, hx2, hy2⟩ := h₂
  exact ⟨hr1.trans hr2, hc1.trans hc2, fun i => by rw [hx1, hx2]; rfl, fun j => by rw [hy1, hy2]; rfl⟩

theorem exists_boundaryCoord_eq_of_hasParameters {K₁ : IntermediateField k Ω} {C₁ : ValuationChart w K₁} {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω}
    (h : C₁.HasParameters x y) (i : Fin r) : ∃ i', C₁.x i' = x i := by
  obtain ⟨hr, -, hx, -⟩ := h
  exact ⟨Fin.cast hr.symm i, by rw [hx]; rfl⟩

theorem mem_localHenselization_of_isToricRefinement {K L L' : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (C C' : ValuationChart w K) (D : ValuationChart w L)
    (Ĉ Ĉ' : ValuationChart w L') {G : Polynomial Ω} {θ₀ θ : Ω}
    (hD : D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))) (hH : IsHenselRoot w D.R G θ₀ θ)
    (hĈ : Ĉ.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ})) (hT : IsToricRefinement Ĉ Ĉ') (hCC : C.R ≤ C'.R)
    (hx : ∀ j, Ĉ'.x j ∈ C'.R) (hx0 : Ĉ'.x0 ∈ C'.R) : ∀ f ∈ Ĉ'.R, f ∈ localHenselization w (C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) := by
  set B' := C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)
  have hDB : D.R ≤ localizationAtCenterSubalgebra w B' := by
    rw [hD]; exact centerSubalgebra_mono (sup_le_sup_right hCC _)
  have hθ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ} ≤ localizationAtCenterSubalgebra w (B' ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) :=
    le_sup_right.trans (le_centerSubalgebra _)
  have h1 : Ĉ.R ≤ localizationAtCenterSubalgebra w (B' ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) := by
    rw [hĈ]
    refine centerSubalgebra_le_centerSubalgebra (sup_le ?_ hθ)
    exact hDB.trans (centerSubalgebra_mono le_sup_left)
  have h2 : Ĉ'.R ≤ localizationAtCenterSubalgebra w (B' ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) := by
    rw [hT.2.2.2.2.1]
    refine centerSubalgebra_le_centerSubalgebra (sup_le h1 (Algebra.adjoin_le ?_))
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact le_centerSubalgebra _ ((le_sup_left : B' ≤ _) ((le_sup_left : C'.R ≤ B') hx0))
    · exact le_centerSubalgebra _ ((le_sup_left : B' ≤ _) ((le_sup_left : C'.R ≤ B') (hx j)))
  intro f hf
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hH
  exact ⟨G, θ₀, θ, h1', fun i => hDB (h2' i), hDB h3', h4', h5', h6', h2 hf⟩

theorem exists_isInUnitBall_localHenselization (hPt : PointExtendsToHenselization k Ω w) (hL : ChartHenselizationIsLocalIdempotent k Ω w) {K L L' : IntermediateField k Ω} (C : ValuationChart w K) (D : ValuationChart w L)
    (Ĉ : ValuationChart w L') {G : Polynomial Ω} {θ₀ θ : Ω} (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (hH : IsHenselRoot w D.R G θ₀ θ)
    (hĈ : Ĉ.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ})) (hS : (S : Set Ω) = localHenselization w D.R)
    (hxy : Ĉ.HasParameters C.x C.y) (π₀ : Ĉ.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω) (hπ₀ : IsInUnitBall w Ĉ.R Ĉ.x π₀) :
    ∃ π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω, IsInUnitBall w S C.x π ∧ ∀ (f : S) (f' : Ĉ.R), (f : Ω) = f' → π f = π₀ f' := by
  have hĈS : (Ĉ.R : Set Ω) ⊆ localHenselization w D.R := by
    intro f hf
    rw [hĈ] at hf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hH
    have hc : ∀ z ∈ D.R, z ∈ localizationAtCenter w D.R := fun z hz => le_centerSubalgebra _ hz
    exact ⟨G, θ₀, θ, h1, fun i => hc _ (h2 i), hc _ h3, h4, h5, h6, hf⟩
  have hDĈ : D.R ≤ Ĉ.R := by rw [hĈ]; exact le_sup_left.trans (le_centerSubalgebra _)
  have hSĈ : (S : Set Ω) = localHenselization w Ĉ.R := by
    rw [hS]
    refine Set.Subset.antisymm (localHenselization_mono hDĈ) ?_
    obtain ⟨H⟩ := nonempty_henselizationSubalgebra hL D D.centerSubalgebra_ring.symm
    exact H.absorb Ĉ.R hĈS
  have hle : Ĉ.R ≤ S := fun f hf => by
    change f ∈ (S : Set Ω); rw [hS]; exact hĈS hf
  obtain ⟨π, hπ1, hπ2'⟩ := hPt L' Ĉ S hle hSĈ π₀ hπ₀.1
  have hπ2 : ∀ (f : S) (f' : Ĉ.R), (f : Ω) = f' → π f = π₀ f' := by
    intro f f' hff
    have : f = Subalgebra.inclusion hle f' := Subtype.ext hff
    rw [this, ← hπ2']; rfl
  refine ⟨π, ⟨hπ1, fun i f hf => ?_⟩, hπ2⟩
  obtain ⟨i', hi'⟩ := exists_boundaryCoord_eq_of_hasParameters hxy i
  have hmem : C.x i ∈ Ĉ.R := by rw [← hi']; exact (Ĉ.x_mem i').1
  rw [hπ2 f ⟨C.x i, hmem⟩ hf, hf]
  have := hπ₀.2 i' ⟨C.x i, hmem⟩ (by simp [hi'])
  rwa [hi'] at this

end HenselizationSubalgebra
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
