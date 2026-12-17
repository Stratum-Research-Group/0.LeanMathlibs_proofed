import Desingularization.SemistableReduction.StableCharts.ToricRefinementLift
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.Charts
namespace LocalHenselizationToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def PointExtendsToHenselization (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : Prop :=
  ∀ (K : IntermediateField k Ω) (C : MonomialChart w K) (S : Subalgebra k Ω) (h : C.R ≤ S), (S : Set Ω) = localHenselization w C.R →
    ∀ π : C.R →ₐ[k] Ω, (∀ f : C.R, w (π f - f) < 1) →
    ∃ π' : S →ₐ[k] Ω, (∀ f : S, w (π' f - f) < 1) ∧ π'.comp (Subalgebra.inclusion h) = π

theorem hasParameters_trans {K₁ K₂ : IntermediateField k Ω} {C₁ : MonomialChart w K₁} {C₂ : MonomialChart w K₂}
    {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} (h₁ : C₁.HasParameters C₂.x C₂.y) (h₂ : C₂.HasParameters x y) :
    C₁.HasParameters x y := by
  obtain ⟨hr1, hc1, hx1, hy1⟩ := h₁
  obtain ⟨hr2, hc2, hx2, hy2⟩ := h₂
  exact ⟨hr1.trans hr2, hc1.trans hc2, fun i => by rw [hx1, hx2]; rfl, fun j => by rw [hy1, hy2]; rfl⟩

theorem exists_monomialCoordinates_eq_of_hasParameters {K₁ : IntermediateField k Ω} {C₁ : MonomialChart w K₁} {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω}
    (h : C₁.HasParameters x y) (i : Fin r) : ∃ i', C₁.x i' = x i := by
  obtain ⟨hr, -, hx, -⟩ := h
  exact ⟨Fin.cast hr.symm i, by rw [hx]; rfl⟩

theorem mem_localHenselization_of_isToricRefinement {K L L' : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (C C' : MonomialChart w K) (D : MonomialChart w L)
    (Ĉ Ĉ' : MonomialChart w L') {G : Polynomial Ω} {θ₀ θ : Ω}
    (hD : D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a))) (hH : IsHenselianRoot w D.R G θ₀ θ)
    (hĈ : Ĉ.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin k {θ})) (hT : IsToricRefinement Ĉ Ĉ') (hCC : C.R ≤ C'.R)
    (hx : ∀ j, Ĉ'.x j ∈ C'.R) : ∀ f ∈ Ĉ'.R, f ∈ localHenselization w (C'.R ⊔ Algebra.adjoin k (Set.range a)) := by
  set B' := C'.R ⊔ Algebra.adjoin k (Set.range a)
  have hDB : D.R ≤ localizationAtCenterSubalgebra w B' := by
    rw [hD]; exact localizationAtCenterSubalgebra_mono (sup_le_sup_right hCC _)
  have hθ : Algebra.adjoin k {θ} ≤ localizationAtCenterSubalgebra w (B' ⊔ Algebra.adjoin k {θ}) := le_sup_right.trans (le_localizationAtCenterSubalgebra _)
  have h1 : Ĉ.R ≤ localizationAtCenterSubalgebra w (B' ⊔ Algebra.adjoin k {θ}) := by
    rw [hĈ]
    refine localizationAtCenterSubalgebra_le_of_le (sup_le ?_ hθ)
    exact hDB.trans (localizationAtCenterSubalgebra_mono le_sup_left)
  have h2 : Ĉ'.R ≤ localizationAtCenterSubalgebra w (B' ⊔ Algebra.adjoin k {θ}) := by
    rw [hT.2.2.2.2]
    refine localizationAtCenterSubalgebra_le_of_le (sup_le h1 (Algebra.adjoin_le ?_))
    rintro _ ⟨j, rfl⟩
    exact le_localizationAtCenterSubalgebra _ ((le_sup_left : B' ≤ _) ((le_sup_left : C'.R ≤ B') (hx j)))
  intro f hf
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hH
  exact ⟨G, θ₀, θ, h1', fun i => hDB (h2' i), hDB h3', h4', h5', h6', h2 hf⟩

theorem exists_inUnitBall_extension (hPt : PointExtendsToHenselization k Ω w) (hL : ChartHenselizationClosed k Ω w) {K L L' : IntermediateField k Ω} (C : MonomialChart w K) (D : MonomialChart w L)
    (Ĉ : MonomialChart w L') {G : Polynomial Ω} {θ₀ θ : Ω} (S : Subalgebra k Ω) (hH : IsHenselianRoot w D.R G θ₀ θ)
    (hĈ : Ĉ.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin k {θ})) (hS : (S : Set Ω) = localHenselization w D.R)
    (hxy : Ĉ.HasParameters C.x C.y) (π₀ : Ĉ.R →ₐ[k] Ω) (hπ₀ : InUnitBall w Ĉ.R Ĉ.x π₀) :
    ∃ π : S →ₐ[k] Ω, InUnitBall w S C.x π ∧ ∀ (f : S) (f' : Ĉ.R), (f : Ω) = f' → π f = π₀ f' := by
  have hĈS : (Ĉ.R : Set Ω) ⊆ localHenselization w D.R := by
    intro f hf
    rw [hĈ] at hf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hH
    have hc : ∀ z ∈ D.R, z ∈ localizationSetAtCenter w D.R := fun z hz => le_localizationAtCenterSubalgebra _ hz
    exact ⟨G, θ₀, θ, h1, fun i => hc _ (h2 i), hc _ h3, h4, h5, h6, hf⟩
  have hDĈ : D.R ≤ Ĉ.R := by rw [hĈ]; exact le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hSĈ : (S : Set Ω) = localHenselization w Ĉ.R := by
    rw [hS]
    refine Set.Subset.antisymm (localHenselization_mono hDĈ) ?_
    obtain ⟨H⟩ := nonempty_henselizationSubalgebra hL D D.localizationAtCenterSubalgebra_localRing.symm
    exact H.absorb Ĉ.R hĈS
  have hle : Ĉ.R ≤ S := fun f hf => by
    change f ∈ (S : Set Ω); rw [hS]; exact hĈS hf
  obtain ⟨π, hπ1, hπ2'⟩ := hPt L' Ĉ S hle hSĈ π₀ hπ₀.1
  have hπ2 : ∀ (f : S) (f' : Ĉ.R), (f : Ω) = f' → π f = π₀ f' := by
    intro f f' hff
    have : f = Subalgebra.inclusion hle f' := Subtype.ext hff
    rw [this, ← hπ2']; rfl
  refine ⟨π, ⟨hπ1, fun i f hf => ?_⟩, hπ2⟩
  obtain ⟨i', hi'⟩ := exists_monomialCoordinates_eq_of_hasParameters hxy i
  have hmem : C.x i ∈ Ĉ.R := by rw [← hi']; exact (Ĉ.x_mem i').1
  rw [hπ2 f ⟨C.x i, hmem⟩ hf, hf]
  have := hπ₀.2 i' ⟨C.x i, hmem⟩ (by simp [hi'])
  rwa [hi'] at this

end LocalHenselizationToricRefinement
end Desingularization.SemistableReduction.FormalFlows
