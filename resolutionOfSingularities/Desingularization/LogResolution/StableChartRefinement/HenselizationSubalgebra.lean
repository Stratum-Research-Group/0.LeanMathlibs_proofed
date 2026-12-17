import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionAlgebra
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
namespace LocalHenselization
section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
theorem centerLocalization_centerSubalgebra (B : Subalgebra k Ω) : centerLocalization w (centerSubalgebra w B) = centerLocalization w B := by
  rw [← coe_centerSubalgebra, ← coe_centerSubalgebra, centerSubalgebra_centerSubalgebra]
end
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κg : Subfield Ω}

theorem localHenselization_eq_henselValues (B : Subalgebra k Ω) : localHenselization κg w B = henselValues κg (centerSubring w B) := henselValues.localHenselizationOver_eq κg w B

theorem localHenselization_centerSubalgebra (B : Subalgebra k Ω) : localHenselization κg w (centerSubalgebra w B) = localHenselization κg w B := by
  rw [localHenselization_eq_henselValues, localHenselization_eq_henselValues, centerSubring, centerSubring, centerLocalization_centerSubalgebra]

theorem localHenselization_mono {B B' : Subalgebra k Ω} (h : B ≤ B') : localHenselization κg w B ⊆ localHenselization κg w B' := by
  rw [localHenselization_eq_henselValues, localHenselization_eq_henselValues]; exact henselValues.henselValues_mono (henselValues.centerSubring_mono w h)

theorem ground_subset_centerLocalization_of_mem {B : Subalgebra k Ω} {f : Ω} (hf : f ∈ localHenselization κg w B) : ∀ c ∈ κg, c ∈ centerLocalization w B := by
  rw [localHenselization_eq_henselValues] at hf
  exact fun c hc => (henselValues.mem_centerSubring_iff w B c).1 (hf.1 hc)

theorem mem_localHenselization_of_mem_centerLocalization {B : Subalgebra k Ω} (hκ : ∀ c ∈ κg, c ∈ centerLocalization w B) {f : Ω} (hf : f ∈ centerLocalization w B) :
    f ∈ localHenselization κg w B := by
  rw [localHenselization_eq_henselValues]
  have h : κg.toSubring ≤ centerSubring w B := fun c hc => (henselValues.mem_centerSubring_iff w B c).2 (hκ c hc)
  letI := algebraOfLE h
  exact ⟨h, _, ⟨f, (henselValues.mem_centerSubring_iff w B f).2 hf⟩, IsPresentedFunction.overField_of_isHenselianFunctionWithResidue κg (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _), rfl⟩

theorem mem_localHenselization {B : Subalgebra k Ω} (hκ : ∀ c ∈ κg, c ∈ B) {f : Ω} (hf : f ∈ B) : f ∈ localHenselization κg w B :=
  mem_localHenselization_of_mem_centerLocalization (fun c hc => le_centerSubalgebra B (hκ c hc)) (le_centerSubalgebra B hf)

structure HenselizationSubalgebra (κg : Subfield Ω) (w : Valuation Ω ℝ≥0) (B : Subalgebra k Ω) where
  S : Subalgebra k Ω
  coe : (S : Set Ω) = localHenselization κg w B
  le_one : ∀ f ∈ S, w f ≤ 1
  inv : ∀ f ∈ S, w f = 1 → f⁻¹ ∈ S
  absorb : ∀ B' : Subalgebra k Ω, (B' : Set Ω) ⊆ localHenselization κg w B → localHenselization κg w B' ⊆ localHenselization κg w B
  link : ∀ (lam : κg →+* Ω), (∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κg, ‖lam c - c‖ ≤ ρ) → (∀ c, lam c ∈ localHenselization κg w B) →
    ∀ B' : Subalgebra k Ω, (B' : Set Ω) ⊆ localHenselization κg w B → localHenselization lam.fieldRange w B' ⊆ localHenselization κg w B

theorem nonempty_henselizationSubalgebra (hL : ChartHenselizationClosed k Ω w) {L : IntermediateField k Ω} (D : ValuationChart w L) (hG : D.IsCenterOfFiniteType κg)
    {B : Subalgebra k Ω} (hD : D.R = centerSubalgebra w B) : Nonempty (HenselizationSubalgebra κg w B) := by
  obtain ⟨⟨S, hS, -, h1, h2⟩, h3, h4⟩ := hL κg L D hG
  rw [hD, localHenselization_centerSubalgebra] at hS h3 h4
  exact ⟨⟨S, hS, h1, h2, h3, h4⟩⟩

variable {B : Subalgebra k Ω}

theorem HenselizationSubalgebra.mem_subalgebra_iff (H : HenselizationSubalgebra κg w B) {f : Ω} : f ∈ H.S ↔ f ∈ localHenselization κg w B := by
  rw [← H.coe]; rfl

theorem HenselizationSubalgebra.ground_subset_centerLocalization (H : HenselizationSubalgebra κg w B) : ∀ c ∈ κg, c ∈ centerLocalization w B := ground_subset_centerLocalization_of_mem (H.mem_subalgebra_iff.1 H.S.one_mem)

theorem HenselizationSubalgebra.mem_subalgebra_of_mem_centerLocalization (H : HenselizationSubalgebra κg w B) {f : Ω} (hf : f ∈ centerLocalization w B) : f ∈ H.S := by
  rw [H.mem_subalgebra_iff]; exact mem_localHenselization_of_mem_centerLocalization H.ground_subset_centerLocalization hf

theorem HenselizationSubalgebra.le_subalgebra (H : HenselizationSubalgebra κg w B) : B ≤ H.S := fun _ hf => H.mem_subalgebra_of_mem_centerLocalization (le_centerSubalgebra B hf)

theorem HenselizationSubalgebra.div_mem (H : HenselizationSubalgebra κg w B) {p q : Ω} (hp : p ∈ H.S) (hq : q ∈ H.S) (h1 : w q = 1) : p / q ∈ H.S := by
  rw [div_eq_mul_inv]; exact mul_mem hp (H.inv q hq h1)

theorem HenselizationSubalgebra.map_mem_of_mem_centerLocalization (H : HenselizationSubalgebra κg w B) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, w (g z) = w z) {B' : Subalgebra k Ω}
    (hB' : ∀ f ∈ B', g f ∈ H.S) {f : Ω} (hf : f ∈ centerLocalization w B') : g f ∈ H.S := by
  obtain ⟨p, hp, q, hq, h1, rfl⟩ := hf
  rw [map_div₀]; exact H.div_mem (hB' p hp) (hB' q hq) (by rw [hg, h1])

variable [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem HenselizationSubalgebra.map_mem_localHenselization (H : HenselizationSubalgebra κg (normValuation Ω) B) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, normValuation Ω (g z) = normValuation Ω z) (hl : IsUniformlyNearId κg g)
    {B₀ : Subalgebra k Ω} (hB : ∀ f ∈ B₀, g f ∈ H.S) {f : Ω} (hf : f ∈ localHenselization κg (normValuation Ω) B₀) :
    g f ∈ localHenselization κg (normValuation Ω) B := by
  let gr : Ω →+* Ω := (g : Ω ≃+* Ω)
  let lam : κg →+* Ω := gr.comp κg.subtype
  have hgn : ∀ z, ‖g z‖ = ‖z‖ := fun z => congrArg NNReal.toReal (hg z)
  have hc : ∀ z ∈ centerLocalization (normValuation Ω) B₀, g z ∈ H.S := fun z hz => H.map_mem_of_mem_centerLocalization g hg hB hz
  have hlam : ∀ c, lam c ∈ H.S := fun c => hc _ (ground_subset_centerLocalization_of_mem hf _ c.2)
  refine H.link lam (hl.imp fun ρ hρ => ⟨hρ.1, fun c => hρ.2 c c.2⟩) (fun c => H.mem_subalgebra_iff.1 (hlam c)) H.S
    (by rw [H.coe]) ?_
  rw [localHenselization_eq_henselValues] at hf ⊢
  refine henselValues.image_henselValues_subset (fun x hx => ?_) gr hgn (κ' := lam.fieldRange) (fun c hc => ⟨⟨c, hc⟩, rfl⟩)
    (fun x hx => (henselValues.mem_centerSubring_iff _ _ _).2 (le_centerSubalgebra _ (hc x ((henselValues.mem_centerSubring_iff _ _ _).1 hx)))) (fun x hx => ?_) ⟨f, hf, rfl⟩
  · rw [← hgn]; exact_mod_cast H.le_one _ (hc x ((henselValues.mem_centerSubring_iff _ _ _).1 hx))
  · obtain ⟨c, rfl⟩ := hx
    exact (henselValues.mem_centerSubring_iff _ _ _).2 (le_centerSubalgebra _ (hlam c))

theorem HenselizationSubalgebra.map_mem_localHenselization_self (H : HenselizationSubalgebra κg (normValuation Ω) B) (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, normValuation Ω (g z) = normValuation Ω z) (hl : IsUniformlyNearId κg g)
    (hB : ∀ f ∈ B, g f ∈ H.S) {f : Ω} (hf : f ∈ localHenselization κg (normValuation Ω) B) : g f ∈ localHenselization κg (normValuation Ω) B :=
  H.map_mem_localHenselization g hg hl hB hf

omit [CompleteSpace Ω] in
theorem henselizationOver_subset_closure (w : Valuation Ω ℝ≥0) (F : IntermediateField k Ω) : henselizationOver κg w F ⊆ closure (F : Set Ω) := by
  rintro x ⟨S, y, j, hy, rfl⟩
  exact hy.1 j

theorem localHenselization_subset_closure (hB : ∀ f ∈ B, ‖f‖ ≤ 1) (L : IntermediateField k Ω) (hL : ∀ f ∈ B, f ∈ L) :
    localHenselization κg (normValuation Ω) B ⊆ closure (L : Set Ω) := by
  rw [localHenselization_eq_henselValues]
  refine henselValues.henselValues_subset_closure (fun x hx => ?_) L.toSubfield fun x hx => ?_
  · obtain ⟨a, ha, b, hb, h1, rfl⟩ := (henselValues.mem_centerSubring_iff _ _ _).1 hx
    rw [norm_div, show ‖b‖ = 1 from congrArg NNReal.toReal h1, div_one]; exact hB a ha
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := (henselValues.mem_centerSubring_iff _ _ _).1 hx
    exact div_mem (hL a ha) (hL b hb)

end LocalHenselization
end Desingularization.LogResolution.PushedBall
