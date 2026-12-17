import Desingularization.LogResolution.ThickLocalUniformization.IdentityPrinciple
import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesDescent
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [Algebra k Ω]

theorem exists_finset_of_mem_localHenselizationOver [IsAlgClosed Ω] (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (hw : ∀ x, (w x : ℝ) = ‖x‖) (B : Subalgebra k Ω)
    (hB : ∀ x ∈ B, ‖x‖ ≤ 1) (z : Ω) (hz : z ∈ localHenselizationOver κ w B) :
    ∃ (U : Finset Ω) (z₀ : Ω), z₀ ∈ U ∧ (↑U : Set Ω) ⊆ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B ∧ ‖z - z₀‖ < 1 ∧
      ∀ (A : Subring Ω) (h : κ.toSubring ≤ A) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), letI := algebraOfLE h
        ∃ F : (A →+* Ω) → Ω, IsPresentedFunctionWithResidue κ (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F A.subtype = z := by
  rw [localHenselizationOver_eq] at hz
  obtain ⟨U, z₀, h1, h2, h3, h4⟩ := henselValuesExtendToSubrings Ω κ _ (isValuationLocal_centerSubring w hw B hB).le z hz
  exact ⟨U, z₀, h1, fun x hx => (mem_centerSubring_iff w B x).1 (h2 hx), h3, h4⟩

omit [IsUltrametricDist Ω] [CompleteSpace Ω] in
theorem exists_polynomial_eval_of_mem_sup_adjoin (B : Subalgebra k Ω) (c : Ω) {g : Ω} (hg : g ∈ B ⊔ Algebra.adjoin k {c}) :
    ∃ G : Polynomial Ω, (∀ i, G.coeff i ∈ B) ∧ g = G.eval c := by
  rw [← Algebra.adjoin_eq B, ← Algebra.adjoin_union] at hg
  have : ∃ G : Polynomial B, g = Polynomial.aeval c G := by
    induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨Polynomial.C ⟨x, hx⟩, by simp⟩
      · exact ⟨Polynomial.X, by simpa using hx⟩
    | algebraMap r => exact ⟨Polynomial.C ⟨_, B.algebraMap_mem r⟩, by simp⟩
    | add x y _ _ hx hy => obtain ⟨G, rfl⟩ := hx; obtain ⟨G', rfl⟩ := hy; exact ⟨G + G', by simp⟩
    | mul x y _ _ hx hy => obtain ⟨G, rfl⟩ := hx; obtain ⟨G', rfl⟩ := hy; exact ⟨G * G', by simp⟩
  obtain ⟨G, rfl⟩ := this
  exact ⟨G.map (algebraMap B Ω), fun i => by rw [Polynomial.coeff_map]; exact (G.coeff i).2,
    (Polynomial.eval_map_algebraMap G c).symm⟩

theorem mem_localHenselizationOver_of_mem_sup_adjoin (κ L : Subfield Ω) (w : Valuation Ω ℝ≥0) (hw : ∀ x, (w x : ℝ) = ‖x‖) (B : Subalgebra k Ω)
    (hB : ∀ x ∈ B, ‖x‖ ≤ 1) (hκ : κ.toSubring ≤ centerSubring w B) (hBL : ∀ x ∈ B, x ∈ L) (c : Ω) (hc : ‖c‖ ≤ 1)
    (hG : ∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ L) → ∀ i, ‖P.coeff i‖ ≤ ‖P.eval c‖)
    (S : Set Ω) (hS : S.Infinite) (hSB : S ⊆ B) (hS2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ‖s - s'‖ = 1)
    {f : Ω} (hf : f ∈ localHenselizationOver κ w (B ⊔ Algebra.adjoin k {c})) (hcl : f ∈ closure (L : Set Ω)) : f ∈ localHenselizationOver κ w B := by
  rw [localHenselizationOver_eq] at hf ⊢
  have hle : ∀ x ∈ B, x ∈ centerSubring w B := fun x hx =>
    (mem_centerSubring_iff w B x).2 ⟨x, hx, 1, B.one_mem, map_one w, by simp⟩
  refine henselValuesDescendFromGaussExtension Ω κ L _ _ hκ (isValuationLocal_centerSubring w hw B hB) (fun x hx => ?_) c hG hc (fun x hx => ?_) S hS
    (fun s hs => hle s (hSB hs)) hS2 f hf hcl
  · obtain ⟨g, hg, h, hh, -, rfl⟩ := (mem_centerSubring_iff w B x).1 hx
    exact L.div_mem (hBL g hg) (hBL h hh)
  · obtain ⟨g, hg, h, hh, h1, rfl⟩ := (mem_centerSubring_iff w _ x).1 hx
    obtain ⟨G, hGc, rfl⟩ := exists_polynomial_eval_of_mem_sup_adjoin B c hg
    obtain ⟨H, hHc, rfl⟩ := exists_polynomial_eval_of_mem_sup_adjoin B c hh
    exact ⟨G, H, fun i => hle _ (hGc i), fun i => hle _ (hHc i), by rw [← hw, h1]; rfl, rfl⟩

theorem exists_ringHom_closure_of_henselValues [IsAlgClosed Ω] (κ : Subfield Ω) {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e) (A : Subring Ω)
    (h : κ.toSubring ≤ A) (hA : ∀ x ∈ A, ‖x‖ ≤ 1) (hid : IdentityPrinciple κ A h) (g : Ω →+* Ω) (Hs : Set Ω)
    (hHs : ∀ x ∈ Hs, g x ∈ henselValues κ A) (ρ : ℝ) (hρ : ρ < 1) (hg : ∀ c : κ, ‖g c - c‖ ≤ ρ)
    (hs : ∀ b, g (t.s b) - t.s b ∈ henselValues κ A) (χ : A →+* Ω) (hχ : IsAdmissible (normLtOneIdeal A) χ) : letI := algebraOfLE h
    ∃ Γ : Algebra.adjoin κ Hs →+* Ω, (∀ d : Algebra.adjoin κ Hs, (∃ F, IsHenselFunction κ (normLtOneIdeal A) F ∧ F A.subtype = g d) ∧
        ∀ F, IsHenselFunction κ (normLtOneIdeal A) F → F A.subtype = g d → F χ = Γ d) ∧
      ∃ ρ' : ℝ, ρ' < 1 ∧ ∀ c : κ, ‖Γ (algebraMap κ _ c) - χ ⟨c, h c.2⟩‖ ≤ ρ' := by
  obtain ⟨Γ, h1, σ, -, -, ρ', h2, h3⟩ := existsTwistedRingHomOfHenselValues Ω κ p e t A h hA hid (Algebra.adjoin κ Hs)
    (Subtype.val ⁻¹' Hs) (Algebra.adjoin_adjoin_coe_preimage) (g.comp (Algebra.adjoin κ Hs).val.toRingHom)
    (fun d hd => hHs _ hd)
    ⟨fun b => g (t.s b) - t.s b, fun b => ⟨hs b, (hg _).trans_lt hρ⟩, fun b => by simp; rfl, ρ, hρ, fun c => hg c⟩ χ hχ
  exact ⟨Γ, h1, ρ', h2, h3⟩

end Desingularization.LogResolution.ThickLocalUniformization.LocalHenselization
