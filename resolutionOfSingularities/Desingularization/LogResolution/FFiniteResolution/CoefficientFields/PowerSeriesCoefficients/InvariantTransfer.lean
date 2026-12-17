import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PPowerSpanLocalized
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis

variable (p : ℕ) [Fact p.Prime]

def PBasisTransferOfInvariant : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
      (Sp : CoordinateChart p w σ.κ σ.l) (c b a : Ω) (j : ℕ) (wc : Sp.ambientSubring) (wlog : Bool) (DD : ℕ → Ω → Ω)
      (sig : Sp.ambientSubring →+* Ω) (δ₀ h : Ω) {N : ℕ} (τ : Fin N → Ω),
      (Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring → RefinesMonomially p w σ.ch Sp → a ∈ σ.l → 1 ≤ j →
      c ∈ σ.l → b ∈ σ.l → b ≠ 0 → (c = 0 ∨ IsMonomialInChart p w Sp c) → IsMonomialInChart p w Sp b →
      IsHasseDerivationAlong p w Sp (wc : Ω) wlog DD →
      (a - c ^ p ^ j) / b ^ p ^ j ∈ Sp.ambientSubring → h = DD 1 ((a - c ^ p ^ j) / b ^ p ^ j) → h ≠ 0 →
      (∀ g : Sp.ambientSubring, ValuationHasSum w (fun i => DD i g * δ₀ ^ i) (sig g)) →
      ValuationHasSum w (fun i => DD i ((a - c ^ p ^ j) / b ^ p ^ j) * δ₀ ^ i) (((σ.U - c) / b) ^ p ^ j) →
      w δ₀ < w h →
      (∀ x : Ω, x ∈ σ'.κ ↔ ∃ g : Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ sig g = x) →
      (σ'.l : Set Ω) = (IntermediateField.adjoin σ'.κ (Set.range sig ∪ {(σ.U - c) / b}) : Set Ω) →
      (wlog = false → σ'.U = wc - sig wc) → (wlog = true → σ'.U = wc / sig wc - 1) →
      Set.range sig ⊆ (σ'.ch.ambientSubring : Set Ω) → (σ.U - c) / b ∈ σ'.ch.ambientSubring →
      BaseLeMonomialFractionRing p w ({x | ∃ g : Sp.ambientSubring, (g : Ω) ∈ ((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
        sig g = x} ∪ {(σ.U - c) / b}) σ'.ch →
      (∀ g : Sp.ambientSubring, ((∃ i, (g : Ω) = Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((Sp.y i : Sp.S) : Ω)) →
        IsMonomialInChart p w σ'.ch (sig g)) →
      (∃ hl : Sp.ambientSubring, (hl : Ω) = h ∧ IsMonomialInChart p w σ'.ch (sig hl)) →
      adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring →
      IsPBasisAfterInvertingBoundary p w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ → (∀ i, τ i ∈ adicCompletion w σ.centerSubring) →
      HasJacobianPBasisCoordinates (p := p) (w := w) σ'.centerSubring (σ'.ch.boundary p w) τ

def PBasisTransferOfInvariantPowerForm : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
      (Sp : CoordinateChart p w σ.κ σ.l) (c b a : Ω) (j : ℕ) (wc : Sp.ambientSubring) (wlog : Bool) (DD : ℕ → Ω → Ω)
      (sig : Sp.ambientSubring →+* Ω) (δ₀ h : Ω) {N : ℕ} (τ : Fin N → Ω),
      (Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring → RefinesMonomially p w σ.ch Sp → a ∈ σ.l → 1 ≤ j →
      c ∈ σ.l → b ∈ σ.l → b ≠ 0 → (c = 0 ∨ IsMonomialInChart p w Sp c) → IsMonomialInChart p w Sp b →
      IsHasseDerivationAlong p w Sp (wc : Ω) wlog DD →
      (a - c ^ p ^ j) / b ^ p ^ j ∈ Sp.ambientSubring → h = DD 1 ((a - c ^ p ^ j) / b ^ p ^ j) → h ≠ 0 →
      (∀ g : Sp.ambientSubring, ValuationHasSum w (fun i => DD i g * δ₀ ^ i) (sig g)) →
      ValuationHasSum w (fun i => DD i ((a - c ^ p ^ j) / b ^ p ^ j) * δ₀ ^ i) (((σ.U - c) / b) ^ p ^ j) →
      w δ₀ < w h →
      (∀ x : Ω, x ∈ σ'.κ ↔ ∃ g : Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ sig g = x) →
      (σ'.l : Set Ω) = (IntermediateField.adjoin σ'.κ (Set.range sig ∪ {(σ.U - c) / b}) : Set Ω) →
      (wlog = false → σ'.U = wc - sig wc) → (wlog = true → σ'.U = wc / sig wc - 1) →
      Set.range sig ⊆ (σ'.ch.ambientSubring : Set Ω) → (σ.U - c) / b ∈ σ'.ch.ambientSubring →
      BaseLeMonomialFractionRing p w ({x | ∃ g : Sp.ambientSubring, (g : Ω) ∈ ((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
        sig g = x} ∪ {(σ.U - c) / b}) σ'.ch →
      (∀ g : Sp.ambientSubring, ((∃ i, (g : Ω) = Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((Sp.y i : Sp.S) : Ω)) →
        IsMonomialInChart p w σ'.ch (sig g)) →
      (∃ hl : Sp.ambientSubring, (hl : Ω) = h ∧ IsMonomialInChart p w σ'.ch (sig hl)) →
      adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring →
      IsPPowerInvariant (p := p) w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ → (∀ i, τ i ∈ adicCompletion w σ.centerSubring) →
      HasJacobianPBasisCoordinates (p := p) (w := w) σ'.centerSubring (σ'.ch.boundary p w) τ

def InvariantPowerFormTransferOfRelated : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (N : ℕ) (τ : Fin N → Ω), IsExchangeStepFull p w σ σ' rc → IsPPowerInvariant (p := p) w σ.centerSubring (σ.ch.boundary p w) τ →
      (∀ i, τ i ∈ adicCompletion w σ.centerSubring) → IsPPowerInvariant (p := p) w σ'.centerSubring (σ'.ch.boundary p w) τ ∧ ∀ i, τ i ∈ adicCompletion w σ'.centerSubring

variable {p}

theorem invariantPowerFormTransferOfRelated_of_pBasisTransfer (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hI : RefinementRingLocalWithPBasis.{u} p) (hM1 : MonomialsTransferAlongStep.{u} p)
    (hEx : PBasisTransferOfInvariantPowerForm.{u} p) : InvariantPowerFormTransferOfRelated.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ hrel hinv hτ
  have hM : adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring :=
    (hM1 Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc (Or.inr (Or.inr (Or.inr hrel)))).1
  obtain ⟨_hk, _hcU, hSpR, href, ha, hj, _hdist, hcl, hbl, hb0, _hwb, _hdb, hcm, hbm, hH, hrest⟩ := hrel
  obtain ⟨ha', hh, hh0, hsig, hsa, hδ, _hδh, hκ, hl, hU0, hU1, hsR, hTR, hDen, hmon, hmh⟩ := hrest
  have hplus := (isPPowerInvariant_refinedCenterRing_of_refinesMonomially hHat hI w hc σ rc.Sp τ href hinv hτ).1
  have hPB := hEx Ω w hc σ σ' rc.Sp rc.c rc.b rc.a rc.j rc.wc rc.wlog rc.DDw rc.sig rc.δ₀ rc.h τ
    hSpR href ha hj hcl hbl hb0 hcm.1 hbm.1 hH ha' hh hh0 hsig hsa hδ hκ hl hU0 hU1 hsR hTR hDen hmon hmh hM hplus hτ
  exact ⟨isPPowerInvariant_of_hasJacobianPBasis w hHat hc _ (σ'.ch.boundary p w) (fun i => boundary_mem_closure_centerLocalization w σ'.ch σ'.U i) τ
    (hasJacobianPBasis_of_hasJacobianPBasisCoordinates _ _ τ hPB), fun i => hM (hτ i)⟩

namespace JacobianPBasis
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_pPowerSpanLocalized_of_generators_mem (σ σ' : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (sig : Sp.ambientSubring →+* Ω) (T₁ : Ω)
    {N : ℕ} (τ : Fin N → Ω) [IsLocalRing σ'.centerSubring]
    (hdom : ∀ f : σ'.centerSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal σ'.centerSubring ↔ w (f : Ω) < 1))
    (hτ' : ∀ i, τ i ∈ adicCompletion w σ'.centerSubring)
    (hκ : ∀ x : Ω, x ∈ σ'.κ ↔ ∃ g : Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ sig g = x)
    (hDen : BaseLeMonomialFractionRing p w ({x | ∃ g : Sp.ambientSubring, (g : Ω) ∈ ((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
        sig g = x} ∪ {T₁}) σ'.ch)
    (hG1 : ∀ g : Sp.ambientSubring, sig g ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ)
    (hG2 : T₁ ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ)
    (hG3 : σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ) :
    ∀ f ∈ σ'.centerSubring, f ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ := by
  set R' := σ'.centerSubring with hR'
  set μ' := ∏ i, σ'.ch.boundary p w i with hμ'def
  have hw' : ∀ y : R', w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hCR : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ R' := coe_mem_closure_centerLocalization σ'.ch σ'.U
  have hμ'h : μ' ∈ adicCompletion w R' := (completionSubring w R' hw').prod_mem fun i _ => mem_adicCompletion_of_mem w R' (boundary_mem_closure_centerLocalization w σ'.ch σ'.U i)
  let L := pPowerSpanLocalizedSubring R' hw' hμ'h τ hτ'
  have hinvL : ∀ y ∈ L, y ≠ 0 → y⁻¹ ∈ R' → y⁻¹ ∈ L := fun y hy hy0 h =>
    inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy hy0 (m := 0) (by simpa using mem_adicCompletion_of_mem w R' h)
  obtain ⟨sF, b, hsA, hbA, ⟨bl, hbl, hbm⟩, hB⟩ := hDen
  have hAL : Subring.closure ({x | ∃ g : Sp.ambientSubring, (g : Ω) ∈ ((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
      sig g = x} ∪ {T₁}) ≤ L := by
    refine Subring.closure_le.2 ?_
    rintro z (⟨g, _, rfl⟩ | rfl)
    · exact hG1 g
    · exact hG2
  have hbinv : b ≠ 0 → b⁻¹ ∈ L := fun hb0 => by
    obtain ⟨k, hk⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' hCR hbm
    rw [hbl] at hk
    exact inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' (hAL hbA) hb0 (mem_adicCompletion_of_mem w R' hk)
  have hBL : ∀ z ∈ σ'.ch.B, ((z : σ'.l) : Ω) ∈ L := by
    intro z hz
    have hz' : ((z : σ'.l) : Ω) ∈ ((σ'.ch.B.map σ'.l.val : Subalgebra σ'.κ Ω) : Set Ω) :=
      Subalgebra.mem_map.2 ⟨z, hz, rfl⟩
    refine (Subring.closure_le.2 ?_) (hB hz')
    rintro y (hy | ⟨c, hc, rfl⟩)
    · exact hAL (Subring.subset_closure hy)
    · by_cases hb0 : b = 0
      · show c / b ∈ L
        rw [hb0, div_zero]; exact L.zero_mem
      · show c / b ∈ L
        rw [div_eq_mul_inv]; exact L.mul_mem (hAL (hsA c hc)) (hbinv hb0)
  have hSL : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ L := by
    intro s
    obtain ⟨g, hg, h, hh, hv, he⟩ := (σ'.ch.loc (s : σ'.l)).1 s.2
    have hv' : w ((h : σ'.l) : Ω) = 1 := hv
    have hh0 : ((h : σ'.l) : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hv'; exact zero_ne_one hv'
    have hhS : (h⁻¹ : σ'.l) ∈ σ'.ch.S := (σ'.ch.loc _).2 ⟨1, σ'.ch.B.one_mem, h, hh, hv, (one_div h).symm⟩
    have hhR : ((h : σ'.l) : Ω)⁻¹ ∈ R' := by
      have := hCR ⟨h⁻¹, hhS⟩
      rwa [show (((⟨h⁻¹, hhS⟩ : σ'.ch.S) : σ'.l) : Ω) = ((h : σ'.l) : Ω)⁻¹ from
        IntermediateField.coe_inv (S := σ'.l) h] at this
    have e : ((s : σ'.l) : Ω) = ((g : σ'.l) : Ω) * ((h : σ'.l) : Ω)⁻¹ := by
      rw [he, IntermediateField.coe_div, div_eq_mul_inv]
    rw [e]; exact L.mul_mem (hBL g hg) (hinvL _ (hBL h hh) hh0 hhR)
  let LΩ : Subalgebra σ'.κ Ω :=
    { carrier := {z | z ∈ L}
      mul_mem' := fun {x y} hx hy => L.mul_mem hx hy
      add_mem' := fun {x y} hx hy => L.add_mem hx hy
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => by
        obtain ⟨g, _, hg⟩ := (hκ (c : Ω)).1 c.2
        show (c : Ω) ∈ L
        rw [← hg]; exact hG1 g }
  have hSA : (σ'.ch.S.map σ'.l.val) ⊔ Algebra.adjoin σ'.κ {σ'.U} ≤ LΩ := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨z, hz, rfl⟩; exact hSL ⟨z, hz⟩
    · rintro _ rfl
      exact hG3
  intro f hf
  refine (Subring.closure_le (t := L)).2 ?_ hf
  rintro _ ⟨g, hg, h, hh, hv, rfl⟩
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hhinv : h⁻¹ ∈ R' := Subring.subset_closure ⟨1, Subalgebra.one_mem _, h, hh, hv, (one_div h).symm⟩
  rw [div_eq_mul_inv]; exact L.mul_mem (hSA hg) (hinvL h (hSA hh) hh0 hhinv)

end JacobianPBasis

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis

variable (p : ℕ) [Fact p.Prime]

def GeneratorsMemJacobianSet : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
      (Sp : CoordinateChart p w σ.κ σ.l) (c b a : Ω) (j : ℕ) (wc : Sp.ambientSubring) (wlog : Bool) (DD : ℕ → Ω → Ω)
      (sig : Sp.ambientSubring →+* Ω) (δ₀ h : Ω) {N : ℕ} (τ : Fin N → Ω),
      (Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring → RefinesMonomially p w σ.ch Sp → a ∈ σ.l → 1 ≤ j →
      c ∈ σ.l → b ∈ σ.l → b ≠ 0 → (c = 0 ∨ IsMonomialInChart p w Sp c) → IsMonomialInChart p w Sp b →
      IsHasseDerivationAlong p w Sp (wc : Ω) wlog DD →
      (a - c ^ p ^ j) / b ^ p ^ j ∈ Sp.ambientSubring → h = DD 1 ((a - c ^ p ^ j) / b ^ p ^ j) → h ≠ 0 →
      (∀ g : Sp.ambientSubring, ValuationHasSum w (fun i => DD i g * δ₀ ^ i) (sig g)) →
      ValuationHasSum w (fun i => DD i ((a - c ^ p ^ j) / b ^ p ^ j) * δ₀ ^ i) (((σ.U - c) / b) ^ p ^ j) →
      w δ₀ < w h →
      (∀ x : Ω, x ∈ σ'.κ ↔ ∃ g : Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ sig g = x) →
      (σ'.l : Set Ω) = (IntermediateField.adjoin σ'.κ (Set.range sig ∪ {(σ.U - c) / b}) : Set Ω) →
      (wlog = false → σ'.U = wc - sig wc) → (wlog = true → σ'.U = wc / sig wc - 1) →
      Set.range sig ⊆ (σ'.ch.ambientSubring : Set Ω) → (σ.U - c) / b ∈ σ'.ch.ambientSubring →
      BaseLeMonomialFractionRing p w ({x | ∃ g : Sp.ambientSubring, (g : Ω) ∈ ((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
        sig g = x} ∪ {(σ.U - c) / b}) σ'.ch →
      (∀ g : Sp.ambientSubring, ((∃ i, (g : Ω) = Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((Sp.y i : Sp.S) : Ω)) →
        IsMonomialInChart p w σ'.ch (sig g)) →
      (∃ hl : Sp.ambientSubring, (hl : Ω) = h ∧ IsMonomialInChart p w σ'.ch (sig hl)) →
      adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring →
      IsPPowerInvariant (p := p) w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ → (∀ i, τ i ∈ adicCompletion w σ.centerSubring) →
      (∀ g : Sp.ambientSubring, sig g ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ) ∧
      (σ.U - c) / b ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ ∧
      σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ

variable {p}

theorem pBasisTransferOfInvariantPowerForm_of_jacobian (hI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) (hJ : GeneratorsMemJacobianSet.{u} p) : PBasisTransferOfInvariantPowerForm.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n₀ r₀ d₀ ψ σ σ' Sp c b a j wc wlog DD sig δ₀ h N τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 hM hinv hτ
  obtain ⟨G1, G2, G3⟩ := hJ Ω w hc σ σ' Sp c b a j wc wlog DD sig δ₀ h τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 hM hinv hτ
  obtain ⟨i1, i2, hdom, htop, n, t, ht, hsp, hind⟩ := hI Ω w hc σ'
  have hτ' : ∀ i, τ i ∈ adicCompletion w σ'.centerSubring := fun i => hM (hτ i)
  have hsub := mem_pPowerSpanLocalized_of_generators_mem σ.toUniformizationState σ'.toUniformizationState Sp sig ((σ.U - c) / b) τ hdom hτ' h17 h23 G1 G2 G3
  exact ⟨i1, i2, hdom, htop, hτ', n, t, ht, hsp, hind, fun i => hsub _ (ht i)⟩

theorem invariantPowerFormTransferOfRelated_of_jacobian (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hRefinementLocal : RefinementRingLocalWithPBasis.{u} p) (hSI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p)
    (hM1 : MonomialsTransferAlongStep.{u} p) (hJ : GeneratorsMemJacobianSet.{u} p) : InvariantPowerFormTransferOfRelated.{u} p :=
  invariantPowerFormTransferOfRelated_of_pBasisTransfer hHat hRefinementLocal hM1 (pBasisTransferOfInvariantPowerForm_of_jacobian hSI hJ)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
