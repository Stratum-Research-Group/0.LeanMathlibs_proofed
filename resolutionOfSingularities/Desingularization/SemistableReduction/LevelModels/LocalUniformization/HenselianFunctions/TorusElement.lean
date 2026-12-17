import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def torusAction (Z : LaterGaussExtension Y) (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (P : BallDynamics.ChartPoint Z) : BallDynamics.ChartPoint Z :=
  (P.1, fun i => P.2 i * P.1 (w i))

theorem norm_apply_eq_one_of_inv_mem {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1) (c : S)
    (hc : (c : Ω)⁻¹ ∈ S) (c0 : (c : Ω) ≠ 0) : ‖π c‖ = 1 := by
  let ci : S := ⟨(c : Ω)⁻¹, hc⟩
  have h1 : c * ci = 1 := Subtype.ext (by simp [ci, mul_inv_cancel₀ c0])
  have e : ‖π c‖ * ‖π ci‖ = 1 := by rw [← norm_mul, ← map_mul, h1, map_one, norm_one]
  have a1 := hπ c
  have a2 := hπ ci
  by_contra hne
  have : ‖π c‖ * ‖π ci‖ < 1 :=
    calc ‖π c‖ * ‖π ci‖ ≤ ‖π c‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact lt_of_le_of_ne a1 hne
  linarith

structure IsTorusElement (Z : LaterGaussExtension Y) (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) : Prop where
  iso : ∀ z, ‖g₁ z‖ = ‖z‖
  fixa : ∀ i, g₁ (a i) = a i
  fixes_baseField : ∀ f : K, g₁ (Y.Q (inclusion le_sup_left f)) = Y.Q (inclusion le_sup_left f)
  vars : ∀ i, g₁ (BallDynamics.allVars Z i) = BallDynamics.allVars Z i * w i
  wT : ∀ i, (w i : Ω) ∈ localizedAdjoinRange k a
  stab : (∀ f ∈ Z.R₁.R, g₁ f ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a)) ∧ ∀ i, g₁ (Z.R₁.x i) / Z.R₁.x i ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a)

theorem sameUnitBall_torusAction (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hPointsExtend : ChartPointsExtendToHenselization k Ω) (Z : LaterGaussExtension Y)
    (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusElement Z w g₁) (A Q : BallDynamics.ChartPoint Z)
    (h : BallDynamics.SameUnitBall Z A Q) : BallDynamics.SameUnitBall Z (torusAction Z w A) (torusAction Z w Q) := by
  rcases h with rfl | ⟨π, π', hπ, ho, ho', hsb⟩
  · exact Or.inl rfl
  obtain ⟨S₁, hRS, hS₁, hinv, hext, hcl⟩ := exists_localHenselization_extending_points hP1 hLF hPointsExtend Z (a := a)
  have inS : ∀ f ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a), f ∈ S₁ := fun f hf => by rw [← SetLike.mem_coe, hS₁]; exact hf
  have hB : Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ S₁.comap ((g₁ : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) := by
    refine sup_le (fun f hf => inS _ (hg.stab.1 f hf)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    show g₁ (a i) ∈ S₁
    rw [hg.fixa]; exact hRS (localizedAdjoinRange_le_productChartRing a Z.R₁ (apply_mem_localizedAdjoinRange a i))
  have hgS : ∀ f ∈ productChartRing Z.R₁ a, g₁ f ∈ S₁ := by
    rintro _ ⟨x, hx, y, hy, hy1, rfl⟩
    have gx : g₁ x ∈ S₁ := hB hx
    have gy : g₁ y ∈ S₁ := hB hy
    have gy1 : normValuation Ω (g₁ y) = 1 := by
      have : ‖g₁ y‖₊ = ‖y‖₊ := NNReal.eq (hg.iso y)
      exact this.trans hy1
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem gx (hinv _ gy gy1)
  let G : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] S₁ := ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (g₁ : Ω →ₐ[k] Ω)).comp (productChartRing Z.R₁ a).val).codRestrict S₁ (fun f => hgS f f.2)
  have hGv : ∀ f, (G f : Ω) = g₁ f := fun f => rfl
  have hπ0 : ∀ f, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1) := hπ.1
  have hπ'0 : ∀ f, ‖π' f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π' f‖ < 1) := fun f => by
    have e : π' f = π f + (π' f - π f) := by ring
    refine ⟨?_, fun hf => ?_⟩
    · rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπ0 f).1 (hsb.1 f).le)
    · rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((hπ0 f).2 hf) (hsb.1 f))
  obtain ⟨ph, hph, hphe⟩ := hext π hπ0
  obtain ⟨ph', hph', hphe'⟩ := hext π' hπ'0
  have hv : ∀ f : productChartRing Z.R₁ a, ph (Subalgebra.inclusion hRS f) = π f := fun f => AlgHom.congr_fun hphe f
  have hv' : ∀ f : productChartRing Z.R₁ a, ph' (Subalgebra.inclusion hRS f) = π' f := fun f => AlgHom.congr_fun hphe' f
  have hGfix : ∀ f : productChartRing Z.R₁ a, g₁ f = f → G f = Subalgebra.inclusion hRS f := fun f e => Subtype.ext e
  have hwR : ∀ i, (w i : Ω) ∈ productChartRing Z.R₁ a := fun i => localizedAdjoinRange_le_productChartRing a Z.R₁ (hg.wT i)
  have hGvar : ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = BallDynamics.allVars Z i →
      G f = Subalgebra.inclusion hRS f * Subalgebra.inclusion hRS ⟨w i, hwR i⟩ := fun i f e =>
    Subtype.ext (by simp only [hGv, Subalgebra.coe_mul, Subalgebra.coe_inclusion]; rw [e, hg.vars])
  have hwval : ∀ (ρ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : BallDynamics.ChartPoint Z), Z.LiesUnder ρ P.1 → ∀ i,
      ρ ⟨w i, hwR i⟩ = P.1 (w i) := fun ρ P hu i =>
    algHom_eq_of_mem_localizedAdjoinRange a (localizedAdjoinRange_le_productChartRing a Z.R₁) (localizedAdjoinRange_le_productChartRing a X.C₁) ρ P.1 (fun l f₁ f₂ e1 e2 => (hu.2 l f₂ f₁ e2 e1).symm)
      _ _ rfl (hg.wT i)
  have hfixQ : ∀ (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) ∈ X.C₁.R → g₁ (Z.Qb f) = Z.Qb f := fun f hf => by
    have hfK : (f : Ω) ∈ K := mem_intermediateField_of_mem_ring X.C₁ _ hf
    have hfu : (f : Ω) ∈ adjoinParams K ![Y.u] := (le_sup_left : K ≤ adjoinParams K ![Y.u]) hfK
    rw [Z.Qb_Q ⟨f, hfu⟩ f rfl]
    have : (⟨f, hfu⟩ : adjoinParams K ![Y.u]) = inclusion le_sup_left ⟨(f : Ω), hfK⟩ := Subtype.ext rfl
    rw [this]; exact hg.fixes_baseField _
  have hover : ∀ (ρ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (ρh : S₁ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), (∀ f, ρh (Subalgebra.inclusion hRS f) = ρ f) →
      ∀ P : BallDynamics.ChartPoint Z, BallDynamics.LiesOver Z ρ P → BallDynamics.LiesOver Z (ρh.comp G) (torusAction Z w P) := by
    intro ρ ρh hρ P ⟨⟨u1, u2⟩, u3⟩
    refine ⟨⟨fun f f₀ f₁ hf e0 e1 => ?_, fun i f₀ f₁ e0 e1 => ?_⟩, fun i f hf => ?_⟩
    · show P.1 f₀ = ρh (G f₁)
      rw [hGfix f₁ (by rw [e1]; exact hfixQ f hf), hρ]; exact u1 f f₀ f₁ hf e0 e1
    · show P.1 f₀ = ρh (G f₁)
      rw [hGfix f₁ (by rw [e1]; exact hg.fixa i), hρ]; exact u2 i f₀ f₁ e0 e1
    · show ρh (G f) = P.2 i * P.1 (w i)
      rw [hGvar i f hf, map_mul, hρ, hρ, u3 i f hf, hwval ρ P ⟨u1, u2⟩ i]
  have hx0 : ∀ i, Z.R₁.x i ≠ 0 := Z.R₁.valIndep.1
  have hc : ∀ i, g₁ (Z.R₁.x i) / Z.R₁.x i ∈ S₁ := fun i => inS _ (hg.stab.2 i)
  have hcn : ∀ i, ‖g₁ (Z.R₁.x i) / Z.R₁.x i‖ = 1 := fun i => by
    rw [norm_div, hg.iso, div_self (norm_ne_zero_iff.2 (hx0 i))]
  have hc0 : ∀ i, g₁ (Z.R₁.x i) / Z.R₁.x i ≠ 0 := fun i h0 => by
    have := hcn i; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hci : ∀ i, (g₁ (Z.R₁.x i) / Z.R₁.x i)⁻¹ ∈ S₁ := fun i =>
    hinv _ (hc i) (by have : ‖g₁ (Z.R₁.x i) / Z.R₁.x i‖₊ = 1 := NNReal.eq (hcn i); exact this)
  have hGx : ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = Z.R₁.x i →
      G f = Subalgebra.inclusion hRS f * ⟨_, hc i⟩ := fun i f e =>
    Subtype.ext (by
      simp only [hGv, Subalgebra.coe_mul, Subalgebra.coe_inclusion]
      rw [e, mul_div_cancel₀ _ (hx0 i)])
  have hphc : ∀ i, ‖ph ⟨_, hc i⟩‖ = 1 := fun i => norm_apply_eq_one_of_inv_mem ph (fun f => (hph.1 f).1) _ (hci i) (hc0 i)
  have hphc' : ∀ i, ‖ph' ⟨_, hc i⟩‖ = 1 := fun i => norm_apply_eq_one_of_inv_mem ph' (fun f => (hph'.1 f).1) _ (hci i) (hc0 i)
  refine Or.inr ⟨ph.comp G, ph'.comp G, ⟨fun f => ⟨(hph.1 _).1, fun hf => (hph.1 _).2 ?_⟩, fun i f hf => ?_⟩,
    hover π ph hv A ho, hover π' ph' hv' Q ho', ⟨fun f => ?_, fun i f hf => ?_⟩⟩
  · show ‖g₁ f‖ < 1; rw [hg.iso]; exact hf
  · show ‖ph (G f)‖ = ‖Z.R₁.x i‖
    rw [hGx i f hf, map_mul, norm_mul, hphc, mul_one, hv]; exact hπ.2 i f hf
  · show ‖ph' (G f) - ph (G f)‖ < 1
    exact hcl ph ph' hph hph' (fun f => by rw [hv, hv']; exact hsb.1 f) _
  · show ‖ph' (G f) - ph (G f)‖ < ‖ph (G f)‖
    have hxn : ‖π f‖ = ‖Z.R₁.x i‖ := hπ.2 i f hf
    have hxn' : ‖π' f‖ = ‖Z.R₁.x i‖ := (norm_eq_of_norm_sub_lt (hxn ▸ hsb.2 i f hf)).trans hxn
    have hxp : 0 < ‖Z.R₁.x i‖ := norm_pos_iff.2 (hx0 i)
    rw [hGx i f hf, map_mul, map_mul, hv, hv', norm_mul, hphc, mul_one, hxn]
    have e : π' f * ph' ⟨_, hc i⟩ - π f * ph ⟨_, hc i⟩ =
        π' f * (ph' ⟨_, hc i⟩ - ph ⟨_, hc i⟩) + (π' f - π f) * ph ⟨_, hc i⟩ := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hxn']
      have := hcl ph ph' hph hph' (fun f => by rw [hv, hv']; exact hsb.1 f) ⟨_, hc i⟩
      calc ‖Z.R₁.x i‖ * ‖ph' ⟨_, hc i⟩ - ph ⟨_, hc i⟩‖ < ‖Z.R₁.x i‖ * 1 :=
            mul_lt_mul_of_pos_left this hxp
        _ = ‖Z.R₁.x i‖ := mul_one _
    · rw [norm_mul, hphc, mul_one, ← hxn]; exact hsb.2 i f hf

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
