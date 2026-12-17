import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupChains
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_span_mul {R : Subalgebra vk.integer K} {T : Set K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (span R T) G) : HasCoeffsIn (span R T) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have e : coeff p.1 F * coeff p.2 G = (⟨_, hF p.1⟩ : R) • coeff p.2 G := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (hG p.2)

theorem mapsCoeffsInto_and_radius_mem_of_isAlgebraicOn {p : LocalPresentation vk K} {A : Subalgebra vk.integer K} (h : p.IsAlgebraicOn A) : MapsCoeffsInto p.τ A ∧ p.T ∈ A := by
  obtain ⟨hT, B, s, t, hB, -, -, -, ht, -⟩ := h
  refine ⟨fun f hf => ?_, hT⟩
  have := hB _ (t (MvPolynomial.C ⟨f, hf⟩)).2
  rw [ht] at this
  exact this

theorem hasCoeffsIn_span_of_mem_span (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {S T : Set K} (hR : MapsCoeffsInto τ R)
    (hS : ∀ f ∈ S, HasCoeffsIn (span R T) (τ f)) : ∀ f ∈ span R S, HasCoeffsIn (span R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; exact hasCoeffsIn_span_mul (hR _ a.2) hx

theorem mapsCoeffsInto_of_isLocalizationOf (hA : CoeffSpanProperties vk) (τ : PowerSeriesHom vk K σ) {A R : Subalgebra vk.integer K} (hτ : IsDeformationMap τ) (hk : MapsCoeffsInto τ A)
    (hl : IsLocalizationOf A R) : MapsCoeffsInto τ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hl.2 x hx
  have hb0 : b ≠ 0 := hbU.2.1
  have hbR : HasCoeffsIn (R : Set K) (τ b) := fun d => hl.1 (hk b hb d)
  have hc : IsUnitIn R (constantCoeff (τ b)) := by rw [hτ b]; exact hbU
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hbR hc
  have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  have e : τ b⁻¹ = (τ b)⁻¹ := by
    calc τ b⁻¹ = (τ b * (τ b)⁻¹) * τ b⁻¹ := by rw [hmul, one_mul]
      _ = (τ b)⁻¹ * (τ b * τ b⁻¹) := by rw [mul_comm (τ b), mul_assoc]
      _ = _ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, e]
  exact hasCoeffsIn_mul (fun d => hl.1 (hk a ha d)) hinv

theorem isLocalizationOf_of_mem_spec {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : IsLocalizationOf A R := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨le_localizationAt A p, fun x hx => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
  exact ⟨a, a.2, b, b.2, isUnitIn_localizationAt hb, rfl⟩

theorem forall₂_exists_mem_of_mem {α β : Type*} {r : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ →
    ∀ a ∈ l₁, ∃ b ∈ l₂, r a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons (a := a₀) (b := b₀) hab h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b₀, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h'⟩ := forall₂_exists_mem_of_mem h a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

def MapsIntoIntegralClosureCoeffs (τ : PowerSeriesHom vk K σ) (R : Subalgebra vk.integer K) (M : Submodule R K) : Prop :=
  ∀ x ∈ M, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (M : Set K)) (τ x)

theorem mapsIntoIntegralClosureCoeffs_span (hIc : IntegralClosureOfIdealProperties vk) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (hk : MapsCoeffsInto τ R) {P : Set K}
    (h : ∀ x ∈ P, HasCoeffsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R P) (τ x)) : MapsIntoIntegralClosureCoeffs τ R (Submodule.span R P) := by
  intro x hx
  have e : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((Submodule.span R P : Submodule R K) : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R P := (hIc.span (R := R) (I := P)).2.1
  rw [e, ← (hIc.span (R := R) (I := P)).1]
  exact hasCoeffsIn_span_of_mem_span τ hk (fun y hy => by rw [(hIc.span (R := R) (I := P)).1]; exact h y hy) x hx

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupChains
