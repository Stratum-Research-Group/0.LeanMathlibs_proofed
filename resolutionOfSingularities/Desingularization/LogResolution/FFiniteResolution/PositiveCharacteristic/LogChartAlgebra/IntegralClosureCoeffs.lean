import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_subalgebra_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_spanIn_mul {R : Subalgebra k K} {T : Set K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (spanIn R T) G) : HasCoeffsIn (spanIn R T) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have e : coeff p.1 F * coeff p.2 G = (⟨_, hF p.1⟩ : R) • coeff p.2 G := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (hG p.2)

theorem preserves_expansion_and_radius_mem_of_isAdaptedToChart {p : LocalPresentation k K} {A : Subalgebra k K} (h : p.IsAdaptedToChart A) : Preserves p.τ A ∧ p.T ∈ A :=
  ⟨h.2.1, h.1⟩

theorem hasCoeffsIn_spanIn_of_mem_spanIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S T : Set K} (hR : Preserves τ R)
    (hS : ∀ f ∈ S, HasCoeffsIn (spanIn R T) (τ f)) : ∀ f ∈ spanIn R S, HasCoeffsIn (spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; exact hasCoeffsIn_spanIn_mul (hR _ a.2) hx

theorem preserves_of_isLocalizationOf (hA : PowerSeriesMapProperties k) (τ : PowerSeriesHom k K σ) {A R : Subalgebra k K} (hτ : IsConstantCoeffSection τ) (hk : Preserves τ A)
    (hl : IsLocalizationOf A R) : Preserves τ R := by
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
  exact hasCoeffsIn_subalgebra_mul (fun d => hl.1 (hk a ha d)) hinv

theorem isLocalizationOf_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : IsLocalizationOf A R := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨le_localizationAt A p, fun x hx => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hx
  exact ⟨a, a.2, b, b.2, isUnitIn_localizationAt hb, rfl⟩

theorem exists_mem_rel_of_forall₂ {α β : Type*} {r : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ →
    ∀ a ∈ l₁, ∃ b ∈ l₂, r a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons (a := a₀) (b := b₀) hab h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b₀, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h'⟩ := exists_mem_rel_of_forall₂ h a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

def HasCoeffsInIntegralClosure (τ : PowerSeriesHom k K σ) (R : Subalgebra k K) (M : Submodule R K) : Prop :=
  ∀ x ∈ M, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (M : Set K)) (τ x)

theorem hasCoeffsInIntegralClosure_span (hIc : IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hk : Preserves τ R) {P : Set K}
    (h : ∀ x ∈ P, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R P) (τ x)) : HasCoeffsInIntegralClosure τ R (Submodule.span R P) := by
  intro x hx
  have e : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((Submodule.span R P : Submodule R K) : Set K) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R P :=
    (hIc.span (R := R) (I := P)).2.1
  rw [e, ← (hIc.span (R := R) (I := P)).1]
  exact hasCoeffsIn_spanIn_of_mem_spanIn τ hk (fun y hy => by rw [(hIc.span (R := R) (I := P)).1]; exact h y hy) x hx

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
