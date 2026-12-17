import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ApproximateLift
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {N K' : Subfield P} {C : Subring P} {φ₁ : P → PowerSeries P} {ε : ℝ} {f : P} {E : ℝ}

structure ContractionData (N K' : Subfield P) (C : Subring P) (φ₁ : P → PowerSeries P) (ε : ℝ) (f : P) (E : ℝ) :
    Prop where
  ph : ContractiveHom N K' C φ₁ ε
  fC : f ∈ C
  f1 : ‖f‖ = 1
  G : RadiusLe N 1 (φ₁ f)⁻¹
  hE : ε ≤ E
  hE1 : E < 1
  hE0 : 0 < E

lemma exists_lift_of_approx (h : ContractionData N K' C φ₁ ε f E) {y x : P} {e : ℕ} (ha : approximation C f E y x e) (hy : ‖y‖ ≤ 1) :
    RadiusLe N E (liftMap C φ₁ f E y - φ₁ x * (φ₁ f)⁻¹ ^ e) := by
  have hex : ∃ x e, approximation C f E y x e := ⟨x, e, ha⟩
  rw [liftMap, dif_pos hex]
  exact wellDefined h.ph h.fC h.f1 h.G h.hE h.hE1.le hex.choose_spec.choose_spec ha hy

lemma exists_approx (h : ContractionData N K' C φ₁ ε f E) {y : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) : ∃ x e, approximation C f E y x e := by
  obtain ⟨b, ⟨x, e, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hA E h.hE0
  exact ⟨x, e, x.2, by rw [dist_eq_norm] at hd; exact hd.le⟩

lemma psi_one (h : ContractionData N K' C φ₁ ε f E) {y : P}
    (hA : y ∈ closure {y | ∃ (x : C) (e : ℕ), y = x / f ^ e}) (hy : ‖y‖ ≤ 1) :
    RadiusLe N 1 (liftMap C φ₁ f E y) ∧ ‖PowerSeries.coeff 0 (liftMap C φ₁ f E y) - y‖ ≤ E := by
  obtain ⟨x, e, ha⟩ := exists_approx h hA
  have k := exists_lift_of_approx h ha hy
  have hx1 := approx_norm h.f1 h.hE1.le ha hy
  have ht := le_mul (h.ph.one x ha.1 hx1).1 (le_pow h.G e) zero_le_one zero_le_one
  rw [mul_one] at ht
  have hs : liftMap C φ₁ f E y = (liftMap C φ₁ f E y - φ₁ x * (φ₁ f)⁻¹ ^ e) + φ₁ x * (φ₁ f)⁻¹ ^ e := by ring
  refine ⟨hs ▸ le_add (le_mono k h.hE1.le) ht, ?_⟩
  have hc0 : PowerSeries.coeff 0 (φ₁ x * (φ₁ f)⁻¹ ^ e) = x / f ^ e := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      (h.ph.one x ha.1 hx1).2, (h.ph.one f h.fC h.f1.le).2, inv_pow, div_eq_mul_inv]
  have : PowerSeries.coeff 0 (liftMap C φ₁ f E y) - y =
      PowerSeries.coeff 0 (liftMap C φ₁ f E y - φ₁ x * (φ₁ f)⁻¹ ^ e) - (y - x / f ^ e) := by
    rw [map_sub, hc0]; ring
  rw [this]
  exact (norm_sub _ _).trans (max_le ((k.1 0).2) ha.2)

lemma psi_C (h : ContractionData N K' C φ₁ ε f E) {y : P} (hy : y ∈ C) (hy1 : ‖y‖ ≤ 1) :
    RadiusLe N E (liftMap C φ₁ f E y - φ₁ y) := by
  have ha : approximation C f E y y 0 := ⟨hy, by simpa using h.hE0.le⟩
  simpa using exists_lift_of_approx h ha hy1

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ContractiveLift
