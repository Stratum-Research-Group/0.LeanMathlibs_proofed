import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.LagrangeCoefficientBound
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.SliceBounds
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeparableValuationBounds

variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem isUnramified (hw : trivialValuation k Ω w) {E F : IntermediateField k Ω} (hF : (F : Set Ω) = henselization w E)
    {P : Polynomial Ω} {θ : Ω} (hPE : ∀ i, P.coeff i ∈ E) (hP1 : ∀ i, w (P.coeff i) ≤ 1)
    (h0 : P.eval θ = 0) (h1 : w ((derivative P).eval θ) = 1) (hθ : w θ ≤ 1) :
    ∀ b ∈ E ⊔ k⟮θ⟯, ∃ B : Polynomial F, b = aeval θ B ∧ ∀ j, w (B.coeff j : Ω) ≤ w b := by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  have hG : HasIsomorphicValueGroup w F := isIso_of_isAlgClosedNontrivialCountableValued hw E F hF
  have hEF : E ≤ F := fun a ha => by rw [← SetLike.mem_coe, hF]; exact (hB E).2.1 ha
  obtain ⟨-, hH2⟩ := exists_root_of_isHenselian hw
  obtain ⟨PF, hPF⟩ := (Polynomial.mem_lifts P).1
    ((Polynomial.lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, hEF (hPE n)⟩, rfl⟩ :
      P ∈ Polynomial.lifts (algebraMap F Ω))
  have hPne : P ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have hint : IsIntegral F θ := isIntegral_of_isRoot (fun i => hEF (hPE i)) hPne h0
  have hsep : IsSeparable F θ := separable_of_integral hint
  have hev : ∀ a : Ω, aeval a PF = P.eval a := fun a => by rw [aeval_def, ← eval_map, hPF]
  have hev' : ∀ a : Ω, aeval a (derivative PF) = (derivative P).eval a := fun a => by
    rw [aeval_def, ← eval_map, ← derivative_map, hPF]
  have hroot : ∀ a : Ω, aeval a (minpoly F θ) = 0 →
      P.eval a = 0 ∧ w ((derivative P).eval a) = 1 ∧ w a ≤ 1 := fun a ha => by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨R, hR⟩ := minpoly.dvd F θ (by rw [hev]; exact h0 : aeval θ PF = 0)
      rw [← hev, hR, map_mul, ha, zero_mul]
    · rw [← hev', valuation_conj_eq F hG hint _ ha, hev', h1]
    · rw [hG θ a hint ha]; exact hθ
  have hd : ∀ a b : Ω, aeval a (minpoly F θ) = 0 → aeval b (minpoly F θ) = 0 → a ≠ b →
      w (a - b) = 1 := fun a b ha hb hne => by
    obtain ⟨ha0, -, ha1⟩ := hroot a ha
    obtain ⟨hb0, hb', hb1⟩ := hroot b hb
    refine le_antisymm ((w.map_sub _ _).trans (max_le ha1 hb1)) (not_lt.1 fun hlt => hne ?_)
    exact hH2 P b a hP1 hb1 hb0 ha0 (by rw [hb']; exact hlt)
  intro b hb
  obtain ⟨B, hBd, rfl⟩ := mem_sup_adjoin_simple hint (sup_le_sup_right hEF _ hb)
  exact ⟨B, rfl, lagrange_interpolate_eq F hG θ hsep hθ hd B hBd⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
