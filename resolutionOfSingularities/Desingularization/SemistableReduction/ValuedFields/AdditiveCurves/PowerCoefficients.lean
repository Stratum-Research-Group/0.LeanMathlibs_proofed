import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DeckConjugation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuationAtZero
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {p j : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p]

lemma support_eq_singleton_of {D : series j Q} (hD : constantCoeff D = 0) : support 1 D := fun J hJ => by
  have hJ0 : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
  subst hJ0
  rw [coeff_zero_eq_constantCoeff_apply, hD]

lemma coeff_mul_pow_eq {A B₁ B₂ : series j Q} (hB : constantCoeff B₁ = constantCoeff B₂) (N : ℕ)
    {J : Fin j →₀ ℕ} (hJ : J.degree < p ^ N) :
    coeff J (A * B₁ ^ p ^ N) = coeff J (A * B₂ ^ p ^ N) := by
  have : CharP (series j Q) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin j) (R := Q)) p
  have key : ∀ B : series j Q, coeff J (A * B ^ p ^ N) =
      coeff J (A * C (constantCoeff B ^ p ^ N)) := fun B => by
    have hsplit : B = C (constantCoeff B) + (B - C (constantCoeff B)) := by ring
    have hD : constantCoeff (B - C (constantCoeff B)) = 0 := by simp
    conv_lhs => rw [hsplit]
    rw [add_pow_char_pow, mul_add, map_add, ← map_pow]
    have h0 := (support.mul_left (by simpa using (support_eq_singleton_of hD).pow (p ^ N)) A) J hJ
    rw [h0, add_zero]
  rw [key B₁, key B₂, hB]

theorem ringHom_ext_of_pow {u : Fin j → E} (hu : IsOrthogonalBasis p u) (φ₁ φ₂ : E →+* series j Q)
    (hu' : ∀ m, φ₁ (u m) = φ₂ (u m)) (hc : ∀ x, constantCoeff (φ₁ x) = constantCoeff (φ₂ x)) :
    φ₁ = φ₂ := by
  ext x J
  obtain ⟨N, hN⟩ : ∃ N, J.degree < p ^ N := ⟨J.degree, Nat.lt_pow_self hp.out.one_lt⟩
  obtain ⟨b, hb, -⟩ := DerivationExpansions.exists_expansion hu N x
  rw [hb]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hm : φ₁ (DerivationExpansions.monomial u K) = φ₂ (DerivationExpansions.monomial u K) := by
    simp only [DerivationExpansions.monomial, map_prod, map_pow, hu']
  rw [RingHom.map_mul φ₁, RingHom.map_mul φ₂, RingHom.map_pow φ₁, RingHom.map_pow φ₂, hm]
  exact coeff_mul_pow_eq (hc _) N hN

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
