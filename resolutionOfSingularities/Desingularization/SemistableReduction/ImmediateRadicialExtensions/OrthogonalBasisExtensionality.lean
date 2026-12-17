import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ConjugateDeckTransformations
import Desingularization.CompleteValuedFields.ScaledDifference
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DeckTransformations
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {p j : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p]

lemma supp_one_of_constantCoeff_eq_zero {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hD : constantCoeff D = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 D := fun J hJ => by
  have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
  subst this
  rw [coeff_zero_eq_constantCoeff_apply, hD]

lemma coeff_mul_pow_pow_eq_of_degree_lt {A B₁ B₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hB : constantCoeff B₁ = constantCoeff B₂) (N : ℕ)
    {J : Fin j →₀ ℕ} (hJ : J.degree < p ^ N) :
    coeff J (A * B₁ ^ p ^ N) = coeff J (A * B₂ ^ p ^ N) := by
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin j) (R := Q)) p
  have key : ∀ B : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, coeff J (A * B ^ p ^ N) =
      coeff J (A * C (constantCoeff B ^ p ^ N)) := fun B => by
    have hsplit : B = C (constantCoeff B) + (B - C (constantCoeff B)) := by ring
    have hD : constantCoeff (B - C (constantCoeff B)) = 0 := by simp
    conv_lhs => rw [hsplit]
    rw [add_pow_char_pow, mul_add, map_add, ← map_pow]
    have h0 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left (by simpa using (supp_one_of_constantCoeff_eq_zero hD).pow (p ^ N)) A) J hJ
    rw [h0, add_zero]
  rw [key B₁, key B₂, hB]

theorem ringHom_ext_of_eq_on_orthoBasis {u : Fin j → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (φ₁ φ₂ : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hu' : ∀ m, φ₁ (u m) = φ₂ (u m)) (hc : ∀ x, constantCoeff (φ₁ x) = constantCoeff (φ₂ x)) :
    φ₁ = φ₂ := by
  ext x J
  obtain ⟨N, hN⟩ : ∃ N, J.degree < p ^ N := ⟨J.degree, Nat.lt_pow_self hp.out.one_lt⟩
  obtain ⟨b, hb, -⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_eq_sum_monomialEval_mul_pow_pow hu N x
  rw [hb]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hm : φ₁ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval u K) = φ₂ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval u K) := by
    simp only [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, map_prod, map_pow, hu']
  rw [RingHom.map_mul φ₁, RingHom.map_mul φ₂, RingHom.map_pow φ₁, RingHom.map_pow φ₂, hm]
  exact coeff_mul_pow_pow_eq_of_degree_lt (hc _) N hN

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.DeckTransformations
