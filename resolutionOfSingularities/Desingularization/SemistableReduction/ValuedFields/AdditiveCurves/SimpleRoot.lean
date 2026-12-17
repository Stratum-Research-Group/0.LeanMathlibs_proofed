import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupportSubring
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction

variable {M : Type u} [Field M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]

lemma simple_root_mem (L : Subfield M) (g : M[X]) (hg : ∀ i, g.coeff i ∈ L) (θ : M)
    (h0 : g.eval θ = 0) (h1 : (derivative g).eval θ ≠ 0) :
    θ ∈ Subfield.closure ((L : Set M) ∪ {θ ^ p}) := by
  obtain ⟨gL, hgL⟩ : ∃ gL : L[X], gL.map L.subtype = g := by
    have hl : g ∈ Polynomial.lifts L.subtype :=
      (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨_, hg n⟩, rfl⟩
    exact Polynomial.mem_lifts g |>.1 hl
  have hA : aeval θ gL = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hgL ▸ h0
  have hD : aeval θ (derivative gL) ≠ 0 := by
    rw [aeval_def, eval₂_eq_eval_map, ← derivative_map]
    exact hgL ▸ h1
  have hne : gL ≠ 0 := by
    rintro rfl
    simp at hD
  have hint : IsIntegral L θ := IsAlgebraic.isIntegral ⟨gL, hne, hA⟩
  obtain ⟨h, hh⟩ := minpoly.dvd L θ hA
  have hsep : IsSeparable L θ := by
    unfold IsSeparable
    rw [Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
    intro hz
    apply hD
    rw [hh, derivative_mul, hz]
    simp [minpoly.aeval]
  have : CharP L p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff M p x]
    exact ⟨fun h => by simpa using congrArg Subtype.val h,
      fun h => Subtype.ext (by simpa using h)⟩⟩
  have e := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable
    (F := L) (E := M) hsep p 1
  have hm : θ ∈ IntermediateField.adjoin L {θ ^ p ^ 1} :=
    e ▸ IntermediateField.mem_adjoin_simple_self L θ
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield, pow_one] at hm
  convert hm using 3
  ext x
  simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction
