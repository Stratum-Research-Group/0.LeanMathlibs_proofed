import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AlgebraicInduction
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueSubfield

theorem reduction_constants_eq {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRF : ResidueFieldProperties k p) (hSeparableFrobenius : SeparableFrobenius.{u} p) : ConstantExtension k p := by
  intro K P _ _ _ _ _ η n n' j m T hEssFiniteType ⟨F⟩ g hg0
  have hηg : η g ≠ 0 := (map_ne_zero η).2 hg0
  obtain ⟨c0, hc0P, hc0⟩ := T.P₀_onto (‖η g‖⁻¹) (inv_nonneg.2 (norm_nonneg _))
  have hc0K : c0 ∈ T.K' := T.le₁ hc0P
  have hn : ‖c0‖ * ‖η g‖ = 1 := by rw [hc0, inv_mul_cancel₀ (norm_ne_zero_iff.2 hηg)]
  have hx1 : ‖c0 * η g‖ = 1 := by rw [norm_mul, hn]
  have hc0ne : c0 ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_mul] at hn
    exact zero_ne_one hn
  let xo : stalk P := ⟨c0 * η g, mem_integers.2 hx1.le⟩
  have hP : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hpO : ((p : stalk P) : P) = 0 := by
    rw [show ((p : stalk P) : P) = valuationSubringInclusion (p : stalk P) from rfl, map_natCast]
    exact CharP.cast_eq_zero P p
  have hκ : CharP (IsLocalRing.ResidueField (stalk P)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    rw [← map_natCast (IsLocalRing.residue (stalk P)), show (p : stalk P) = 0 from Subtype.ext hpO,
      map_zero]
  have hkk : CharP (restrictedSubring T.K') p := ((algebraMap (restrictedSubring T.K') _).charP_iff_charP p).2 hκ
  have halg := isAlgebraic_of_succ T hRF hEssFiniteType g c0 hc0K hx1
  obtain ⟨e, hsep⟩ := exists_pow_separable (restrictedSubring T.K') halg
  have hrad : restriction xo ^ p ^ e ∈ restrictedSubring T.K' := by
    have hpow : restriction (xo ^ p ^ e) = restriction xo ^ p ^ e := map_pow (IsLocalRing.residue (stalk P)) _ _
    have hmem : ((xo ^ p ^ e : stalk P) : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := by
      rw [show ((xo ^ p ^ e : stalk P) : P) = (c0 * η g) ^ p ^ e from rfl]
      exact pow_mem (mul_mem (le_sup_left (a := T.K') hc0K)
        (le_sup_right (a := T.K') (b := η.fieldRange.toSubfield) ⟨g, rfl⟩)) _
    have := separable_mem_residueSubfield T.prim (xo ^ p ^ e) hmem (by rw [hpow]; exact hsep)
    rwa [hpow] at this
  have hmem := frobenius_separable_apply hSeparableFrobenius (restrictedSubring T.K') (coordinateReduction F) (restriction xo)
    (residue_eta T.toReductionSetting F g c0 hc0K hx1.le) ⟨e, hrad⟩
    (fun N => gradedComponent_succ T.toReductionSetting F g hg0 c0 hc0K hx1.le hn N)
  obtain ⟨a, haK, ha⟩ := hmem
  refine ⟨a / c0, T.K'.div_mem haK hc0K, ?_⟩
  have hlt : ‖c0 * η g - (a : P)‖ < 1 := (residue_eq_iff xo a).1 ha.symm
  have heq : η g - (a : P) / c0 = (c0 * η g - a) * c0⁻¹ := by field_simp
  rw [heq, norm_mul, norm_inv, hc0, inv_inv]
  calc ‖c0 * η g - (a : P)‖ * ‖η g‖ < 1 * ‖η g‖ :=
        mul_lt_mul_of_pos_right hlt (norm_pos_iff.2 hηg)
    _ = ‖η g‖ := one_mul _

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
