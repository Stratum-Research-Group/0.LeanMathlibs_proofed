import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.AlgebraicResidue
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields

theorem residueConstant_of_restrictionIsometric {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRF : RestrictionIsometric k p) (hMemBotOfRadicialFrobenius : MemBotOfRadicialFrobenius.{u} p) : ResidueConstant k p := by
  intro K P _ _ _ _ _ η n n' j m T hEssFiniteType ⟨F⟩ g hg0
  have hηg : η g ≠ 0 := (map_ne_zero η).2 hg0
  obtain ⟨c0, hc0P, hc0⟩ := T.P₀_onto (‖η g‖⁻¹) (inv_nonneg.2 (norm_nonneg _))
  have hc0K : c0 ∈ T.K' := T.le₁ hc0P
  have hn : ‖c0‖ * ‖η g‖ = 1 := by rw [hc0, inv_mul_cancel₀ (norm_ne_zero_iff.2 hηg)]
  have hx1 : ‖c0 * η g‖ = 1 := by rw [norm_mul, hn]
  let xo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1.le⟩
  have hP : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hpO : ((p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = 0 := by
    rw [show ((p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = unitBallSubtype (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) from rfl, map_natCast]; exact CharP.cast_eq_zero P p
  have hκ : CharP (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    rw [← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)), show (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = 0 from Subtype.ext hpO, map_zero]
  have hkk : CharP (residueSubfield T.K') p := ((algebraMap (residueSubfield T.K') _).charP_iff_charP p).2 hκ
  have halg := isAlgebraic_residue_mul_apply T hRF hEssFiniteType g c0 hc0K hx1
  obtain ⟨e, hsep⟩ := exists_isSeparable_pow_char_pow (residueSubfield T.K') halg
  have hrad : residue xo ^ p ^ e ∈ residueSubfield T.K' := by
    have hpow : residue (xo ^ p ^ e) = residue xo ^ p ^ e := map_pow (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) _ _
    have hmem : ((xo ^ p ^ e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := by
      rw [show ((xo ^ p ^ e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = (c0 * η g) ^ p ^ e from rfl]
      exact pow_mem (mul_mem (le_sup_left (a := T.K') hc0K)
        (le_sup_right (a := T.K') (b := η.fieldRange.toSubfield) ⟨g, rfl⟩)) _
    have := residue_mem_residueSubfield_of_isSeparable T.prim (xo ^ p ^ e) hmem (by rw [hpow]; exact hsep)
    rwa [hpow] at this
  have hmem := mem_of_memBotOfRadicialFrobenius hMemBotOfRadicialFrobenius (residueSubfield T.K') (frameResidues F) (residue xo)
    (residue_mul_apply_mem_adjoin T.toTangentSetting F g c0 hc0K hx1.le) ⟨e, hrad⟩
    (fun N => exists_residue_mul_apply_eq_sum_mul_pow T.toTangentSetting F g hg0 c0 hc0K hx1.le hn N)
  obtain ⟨a, haK, ha⟩ := hmem
  refine ⟨a / c0, T.K'.div_mem haK hc0K, ?_⟩
  have hc0ne : c0 ≠ 0 := by rintro rfl; rw [norm_zero, zero_mul] at hn; exact zero_ne_one hn
  have hlt : ‖c0 * η g - (a : P)‖ < 1 := (residue_eq_residue_iff_norm_sub_lt_one xo a).1 ha.symm
  have heq : η g - (a : P) / c0 = (c0 * η g - a) * c0⁻¹ := by field_simp
  rw [heq, norm_mul, norm_inv, hc0, inv_inv]
  calc ‖c0 * η g - (a : P)‖ * ‖η g‖ < 1 * ‖η g‖ :=
        mul_lt_mul_of_pos_right hlt (norm_pos_iff.2 hηg)
    _ = ‖η g‖ := one_mul _

end Desingularization.SemistableReduction.AffinoidFrames
