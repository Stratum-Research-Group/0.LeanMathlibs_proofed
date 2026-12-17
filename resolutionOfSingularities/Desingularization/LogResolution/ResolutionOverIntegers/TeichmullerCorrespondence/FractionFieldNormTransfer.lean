import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

private theorem inj : Function.Injective (algebraMap O (FractionRing O)) :=
  IsLocalization.injective _ le_rfl

private theorem nontrivial (V : PerfectCompleteValuation p O) : Nontrivial O := by
  have _ := V
  exact CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).one_lt.ne'

private theorem v_sec_snd_ne_zero (V : PerfectCompleteValuation p O) (z : FractionRing O) :
    V.v ((IsLocalization.sec (nonZeroDivisors O) z).2 : O) ≠ 0 := by
  have := nontrivial V
  exact fun h0 => nonZeroDivisors.coe_ne_zero _ (V.eq_zero _ h0)

theorem fractionFieldNorm_eq_div (V : PerfectCompleteValuation p O) (z : FractionRing O) (a b : O) (hb : b ≠ 0)
    (h : z * algebraMap O (FractionRing O) b = algebraMap O (FractionRing O) a) : fractionFieldNorm V z = V.v a / V.v b := by
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) z
  set a0 := (IsLocalization.sec (nonZeroDivisors O) z).1
  set b0 : O := ((IsLocalization.sec (nonZeroDivisors O) z).2 : O)
  have hb0 : V.v b0 ≠ 0 := v_sec_snd_ne_zero V z
  have hvb : V.v b ≠ 0 := fun h0 => hb (V.eq_zero _ h0)
  have e : a0 * b = a * b0 := by
    apply inj
    rw [map_mul, map_mul, ← hs, ← h]; ring
  unfold fractionFieldNorm
  rw [div_eq_div_iff hb0 hvb, ← map_mul, ← map_mul, e]

theorem fractionFieldNorm_algebraMap (V : PerfectCompleteValuation p O) (c : O) : fractionFieldNorm V (algebraMap O (FractionRing O) c) = V.v c := by
  have := nontrivial V
  rw [fractionFieldNorm_eq_div V _ c 1 one_ne_zero (by rw [map_one, mul_one]), map_one, div_one]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
