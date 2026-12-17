import Foliation.CodimOne.CurvesInputs.ParamPolyLocalizationRegular
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
import Foliation.CodimOne.CurvesInputs.StrictHenselizationOfEssEtale
import Foliation.CodimOne.CurvesInputs.StrictHenselizationAsNormalHenselization
import Foliation.CodimOne.CurvesInputs.NormalityAndDominatingValuation
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.paramPolyLocalization_le_Osh (hS : S.IsStandardRings) : paramPolyLocalization S ≤ S.strictHenselization := (paramPolyLocalization_le_Osharp hS).trans hS.kummerNormalization_le

theorem _root_.Foliation.CodimOne.CurvesInputs.isUnit_paramPolyLocalization_iff (hS : S.IsStandardRings) (x : paramPolyLocalization S) : IsUnit x ↔ S.residueEval (x : E) ≠ 0 := by
  constructor
  · intro hx; exact ev_ne_zero_of_isUnit_of_le_strictHensel hS (paramPolyLocalization_le_Osh hS) x hx
  · intro h0
    have hinv : (x : E)⁻¹ ∈ paramPolyLocalization S := inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS (adjoin_liftField_n_le_Osh hS) x.2 h0
    have hx0 : (x : E) ≠ 0 := fun h => h0 (by rw [h]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : paramPolyLocalization S) (Subtype.ext (mul_inv_cancel₀ hx0))

theorem _root_.Foliation.CodimOne.CurvesInputs.isUnit_Osharp_iff_ev_ne_zero (hS : S.IsStandardRings) (x : S.kummerNormalization) : IsUnit x ↔ S.residueEval (x : E) ≠ 0 := by
  constructor
  · intro hx; exact ev_ne_zero_of_isUnit_of_le_strictHensel hS hS.kummerNormalization_le x hx
  · intro h0
    have hx0 : (x : E) ≠ 0 := fun h => h0 (by rw [h]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
    exact IsUnit.of_mul_eq_one (⟨_, CodimOne.CurvesInputs.inv_mem_Osharp_of_ev_ne_zero hS x.2 h0⟩ : S.kummerNormalization) (Subtype.ext (mul_inv_cancel₀ hx0))

theorem _root_.Foliation.CodimOne.CurvesInputs.paramPolyLocalization_isLocalHom (hS : S.IsStandardRings) :
    IsLocalHom (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom := by
  refine ⟨fun x hx => ?_⟩
  rw [isUnit_paramPolyLocalization_iff hS]
  exact (CodimOne.CurvesInputs.isUnit_Osharp_iff_ev_ne_zero hS _).1 hx

theorem _root_.Foliation.CodimOne.CurvesInputs.map_maximalIdeal_paramPolyLocalization (hS : S.IsStandardRings) [IsLocalRing (paramPolyLocalization S)] [IsLocalRing S.kummerNormalization] :
    (maximalIdeal (paramPolyLocalization S)).map (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom = maximalIdeal S.kummerNormalization := by
  obtain ⟨hreg, hspan, -⟩ := hS.kummerNormalization_regular
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, CodimOne.CurvesInputs.isUnit_Osharp_iff_ev_ne_zero hS, not_not]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_paramPolyLocalization_iff hS, not_not] at hx
    exact hx
  · have e : maximalIdeal S.kummerNormalization = Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} := by
      rw [← hspan]
    rw [e, Ideal.span_le]
    rintro a ⟨i, hi⟩
    have hnC : S.regularParams i ∈ paramPolyLocalization S := adjoin_liftField_n_le_paramPolyLocalization hS (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    have hm : (⟨S.regularParams i, hnC⟩ : paramPolyLocalization S) ∈ maximalIdeal (paramPolyLocalization S) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_paramPolyLocalization_iff hS, not_not]
      exact ev_n_eq_zero_of_isStdRg hS i
    have := Ideal.mem_map_of_mem (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom hm
    have ea : a = (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom ⟨S.regularParams i, hnC⟩ := Subtype.ext hi
    rw [ea]; exact this

end Foliation.Curves.LocalToGlobal
