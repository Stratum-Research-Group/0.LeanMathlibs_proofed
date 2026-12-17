import Foliation.Curves.LocalToGlobal.EssEtaleLeSimpleRootClosed
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
import Foliation.CodimOne.CurvesInputs.LocalizationAtKernelOfEv
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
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
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_of_simple_root_near_mem (N : Subalgebra k E) [HenselianLocalRing N] (hNV : ∀ x ∈ N, x ∈ V)
    (hNdom : ∀ x ∈ N, V.valuation x = 1 → x⁻¹ ∈ N) (F : E[X]) (hF : F.Monic) (hc : ∀ i, F.coeff i ∈ N)
    {y a : E} (hy : F.IsRoot y) (hd : V.valuation (F.derivative.eval y) = 1) (ha : a ∈ N)
    (hya : V.valuation (y - a) < 1) : y ∈ N := by
  have hcV : ∀ i, F.coeff i ∈ V := fun i => hNV _ (hc i)
  have hyV : y ∈ V := Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V F hF hcV hy
  have haV : a ∈ V := hNV _ ha
  have hunitN : ∀ x : N, IsUnit x ↔ V.valuation (x : E) = 1 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have e1 : V.valuation ((u : N) : E) * V.valuation (((u⁻¹ : Nˣ) : N) : E) = 1 := by
        rw [← _root_.map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, _root_.map_one]
      exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hNV _ (u : N).2))
        ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hNV _ ((u⁻¹ : Nˣ) : N).2)) e1
    · intro h1
      exact IsUnit.of_mul_eq_one (⟨(x : E)⁻¹, hNdom _ x.2 h1⟩ : N)
        (Subtype.ext (mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)))
  have hmaxN : ∀ x : N, x ∈ maximalIdeal N ↔ V.valuation (x : E) < 1 := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunitN]
    have := (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hNV _ x.2)
    exact ⟨fun h => lt_of_le_of_ne this h, fun h => h.ne⟩
  have hl : F ∈ lifts N.val.toRingHom := (lifts_iff_coeff_lifts F).2 fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq', -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hF
  have hev : ∀ (p : N[X]) (x : N), (p.map N.val.toRingHom).eval (x : E) = ((p.eval x : N) : E) := by
    intro p x
    rw [eval_map, show (x : E) = N.val.toRingHom x from rfl, eval₂_at_apply]; rfl
  have hFa : V.valuation (F.eval a) < 1 := by
    have hle := Foliation.Curves.LocalToGlobal.valuation_eval_sub_eval_le V F hcV hyV haV
    rw [hy.eq_zero, sub_zero, Valuation.map_sub_swap] at hle
    exact lt_of_le_of_lt hle hya
  have hdc : ∀ i, F.derivative.coeff i ∈ V := fun i => by
    rw [coeff_derivative]; exact mul_mem (hcV _) (by exact_mod_cast natCast_mem V (i + 1))
  have hFda : V.valuation (F.derivative.eval a) = 1 := by
    have hle := Foliation.Curves.LocalToGlobal.valuation_eval_sub_eval_le V F.derivative hdc hyV haV
    have h2 : V.valuation (F.derivative.eval y - F.derivative.eval a) < 1 := by
      rw [Valuation.map_sub_swap]; exact lt_of_le_of_lt hle (by rw [Valuation.map_sub_swap]; exact hya)
    have e : F.derivative.eval a = F.derivative.eval y + -(F.derivative.eval y - F.derivative.eval a) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hd]; exact h2), hd]
  obtain ⟨b, hbr, hba⟩ := HenselianLocalRing.is_henselian q hqm ⟨a, ha⟩
    (by rw [hmaxN, ← hev, hq']; exact hFa)
    (by rw [hunitN, ← hev, ← derivative_map, hq']; exact hFda)
  have hbr' : F.IsRoot (b : E) := by rw [IsRoot, ← hq', hev, hbr.eq_zero]; rfl
  have hba' : V.valuation ((b : E) - a) < 1 := by
    have := (hmaxN _).1 hba; simpa using this
  have hyb : V.valuation (y - b) < 1 := by
    have e : y - b = (y - a) - ((b : E) - a) := by ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hya hba')
  rw [Foliation.Curves.LocalToGlobal.eq_of_isRoot_of_valuation_derivative_eq_one_of_valuation_sub_lt_one V F hcV hyV (hNV _ b.2) hy hbr' hd hyb]; exact b.2

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.adjoin_coefficientFieldAndParams_isIntegrallyClosed (hS : S.IsStandardRings) : IsIntegrallyClosed (Algebra.adjoin k S.coefficientFieldAndParams) := by
  let F := FTaField_of_isStdRg hS
  let D' : Subalgebra F E := Algebra.adjoin F (Set.range S.regularParams)
  have hind := algebraicIndependent_param_FTaField_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent
  let eq1 : MvPolynomial (Fin S.dim) F ≃ₐ[F] D' := hind.aevalEquiv
  haveI : IsIntegrallyClosed (MvPolynomial (Fin S.dim) F) := isIntegrallyClosed_mvPolynomial_fin F S.dim
  haveI : IsIntegrallyClosed D' := IsIntegrallyClosed.of_equiv eq1.toRingEquiv
  have hsub : (Algebra.adjoin k S.coefficientFieldAndParams).toSubring = D'.toSubring := SetLike.ext' (adjoin_coefficientFieldAndParams_eq_adjoin_FTaField_param hS)
  exact IsIntegrallyClosed.of_equiv (RingEquiv.subringCongr hsub).symm

theorem _root_.Foliation.CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed (hS : S.IsStandardRings) : IsIntegrallyClosed (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) := by
  have hDO := adjoin_coefficientFieldAndParams_le_Osh_of_isStdRg hS
  haveI := CodimOne.CurvesInputs.adjoin_coefficientFieldAndParams_isIntegrallyClosed hS
  letI : Algebra (Algebra.adjoin k S.coefficientFieldAndParams) (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) :=
    (Subalgebra.inclusion (le_localizationAt_Pn_of_isStdRg hS _)).toRingHom.toAlgebra
  haveI hloc := isLocalizationAtPrime_evKernelIdeal_of_between hS hDO (le_localizationAt_Pn_of_isStdRg hS _) le_rfl
    (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hDO (le_localizationAt_Pn_of_isStdRg hS _ hb) h0)
  exact isIntegrallyClosed_of_isLocalization _ (evKernelIdeal hS _ hDO).primeCompl
    (fun x hx => mem_nonZeroDivisors_of_ne_zero fun h0 => hx (by rw [h0]; exact zero_mem _))

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_valuationSubring_dominating_Osh (hS : S.IsStandardRings) :
    ∃ V : ValuationSubring E, (∀ x ∈ S.strictHenselization, x ∈ V) ∧ (∀ x ∈ S.strictHenselization, V.valuation x = 1 → x⁻¹ ∈ S.strictHenselization) ∧
      (∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1) ∧
      ∀ x ∈ S.strictHenselization, V.valuation x < 1 ↔ S.residueEval x = 0 := by
  obtain ⟨inst, hmax⟩ := hS.strictHenselization_henselian
  haveI : IsLocalRing S.strictHenselization := inst.toIsLocalRing
  obtain ⟨V, hSV, hdom, htriv⟩ := Foliation.Curves.LocalToGlobal.exists_valuationSubring_dominating S.strictHenselization
  refine ⟨V, hSV, hdom, htriv, fun x hx => ?_⟩
  have hm := hmax ⟨x, hx⟩
  have hunit : IsUnit (⟨x, hx⟩ : S.strictHenselization) ↔ V.valuation x = 1 := by
    constructor
    · rintro ⟨u, hu⟩
      have e1 : V.valuation ((u : S.strictHenselization) : E) * V.valuation (((u⁻¹ : S.strictHenselizationˣ) : S.strictHenselization) : E) = 1 := by
        rw [← _root_.map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, _root_.map_one]
      have := Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hSV _ (u : S.strictHenselization).2))
        ((Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hSV _ ((u⁻¹ : S.strictHenselizationˣ) : S.strictHenselization).2)) e1
      rwa [hu] at this
    · intro h1
      exact IsUnit.of_mul_eq_one (⟨x⁻¹, hdom _ hx h1⟩ : S.strictHenselization) (Subtype.ext (mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V h1)))
  have hle : V.valuation x ≤ 1 := (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hSV _ hx)
  show V.valuation x < 1 ↔ (x : E) ∈ S.residueEvalKernel
  rw [← hm, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
  exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne hle h⟩

end Foliation.Curves.LocalToGlobal
