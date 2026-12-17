import Foliation.CodimOne.CurvesInputs.NormalityAndDominatingValuation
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
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

variable (S) in

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.paramPolyLocalization : Subalgebra k E := localizationAt (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) S.residueEvalKernel

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_sub_of_mem_Osh (hS : S.IsStandardRings) {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) : S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  have := _root_.map_sub (evAlgHom_of_isStdRg hS) ⟨a, ha⟩ ⟨b, hb⟩
  simpa using this

theorem _root_.Foliation.CodimOne.CurvesInputs.adjoin_liftField_n_le_Osharp (hS : S.IsStandardRings) :
    Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ S.kummerNormalization := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨i, rfl⟩)
  · exact ft_subset_oSharp_of_isStdRg hS hx
  · exact hS.regularParams_mem i

theorem _root_.Foliation.CodimOne.CurvesInputs.adjoin_liftField_n_le_adjoin_coefficientFieldAndParams (hS : S.IsStandardRings) :
    Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ Algebra.adjoin k S.coefficientFieldAndParams := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (ft_le_FTaField_of_isStdRg hS hx))
  · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.inv_mem_Osharp_of_ev_ne_zero (hS : S.IsStandardRings) {b : E} (hb : b ∈ S.kummerNormalization) (h0 : S.residueEval b ≠ 0) : b⁻¹ ∈ S.kummerNormalization := by
  obtain ⟨hreg, hspan, -⟩ := hS.kummerNormalization_regular
  haveI : IsLocalRing S.kummerNormalization := hreg.toIsLocalRing
  by_contra hnot
  have hnu : ¬ IsUnit (⟨b, hb⟩ : S.kummerNormalization) := by
    rintro ⟨u, hu⟩
    apply hnot
    have e1 : b * (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization) : E) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rw [Subalgebra.coe_mul, hu] at this
      simpa using this
    rw [← eq_inv_of_mul_eq_one_right e1]; exact ((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization).2
  have hm : (⟨b, hb⟩ : S.kummerNormalization) ∈ maximalIdeal S.kummerNormalization := (mem_maximalIdeal _).2 hnu
  rw [← hspan] at hm

  have key : ∀ x ∈ Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i}, S.residueEval (x : E) = 0 := by
    intro x hx
    refine Submodule.span_induction (fun a ha => ?_) ?_ (fun a c _ _ ha hc => ?_) (fun c a _ ha => ?_) hx
    · obtain ⟨i, hi⟩ := ha
      rw [hi]
      exact ev_n_eq_zero_of_isStdRg hS i
    · simpa using StrictHenselianSetting.ev_zero_of_isStdRg hS
    · rw [Subalgebra.coe_add, hS.residueEval_add _ (hS.kummerNormalization_le a.2) _ (hS.kummerNormalization_le c.2), ha, hc, add_zero]
    · rw [smul_eq_mul, Subalgebra.coe_mul, hS.residueEval_mul _ (hS.kummerNormalization_le c.2) _ (hS.kummerNormalization_le a.2), ha, mul_zero]
  exact h0 (key _ hm)

theorem _root_.Foliation.CodimOne.CurvesInputs.paramPolyLocalization_le_Osharp (hS : S.IsStandardRings) : paramPolyLocalization S ≤ S.kummerNormalization := by
  intro x hx
  have hDO : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ S.strictHenselization := (adjoin_liftField_n_le_Osharp hS).trans hS.kummerNormalization_le
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS hDO hx
  rw [div_eq_mul_inv]
  exact mul_mem (adjoin_liftField_n_le_Osharp hS ha) (CodimOne.CurvesInputs.inv_mem_Osharp_of_ev_ne_zero hS (adjoin_liftField_n_le_Osharp hS hb) hb0)

theorem _root_.Foliation.CodimOne.CurvesInputs.Osh_eq_henselizationAlongValuation_of_essentiallyEtale [CharZero k] (hS : S.IsStandardRings) (V : ValuationSubring E) (hSV : ∀ x ∈ S.strictHenselization, x ∈ V)
    (hdom : ∀ x ∈ S.strictHenselization, V.valuation x = 1 → x⁻¹ ∈ S.strictHenselization)
    (htriv : ∀ c : k, c ≠ 0 → V.valuation (algebraMap k E c) = 1)
    (hvev : ∀ x ∈ S.strictHenselization, V.valuation x < 1 ↔ S.residueEval x = 0)
    (hE : @Algebra.EssentiallyEtale (paramPolyLocalization S) S.kummerNormalization _ _ (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra) :
    ∃ (hPpV : ∀ s ∈ localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel, s ∈ V),
      (S.strictHenselization : Set E) = henselizationAlongValuation hS.isAlgClosed htriv (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) hPpV (CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed hS) := by
  obtain ⟨instH, hmaxH⟩ := hS.strictHenselization_henselian
  have hDO := adjoin_coefficientFieldAndParams_le_Osh_of_isStdRg hS
  have hPpO : localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ S.strictHenselization := localizationAt_Pn_le_Osh_of_isStdRg hS hDO
  have hPpV : ∀ s ∈ localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel, s ∈ V := fun s hs => hSV _ (hPpO hs)
  refine ⟨hPpV, ?_⟩
  set Pp := localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel with hPpdef
  have hPpn := CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed hS
  set N := henselizationAlongValuation hS.isAlgClosed htriv Pp hPpV hPpn with hNdef
  haveI : HenselianLocalRing N := henselianLocalRing_henselizationAlongValuation
  have hNV : ∀ x ∈ N, x ∈ V := fun x hx => mem_valuationSubring_of_mem_henselizationAlongValuation hx
  have hNinv : ∀ x ∈ N, V.valuation x = 1 → x⁻¹ ∈ N := fun x hx h1 => inv_mem_henselizationAlongValuation hx h1
  have hvle : ∀ x ∈ S.strictHenselization, V.valuation x ≤ 1 := fun x hx => (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (hSV _ hx)

  have hunitv : ∀ (B : Subalgebra k E), B ≤ S.strictHenselization → ∀ b : B, IsUnit b → V.valuation (b : E) = 1 := by
    intro B hBO b hb
    obtain ⟨u, rfl⟩ := hb
    have e1 : V.valuation ((u : B) : E) * V.valuation (((u⁻¹ : Bˣ) : B) : E) = 1 := by
      rw [← _root_.map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, _root_.map_one]
    exact Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V (hvle _ (hBO (u : B).2)) (hvle _ (hBO ((u⁻¹ : Bˣ) : B).2)) e1

  have hFTaN : ∀ a ∈ S.liftFieldAlgClosure, a ∈ N := fun a ha =>
    le_henselizationAlongValuation (le_localizationAt_Pn_of_isStdRg hS _ (Algebra.subset_adjoin (Or.inl ha)))
  have hclose : ∀ y ∈ S.strictHenselization, ∃ a ∈ N, V.valuation (y - a) < 1 := by
    intro y hy
    obtain ⟨a, ha, hea⟩ := ev_surjOn_liftFieldAlgClosure_Ka_of_isStdRg hS (S.residueEval y) (hS.residueEval_mem y hy)
    refine ⟨a, hFTaN a ha, (hvev _ (sub_mem hy ha.1)).2 ?_⟩
    rw [CodimOne.CurvesInputs.ev_sub_of_mem_Osh hS hy ha.1, hea, sub_self]
  have hroot : ∀ F : E[X], F.Monic → (∀ i, F.coeff i ∈ N) → ∀ y ∈ S.strictHenselization, F.IsRoot y →
      V.valuation (F.derivative.eval y) = 1 → y ∈ N := by
    intro F hF hc y hy hr hd
    obtain ⟨a, ha, hya⟩ := hclose y hy
    exact mem_of_simple_root_near_mem N hNV hNinv F hF hc hr hd ha hya

  have hNO : N ≤ S.strictHenselization := by
    rintro x ⟨η, hη, hx⟩
    have hηO : η ∈ S.strictHenselization := by
      refine mem_of_simple_root_near_mem (V := V) S.strictHenselization hSV hdom ((minpoly Pp η).map (algebraMap Pp E))
        ((minpoly.monic hη.1.1).map _) (fun i => ?_) ((Foliation.Curves.LocalToGlobal.isRoot_map_algebraMap_iff_aeval_eq_zero _ η).2 (minpoly.aeval Pp η)) ?_
        S.strictHenselization.zero_mem (by rw [sub_zero]; exact hη.2)
      · rw [coeff_map]; exact hPpO ((minpoly Pp η).coeff i).2
      · rw [derivative_map, eval_map_algebraMap]; exact hη.1.2
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    have hA : ∀ p : Polynomial Pp, aeval η p ∈ S.strictHenselization := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset S.strictHenselization (fun s hs => hPpO hs) hηO
    rw [div_eq_mul_inv]
    exact mul_mem (hA P) (hdom _ (hA Q) hQ)

  have hC0N : paramPolyLocalization S ≤ N := by
    intro x hx
    have hDO' : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ S.strictHenselization :=
      (adjoin_liftField_n_le_Osharp hS).trans hS.kummerNormalization_le
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS hDO' hx
    have hD : ∀ z ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams), z ∈ N := fun z hz =>
      le_henselizationAlongValuation (le_localizationAt_Pn_of_isStdRg hS _ (adjoin_liftField_n_le_adjoin_coefficientFieldAndParams hS hz))
    have hb1 : V.valuation b = 1 :=
      le_antisymm (hvle _ (hDO' hb)) (not_lt.1 fun h => hb0 ((hvev _ (hDO' hb)).1 h))
    rw [div_eq_mul_inv]
    exact mul_mem (hD a ha) (hNinv _ (hD b hb) hb1)

  have hON : S.kummerNormalization ≤ N :=
    le_of_essentiallyEtale_of_simpleRootClosed (paramPolyLocalization_le_Osharp hS) hC0N hE (hunitv _ hS.kummerNormalization_le)
      (fun F hF hc y hy hr hd => hroot F hF hc y (hS.kummerNormalization_le hy) hr hd) hNinv

  have hON' : S.strictHenselization ≤ N := by
    obtain ⟨hle, hIE⟩ := hS.strictHenselization_indEtale
    letI : Algebra S.kummerNormalization S.strictHenselization := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    obtain ⟨-, ι, Rα, -, hcov, hR⟩ := hIE
    intro r hr
    obtain ⟨i, hi⟩ := hcov ⟨r, hr⟩
    let Bi : Subalgebra k E :=
      { carrier := {x | ∃ hx : x ∈ S.strictHenselization, (⟨x, hx⟩ : S.strictHenselization) ∈ Rα i}
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          exact ⟨mul_mem ha hb, (Rα i).mul_mem ha' hb'⟩
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          exact ⟨add_mem ha hb, (Rα i).add_mem ha' hb'⟩
        algebraMap_mem' := fun c => ⟨S.strictHenselization.algebraMap_mem c,
          (Rα i).algebraMap_mem (algebraMap k S.kummerNormalization c)⟩ }
    have hOB : S.kummerNormalization ≤ Bi := fun x hx => ⟨hle hx, (Rα i).algebraMap_mem ⟨x, hx⟩⟩
    have hBO : Bi ≤ S.strictHenselization := fun x hx => hx.1
    letI : Algebra S.kummerNormalization Bi := (Subalgebra.inclusion hOB).toRingHom.toAlgebra
    let f0 : Rα i ≃+* Bi :=
      { toFun := fun x => ⟨((x : S.strictHenselization) : E), (x : S.strictHenselization).2, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    have hess : Algebra.EssentiallyEtale S.kummerNormalization Bi :=
      Local.Uniformization.essentiallyEtale_of_algEquiv (hR i).2 (AlgEquiv.ofRingEquiv (f := f0) fun a => rfl)
    have hBN : Bi ≤ N := le_of_essentiallyEtale_of_simpleRootClosed hOB hON hess (hunitv _ hBO)
      (fun F hF hc y hy hr hd => hroot F hF hc y (hBO hy) hr hd) hNinv
    exact hBN ⟨hr, hi⟩
  exact Set.Subset.antisymm (fun x hx => hON' hx) (fun x hx => hNO hx)

end Foliation.Curves.LocalToGlobal
