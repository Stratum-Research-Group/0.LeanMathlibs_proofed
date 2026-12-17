import Foliation.CodimOne.CurvesInputs.StrictHenselizationAsNormalHenselization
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
import Foliation.CodimOne.CurvesInputs.NormalityAndDominatingValuation
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations StrictHenselianSetting CodimOne.CurvesInputs LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.isHenselizationAt_Osh_of_essentiallyEtale (hS : S.IsStandardRings)
    (hE : @Algebra.EssentiallyEtale (paramPolyLocalization S) S.kummerNormalization _ _ (Subalgebra.inclusion (paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra) :
    IsHenselizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.strictHenselization S.residueEvalKernel := by
  classical
  haveI := hS.charZero
  obtain ⟨V, hSV, hdom, htriv, hvev⟩ := CodimOne.CurvesInputs.exists_valuationSubring_dominating_Osh hS
  obtain ⟨hPpV, hEq⟩ := CodimOne.CurvesInputs.Osh_eq_henselizationAlongValuation_of_essentiallyEtale hS V hSV hdom htriv hvev hE
  have hON : ∀ x ∈ S.strictHenselization, x ∈ henselizationAlongValuation hS.isAlgClosed htriv (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) hPpV
      (CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed hS) := fun x hx => by
    have h' : x ∈ (S.strictHenselization : Set E) := hx
    rw [hEq] at h'; exact h'
  have hNO : ∀ x ∈ henselizationAlongValuation hS.isAlgClosed htriv (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) hPpV
      (CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed hS), x ∈ S.strictHenselization := fun x hx => by
    have h' : x ∈ (henselizationAlongValuation hS.isAlgClosed htriv (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) hPpV
      (CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed hS) : Set E) := hx
    rw [← hEq] at h'; exact h'
  have hDO := adjoin_coefficientFieldAndParams_le_Osh_of_isStdRg hS
  set D := Algebra.adjoin k S.coefficientFieldAndParams with hDdef
  set Pp := localizationAt D S.residueEvalKernel with hPpdef
  have hPpO : Pp ≤ S.strictHenselization := localizationAt_Pn_le_Osh_of_isStdRg hS hDO
  have hDPp : D ≤ Pp := le_localizationAt_Pn_of_isStdRg hS D
  set N := henselizationAlongValuation hS.isAlgClosed htriv Pp hPpV (CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed hS) with hNdef
  refine ⟨hDO, hS.strictHenselization_henselian, ?_⟩
  intro B _ _ _ φ hφ
  haveI : IsLocalRing B := inferInstance
  letI algDP : Algebra D Pp := (Subalgebra.inclusion hDPp).toRingHom.toAlgebra
  haveI hloc := isLocalizationAtPrime_evKernelIdeal_of_between hS hDO hDPp le_rfl (fun b hb h0 => inv_mem_localizationAt_Pn_of_ev_ne_zero_of_isStdRg hS hDO (hDPp hb) h0)
  have hunits : ∀ y : (evKernelIdeal hS D hDO).primeCompl, IsUnit (φ.toRingHom y) := by
    intro y
    have h0 : S.residueEval ((y : D) : E) ≠ 0 := y.2
    exact (hφ y).2 h0
  let φ' : Pp →+* B := IsLocalization.lift (M := (evKernelIdeal hS D hDO).primeCompl) hunits
  have hφ'D : ∀ d : D, φ' (algebraMap D Pp d) = φ d := fun d => IsLocalization.lift_eq hunits d

  have hφ'frac : ∀ (x : Pp) (a b : D), S.residueEval (b : E) ≠ 0 → (x : E) * b = a → φ' x * φ b = φ a := by
    intro x a b _ e
    have e2 : x * algebraMap D Pp b = algebraMap D Pp a := Subtype.ext e
    have := congrArg φ' e2
    rwa [_root_.map_mul, hφ'D, hφ'D] at this
  have hfrac : ∀ x : Pp, ∃ a b : D, S.residueEval (b : E) ≠ 0 ∧ (x : E) * b = a := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, he⟩ := exists_eq_div_of_mem_localizationAt_of_isStdRg hS hDO x.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, ?_⟩
    show (x : E) * b = a
    rw [he, div_mul_cancel₀ _ (fun h => hb0 (by rw [h]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS))]
  have hevfrac : ∀ (x : Pp) (a b : D), S.residueEval (b : E) ≠ 0 → (x : E) * b = a → (S.residueEval (x : E) = 0 ↔ S.residueEval (a : E) = 0) := by
    intro x a b hb0 e
    rw [← e, hS.residueEval_mul _ (hPpO x.2) _ (hDO b.2)]
    exact ⟨fun h => by rw [h, zero_mul], fun h => (mul_eq_zero.1 h).resolve_right hb0⟩
  have hφ' : IsLocalForValuation V φ' := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨a, b, hb0, e⟩ := hfrac x
      have hx0 : S.residueEval (x : E) = 0 := (hvev _ (hPpO x.2)).1 hx
      have ha0 : S.residueEval (a : E) = 0 := (hevfrac x a b hb0 e).1 hx0
      have hma : φ a ∈ maximalIdeal B := (hφ a).1 ha0
      have hub : IsUnit (φ b) := (hφ b).2 hb0
      by_contra hn
      have hu : IsUnit (φ' x) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn; exact hn
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hma
      exact hma (by rw [← hφ'frac x a b hb0 e]; exact hu.mul hub)
    · obtain ⟨a, b, hb0, e⟩ := hfrac x
      have hx0 : S.residueEval (x : E) ≠ 0 := fun h => by
        have h2 := (hvev _ (hPpO x.2)).2 h
        rw [hx] at h2; exact lt_irrefl _ h2
      have ha0 : S.residueEval (a : E) ≠ 0 := fun h => hx0 ((hevfrac x a b hb0 e).2 h)
      have hua : IsUnit (φ a) := (hφ a).2 ha0
      rw [← hφ'frac x a b hb0 e] at hua
      exact isUnit_of_mul_isUnit_left hua
  obtain ⟨ψ0, hext, hloc0, huniq⟩ := henselizationAlongValuation_universal (hac := hS.isAlgClosed) (htriv := htriv) (hS := hPpV)
    (hSn := CodimOne.CurvesInputs.localizationAt_adjoin_coefficientFieldAndParams_Pn_isIntegrallyClosed hS) hφ'
  let ιON : S.strictHenselization →+* N := (Subalgebra.inclusion (show S.strictHenselization ≤ N from hON)).toRingHom
  have hψc : ∀ c : k, ψ0 (ιON (algebraMap k S.strictHenselization c)) = algebraMap k B c := by
    intro c
    have e1 : ιON (algebraMap k S.strictHenselization c) = ⟨((algebraMap k Pp c : Pp) : E), le_henselizationAlongValuation (algebraMap k Pp c).2⟩ := rfl
    rw [e1, hext (algebraMap k Pp c)]
    have e2 : (algebraMap k Pp c) = algebraMap D Pp (algebraMap k D c) := rfl
    rw [e2, hφ'D, AlgHom.commutes]
  let ψ : S.strictHenselization →ₐ[k] B := { ψ0.comp ιON with commutes' := hψc }
  have hψapp : ∀ h : S.strictHenselization, ψ h = ψ0 ⟨h, hON _ h.2⟩ := fun h => rfl
  refine ⟨ψ, ⟨fun h hh => ?_, fun s h hsh => ?_⟩, fun ψ' ⟨hl', he'⟩ => ?_⟩
  · rw [hψapp]
    exact hloc0 _ ((hvev _ h.2).2 hh)
  · rw [hψapp]
    have e1 : (⟨(h : E), hON _ h.2⟩ : N) = ⟨((algebraMap D Pp s : Pp) : E), le_henselizationAlongValuation (algebraMap D Pp s).2⟩ :=
      Subtype.ext hsh.symm
    rw [e1, hext, hφ'D]
  · let ψ'' : N →+* B := (ψ' : S.strictHenselization →+* B).comp (Subalgebra.inclusion (show N ≤ S.strictHenselization from hNO)).toRingHom
    have h1 : ψ'' = ψ0 := by
      refine huniq ψ'' (fun x => ?_) (fun x hx => ?_)
      · obtain ⟨a, b, hb0, e⟩ := hfrac x
        have hxO : (x : E) ∈ S.strictHenselization := hPpO x.2
        have ea : ψ' ⟨(a : E), hDO a.2⟩ = φ a := he' a _ rfl
        have eb : ψ' ⟨(b : E), hDO b.2⟩ = φ b := he' b _ rfl
        have em : (⟨(x : E), hxO⟩ : S.strictHenselization) * ⟨(b : E), hDO b.2⟩ = ⟨(a : E), hDO a.2⟩ := Subtype.ext e
        have e3 : ψ' ⟨(x : E), hxO⟩ * φ b = φ a := by rw [← ea, ← eb, ← _root_.map_mul, em]
        have hub : IsUnit (φ b) := (hφ b).2 hb0
        have e4 := hφ'frac x a b hb0 e
        show ψ' ⟨(x : E), hxO⟩ = φ' x
        exact hub.mul_left_injective (e3.trans e4.symm)
      · show ψ' ⟨(x : E), hNO _ x.2⟩ ∈ maximalIdeal B
        exact hl' _ ((hvev _ (hNO _ x.2)).1 hx)
    ext h
    show ψ' h = ψ0 ⟨h, hON _ h.2⟩
    have := congrArg (fun f : N →+* B => f ⟨h, hON _ h.2⟩) h1
    simpa [ψ''] using this

end Foliation.Curves.LocalToGlobal
