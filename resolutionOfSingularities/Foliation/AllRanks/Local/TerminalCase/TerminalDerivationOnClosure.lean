import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.Splitting.StarConditionCriterion
import Foliation.CodimOne.CurvesInputs.LiftedResidueAlgebra
import Foliation.CodimOne.CurvesInputs.EvAndResElementary

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting Statement Curves.LocalToGlobal StrictHenselianSetting GradedData Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem aeval_mem_of_le {K L : IntermediateField k Ω} (hKL : K ≤ L) {a : Ω} (ha : a ∈ L) (p : K[X]) :
    aeval a p ∈ L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add]; exact L.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact L.mul_mem (hKL c.2) (pow_mem ha n)

theorem deriv_aeval_sub_mem {K L : IntermediateField k Ω} (hKL : K ≤ L) (D : Derivation k Ω Ω)
    (hD : ∀ c ∈ K, D c ∈ K) {a : Ω} (ha : a ∈ L) (p : K[X]) :
    D (aeval a p) - aeval a (derivative p) * D a ∈ L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : D (aeval a (p + q)) - aeval a (derivative (p + q)) * D a =
        (D (aeval a p) - aeval a (derivative p) * D a) + (D (aeval a q) - aeval a (derivative q) * D a) := by
      simp only [_root_.map_add]; ring
    rw [e]; exact L.add_mem hp hq
  | monomial n c =>
    have e : D (aeval a (monomial n c)) - aeval a (derivative (monomial n c)) * D a =
        a ^ n * D (c : Ω) := by
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, _root_.map_mul, _root_.map_natCast]
      show (algebraMap K Ω c) * ((n : Ω) * (a ^ (n - 1) * D a)) + a ^ n * D (algebraMap K Ω c) -
        algebraMap K Ω c * (n : Ω) * a ^ (n - 1) * D a = a ^ n * D (c : Ω)
      simp only [IntermediateField.algebraMap_apply]; ring
    rw [e]; exact L.mul_mem (pow_mem ha n) (hKL (hD _ c.2))

theorem derivation_mapsTo_ka [CharZero k] (K : IntermediateField k Ω) (D : Derivation k Ω Ω)
    (hD : ∀ c ∈ K, D c ∈ K) : ∀ a ∈ algClosureInCompletion K, D a ∈ algClosureInCompletion K := by
  intro a ha
  have hKL : K ≤ algClosureInCompletion K := Curves.Local.Derivations.le_relAlgClosure K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have halg : IsAlgebraic K a := by
    have : a ∈ algebraicClosure K Ω := ha
    exact mem_algebraicClosure_iff.mp this
  have hint : IsIntegral K a := halg.isIntegral
  have hsep : (minpoly K a).Separable := (minpoly.irreducible hint).separable
  have h1 := deriv_aeval_sub_mem hKL D hD ha (minpoly K a)
  rw [minpoly.aeval, _root_.map_zero, zero_sub] at h1
  have h2 : aeval a (derivative (minpoly K a)) * D a ∈ algClosureInCompletion K := by
    have := (algClosureInCompletion K).neg_mem h1; rwa [neg_neg] at this
  have hne : aeval a (derivative (minpoly K a)) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval K a)
  have h3 := (algClosureInCompletion K).div_mem h2 (aeval_mem_of_le hKL ha (derivative (minpoly K a)))
  rwa [mul_div_cancel_left₀ _ hne] at h3

def restrictDerivation (L : IntermediateField k Ω) (D : Derivation k Ω Ω) (h : ∀ a ∈ L, D a ∈ L) :
    Derivation k L L where
  toFun a := ⟨D a, h a a.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

theorem restrictDerivation_apply (L : IntermediateField k Ω) (D : Derivation k Ω Ω) (h : ∀ a ∈ L, D a ∈ L) (a : L) :
    ((restrictDerivation L D h a : L) : Ω) = D a := rfl

theorem phi_le_derivationOrderOn_restrict (L : IntermediateField k Ω) (D : Derivation k Ω Ω) :
    derivationOrder D ≤ derivationOrderOn L (fun a : L => D (a : Ω)) := by
  unfold derivationOrder derivationOrderOn
  refine le_iInf₂ fun h hne => ?_
  have hne' : (h : Ω) ≠ 0 := fun e => hne (Subtype.ext e)
  exact iInf₂_le (h : Ω) hne'

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Derivation k Ω Ω) (a : Ω) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

section Term

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ}

theorem anc_mapsTo_KT (hT : TS.IsTerminalSettingData) (m : Fin TS.ρ) : ∀ a ∈ S.residueField, TS.anchor m a ∈ S.residueField := by
  intro a ha
  have hS : S.IsStandardRings := hT.isStdG.toIsStandardRings
  obtain ⟨h, hO, rfl⟩ := hS.residueMap_surj a ha
  have hsh : h ∈ S.kummerNormalization := o_le_oSharp_of_isStdRg hS hO
  obtain ⟨hX, he⟩ := hT.anchor_eq_ev m h hsh
  rw [← hS.residueEval_eq_residueMap h hO]
  show TS.anchor m (S.residueEval h) ∈ S.residueField
  rw [he]; exact hS.residueEval_mem_residueField _ hX

theorem anc_mapsTo_ka (hT : TS.IsTerminalSettingData) (m : Fin TS.ρ) : ∀ a ∈ algClosureInCompletion S.residueField, TS.anchor m a ∈ algClosureInCompletion S.residueField := by
  have : CharZero k := hT.isStdG.toIsStandardRings.charZero
  exact derivation_mapsTo_ka S.residueField (TS.anchor m) (anc_mapsTo_KT hT m)

theorem scaledFrameAnchor_apply (j : Fin TS.ρ) (a : Ω) :
    TS.frame.scaledFrameAnchor S.frame j a = ∑ m, (S.frame.valuePow (TS.frame.frameExponent j) * TS.frame.frameMatrix j m) * TS.anchor m a := by
  simp only [TerminalFrame.scaledFrameAnchor, AlgebroidData.anchor, TerminalFrame.scaledFrameMatrix, derivation_sum_apply, Derivation.smul_apply, smul_eq_mul,
    Pi.smul_apply]

theorem scaledFrameAnchor_mapsTo_ka (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : ∀ a ∈ algClosureInCompletion S.residueField, TS.frame.scaledFrameAnchor S.frame j a ∈ algClosureInCompletion S.residueField := by
  intro a ha
  have hS : S.IsStandardRings := hT.isStdG.toIsStandardRings
  rw [scaledFrameAnchor_apply]
  refine (algClosureInCompletion S.residueField).sum_mem fun m _ => (algClosureInCompletion S.residueField).mul_mem ((algClosureInCompletion S.residueField).mul_mem ?_ ?_) (anc_mapsTo_ka hT m a ha)
  · exact CodimOne.CurvesInputs.xpow_mem_Ka_of_isStdRg hS (hT.isTerminalFrame.frameExponent_mem_divisibleValueGroup j)
  · exact Curves.Local.Derivations.le_relAlgClosure S.residueField (hT.isTerminalFrame.frameMatrix_mem_field j m)

theorem scaledFrameAnchor_mem_boundedDerivations (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) : TS.frame.scaledFrameAnchor S.frame j ∈ Curves.Local.Derivations.boundedDerivations k Ω :=
  algebroid_anchor_mem_boundedDerivations _ hT.isTerminalData.isAlgebroid _

theorem residueFrameDeriv_apply_eq_scaledFrameAnchor (hT : TS.IsTerminalSettingData) (j : Fin TS.ρ) (a : algClosureInCompletion S.residueField) :
    ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a := by
  have hex : ∃ θ : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField), ∀ a : algClosureInCompletion S.residueField,
      ((θ a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a :=
    ⟨restrictDerivation (algClosureInCompletion S.residueField) (TS.frame.scaledFrameAnchor S.frame j) (scaledFrameAnchor_mapsTo_ka hT j), fun a => rfl⟩
  unfold TerminalSettingData.residueFrameDeriv
  rw [dif_pos hex]
  exact hex.choose_spec a

end Term

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem terminalDerivationOnAlgClosure : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hT j
  refine ⟨residueFrameDeriv_apply_eq_scaledFrameAnchor hT j, ?_⟩
  have e : (fun a : algClosureInCompletion S.residueField => ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω)) = fun a : algClosureInCompletion S.residueField => TS.frame.scaledFrameAnchor S.frame j (a : Ω) :=
    funext (residueFrameDeriv_apply_eq_scaledFrameAnchor hT j)
  rw [e]
  refine lt_of_lt_of_le ?_ (phi_le_derivationOrderOn_restrict (algClosureInCompletion S.residueField) (TS.frame.scaledFrameAnchor S.frame j))
  exact bot_lt_iff_ne_bot.mpr (phi_ne_bot_of_boundedDerivations (scaledFrameAnchor_mem_boundedDerivations hT j))

end Foliation.AllRanks.Local.TerminalCase
