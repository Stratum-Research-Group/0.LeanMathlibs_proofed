import Foliation.AllRanks.Global.Stages.AdjoinRootUnitEtale
import Foliation.AllRanks.Global.Stages.EtaleInclusionSubalgebras
import Foliation.Curves.LocalToGlobal.ValuationSubringSimpleRoots

noncomputable section

open Polynomial

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_isEtaleInclusion_adjoin_henselRoot (V : ValuationSubring E) {C : Subalgebra k E} [IsIntegrallyClosed C]
    (hCV : ∀ c ∈ C, c ∈ V) {η : E} (hηV : η ∈ V) (G : Polynomial C) (hG : G.Monic) (hGη : aeval η G = 0)
    (hd : V.valuation (aeval η (derivative G)) = 1) :
    ∃ D : Subalgebra k E, ∃ h : C ≤ D, Stages.EtaleBaseChange.IsEtaleInclusion h ∧ η ∈ D ∧ ∀ x ∈ D, x ∈ V := by
  classical
  have hint : IsIntegral C η := ⟨G, hG, by rw [← aeval_def]; exact hGη⟩
  set H := minpoly C η with hH
  have hHm : H.Monic := minpoly.monic hint
  obtain ⟨R, hR⟩ := minpoly.isIntegrallyClosed_dvd hint hGη
  have hder : aeval η (derivative G) = aeval η (derivative H) * aeval η R := by
    rw [hR, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, minpoly.aeval, zero_mul, add_zero]
  have hHV : V.valuation (aeval η (derivative H)) ≤ 1 :=
    (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hCV hηV _)
  have hRV : V.valuation (aeval η R) ≤ 1 :=
    (Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V _).2 (Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hCV hηV _)
  have hd1 : V.valuation (aeval η (derivative H)) = 1 :=
    Foliation.Curves.LocalToGlobal.valueGroup_eq_one_of_mul_eq_one V hHV hRV (by rw [← _root_.map_mul, ← hder, hd])
  let P : StandardEtalePair C :=
    { f := H, monic_f := hHm, g := derivative H, cond := ⟨1, 0, 1, by simp⟩ }
  have hu : IsUnit (aeval η P.g) := isUnit_iff_ne_zero.2 (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hd1)
  have hmap : P.HasMap η := ⟨minpoly.aeval C η, hu⟩
  let ψ : P.Ring →ₐ[C] E := P.lift η hmap
  have hψX : ψ P.X = η := P.lift_X η hmap
  have hψa : ∀ p : Polynomial C, ψ (aeval P.X p) = aeval η p := by
    intro p; rw [← aeval_algHom_apply, hψX]
  let Pres : StandardEtalePresentation C P.Ring :=
    { P := P, x := P.X, hasMap := StandardEtalePair.hasMap_X,
      lift_bijective := by rw [StandardEtalePair.lift_X_left]; exact Function.bijective_id }
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨p, n, e⟩ := Pres.exists_mul_aeval_x_g_pow_eq_aeval_x z
    have e' : z * aeval P.X P.g ^ n = aeval P.X p := e
    have hp0 : aeval η p = 0 := by
      rw [← hψa, ← e', _root_.map_mul, hz, zero_mul]
    have hdvd : H ∣ p := minpoly.isIntegrallyClosed_dvd hint hp0
    have hX0 : aeval P.X p = 0 := by
      obtain ⟨c, rfl⟩ := hdvd
      rw [_root_.map_mul, (StandardEtalePair.hasMap_X (P := P)).1, zero_mul]
    have e'' : z * aeval P.X P.g ^ n = 0 := by rw [e', hX0]
    exact ((StandardEtalePair.hasMap_X (P := P)).2.pow n).mul_left_eq_zero.1 e''
  let D : Subalgebra k E := ψ.range.restrictScalars k
  have hiff : ∀ x, x ∈ D ↔ x ∈ ψ.range := fun x => Subalgebra.mem_restrictScalars k
  have hEtR : Algebra.Etale C ψ.range := Algebra.Etale.of_equiv (AlgEquiv.ofInjective ψ hψinj)
  obtain ⟨hCD, hEt⟩ := Stages.isEtaleOver_of_same_elements D ψ.range hiff hEtR
  refine ⟨D, hCD, hEt, (hiff η).2 ⟨P.X, hψX⟩, ?_⟩
  intro x hx
  obtain ⟨z, rfl⟩ := (AlgHom.mem_range ψ).1 ((hiff x).1 hx)
  obtain ⟨p, n, e⟩ := Pres.exists_mul_aeval_x_g_pow_eq_aeval_x z
  have e' : z * aeval P.X (derivative H) ^ n = aeval P.X p := e
  have e2 := congrArg ψ e'
  rw [_root_.map_mul, _root_.map_pow, hψa, hψa] at e2
  have hv := congrArg V.valuation e2
  rw [_root_.map_mul, _root_.map_pow, hd1, one_pow, mul_one] at hv
  rw [← Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V, hv, Foliation.Curves.LocalToGlobal.valuation_le_one_iff_mem V]
  exact Foliation.Curves.LocalToGlobal.aeval_mem_valuationSubring hCV hηV p

end Foliation.AllRanks.Global.FieldCriterion
