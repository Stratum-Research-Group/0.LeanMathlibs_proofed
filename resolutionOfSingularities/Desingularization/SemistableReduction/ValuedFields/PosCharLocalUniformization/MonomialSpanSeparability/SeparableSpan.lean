import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.SpanningSet
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.MonomialSpanSeparability.PolynomialRelation
universe u

namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning

theorem isSeparable_of_span_monomials : associatedSet := by
  intro p C K _ _ _ n t hS φ hφ x
  have hp : p.Prime := hS.1
  obtain ⟨hadd, hmul, hone⟩ := ringHom_spec p C K n t hS φ hφ
  have hφ0 : φ 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    simpa using h
  let Φ : K →+ K := ⟨⟨φ, hφ0⟩, hadd⟩
  have hΦ : ∀ f, Φ f = φ f := fun _ => rfl
  obtain ⟨W, hWfd, hxW, hWst⟩ := mem_span_of_exists_denominator p C K n t hS φ hφ x
  let ψ : W →+ W :=
    { toFun := fun w => ⟨φ w, hWst w w.2⟩
      map_zero' := Subtype.ext hφ0
      map_add' := fun u w => Subtype.ext (hadd u w) }
  have hψ : ∀ (c : C) (v : W), ψ (c ^ p • v) = c • ψ v := by
    intro c v
    apply Subtype.ext
    show φ ((c ^ p • v : W) : K) = ((c • ψ v : W) : K)
    rw [Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, map_pow, hmul]
    rfl
  obtain ⟨h, hh⟩ := isAlgebraic_of_exists_relation p C W hp hS.2.1 hS.2.2.1 hWfd ψ hψ ⟨φ x, hWst x hxW⟩
  have hh' : (h : K) - φ h = φ x := congrArg Subtype.val hh
  refine ⟨h, ?_⟩
  have hpow : φ ((h : K) ^ p) = h := by
    have := hmul (h : K) 1
    rw [mul_one, hone, mul_one] at this
    exact this
  rw [← hΦ, map_sub, map_sub, hΦ, hΦ, hΦ, hpow, ← hh']
  ring

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.PBasisSpanning
