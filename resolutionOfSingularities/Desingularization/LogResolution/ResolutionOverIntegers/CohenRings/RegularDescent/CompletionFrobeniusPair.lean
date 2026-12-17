import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RestrictedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisPairAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.TeichmullerLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace PBasisPairQuotient

open MvPolynomial IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement

variable {p : ℕ}

theorem isPBasis_quotient_adicCompletion (hp : p.Prime) {L : Type u} [CommRing L] [IsNoetherianRing L] {d : ℕ} {t : Fin d → L}
    (hB : NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : L)}) (t i))) (cc : Ideal L)
    (hN : IsNoetherianRing (AdicCompletion cc L)) :
    NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion cc L)})
      (algebraMap L (AdicCompletion cc L) (t i))) := by
  set S' := AdicCompletion cc L
  set ι := algebraMap L S'
  have hfg : cc.FG := Ideal.fg_of_isNoetherianRing cc
  have hcS' : IsAdicComplete (cc.map ι) S' := AdicCompletion.isAdicComplete_self cc hfg
  set Kp : Ideal L := Ideal.span {(p : L)}
  set Kp' : Ideal S' := Ideal.span {(p : S')}
  have hKle : Kp ≤ Kp'.comap ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show ι (p : L) ∈ Kp'
    rw [map_natCast]; exact Ideal.mem_span_singleton_self _
  set f : L ⧸ Kp →+* S' ⧸ Kp' := Ideal.quotientMap Kp' ι hKle
  have hBp : ((p : ℕ) : L ⧸ Kp) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Kp), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hB'p : ((p : ℕ) : S' ⧸ Kp') = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Kp'), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hJmap : (cc.map (Ideal.Quotient.mk Kp)).map f = (cc.map ι).map (Ideal.Quotient.mk Kp') := by
    rw [Ideal.map_map, Ideal.map_map, Ideal.quotientMap_comp_mk]
  have hcB' := isAdicComplete_map_quotient _ hcS' Kp'
  rw [← hJmap] at hcB'
  have hlev := isPBasis_map_of_isAdicComplete hp hBp hB'p hB f (cc.map (Ideal.Quotient.mk Kp)) (hfg.map _) hcB' ?_ ?_
  · simpa only [f, Ideal.quotientMap_mk] using hlev
  · rw [hJmap]
    intro n b'
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective b'
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L n s')
    refine ⟨Ideal.Quotient.mk Kp x, ?_⟩
    rw [Ideal.quotientMap_mk, ← map_sub, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (sub_algebraMap_mem_of_eval_eq cc hfg s' x hx.symm)
  · rw [hJmap]
    intro n b hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.quotientMap_mk, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hb
    obtain ⟨y, hy, hyx⟩ := hb
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hyx
    obtain ⟨z, hz⟩ := hyx
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval cc L n z)
    have hev : AdicCompletion.eval cc L n (ι x) = Submodule.Quotient.mk x := by
      show AdicCompletion.eval cc L n (algebraMap L (AdicCompletion cc L) x) = _
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of]; simp
    have hιx : ι x = y - (p : L) • z := by
      rw [Algebra.smul_def, map_natCast]; linear_combination hz
    have h3 : (Submodule.Quotient.mk x : L ⧸ (cc ^ n • ⊤ : Submodule L L)) =
        Submodule.Quotient.mk (-((p : L) * w)) := by
      rw [← hev, hιx, map_sub, map_smul, eval_eq_zero_of_mem_map_pow cc hfg y hy, ← hw, zero_sub,
        ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_neg]
      rfl
    rw [Submodule.Quotient.eq, sub_neg_eq_add, smul_eq_mul, Ideal.mul_top] at h3
    rw [← Ideal.map_pow]
    have e : Ideal.Quotient.mk Kp x = Ideal.Quotient.mk Kp (x + (p : L) * w) := by
      rw [Ideal.Quotient.eq, sub_add_cancel_left]
      exact Kp.neg_mem (Kp.mul_mem_right w (Ideal.mem_span_singleton_self _))
    rw [e]
    exact Ideal.mem_map_of_mem _ h3

end PBasisPairQuotient

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
