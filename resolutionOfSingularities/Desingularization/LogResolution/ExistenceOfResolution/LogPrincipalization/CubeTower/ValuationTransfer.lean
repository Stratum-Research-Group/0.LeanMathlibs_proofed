import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.ValuationTransfer
section
open NNReal
universe u v

section
variable {R : Type*} [CommRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.smodEq_span_pow_iff_dvd (a x y : R) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule R R)] ↔ a ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type v} [CommRing O] {O' : Type u} [CommRing O'] (e : O' ≃+* O)

include e in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.charP_transfer [CharP O p] : CharP O' p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p

include e in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.perfectRing_transfer [CharP O p] [PerfectRing O p] [CharP O' p] : PerfectRing O' p := by
  have : ExpChar O' p := ExpChar.prime (Fact.out)
  refine PerfectRing.mk ?_
  have h : (fun x : O' => x ^ p) = e.symm ∘ (frobenius O p : O → O) ∘ e := by
    funext x; simp [frobenius_def]
  show Function.Bijective (fun x : O' => x ^ p)
  rw [h]
  exact e.symm.bijective.comp ((bijective_frobenius O p).comp e.bijective)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.isAdicComplete_transfer (a : O') (h : IsAdicComplete (Ideal.span {e a}) O) : IsAdicComplete (Ideal.span {a}) O' := by
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have : e x = 0 := h.haus' (e x) (fun n => by
      have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.smodEq_span_pow_iff_dvd a x 0 n).1 (hx n)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.smodEq_span_pow_iff_dvd]
      have := map_dvd e this
      simpa using this)
    simpa using congrArg e.symm this
  · intro f hf
    obtain ⟨L, hL⟩ := h.prec' (fun n => e (f n)) (fun {m n} hmn => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.smodEq_span_pow_iff_dvd]
      have := map_dvd e ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.smodEq_span_pow_iff_dvd a _ _ m).1 (hf hmn))
      simpa using this)
    refine ⟨e.symm L, fun n => ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.smodEq_span_pow_iff_dvd]
    have := map_dvd e.symm ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.smodEq_span_pow_iff_dvd _ _ _ n).1 (hL n))
    simpa using this

variable [CharP O p] [PerfectRing O p] [CharP O' p] [PerfectRing O' p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O' where
  v := V.v.comap e.toRingHom
  le_one x := V.le_one (e x)
  eq_zero x hx := by
    have : e x = 0 := V.eq_zero (e x) hx
    simpa using congrArg e.symm this
  dvd_of_le x y hxy := by
    have := map_dvd e.symm (V.dvd_of_le (e x) (e y) hxy)
    simpa using this
  exists_val r h0 h1 := by
    obtain ⟨a, ha⟩ := V.exists_val r h0 h1
    exact ⟨e.symm a, by simp [Valuation.comap_apply, ha]⟩
  res_infinite s := by
    classical
    obtain ⟨w, hw⟩ := V.res_infinite (s.image e)
    refine ⟨e.symm w, fun x hx => ?_⟩
    have := hw (e x) (Finset.mem_image_of_mem _ hx)
    simpa [Valuation.comap_apply] using this
  complete ϖ h0 h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.isAdicComplete_transfer e ϖ (V.complete (e ϖ) (by simpa using h0) (by simpa [Valuation.comap_apply] using h1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation_v (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : O') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V).v x = V.v (e x) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.algClosed_transferValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V) := by
  intro f hm hd
  obtain ⟨x, hx⟩ := h (f.map e.toRingHom) (hm.map _)
    (by rwa [Polynomial.natDegree_map_eq_of_injective e.injective])
  refine ⟨e.symm x, ?_⟩
  have h2 : e (f.eval (e.symm x)) = (f.map e.toRingHom).eval x := by
    rw [Polynomial.eval_map]
    conv_rhs => rw [show x = e.toRingHom (e.symm x) by simp]
    rw [Polynomial.eval₂_hom]
    simp
  have : e (f.eval (e.symm x)) = 0 := by rw [h2, hx]
  simpa using congrArg e.symm this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.semiF1_transferValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V) := by
  intro N w hw hw1
  obtain ⟨τ, hτ⟩ := h N w hw hw1
  refine ⟨fun i => e.symm (τ i), fun f => ?_⟩
  rw [hτ f, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation_v]
  have hc := MvPolynomial.eval₂_comp_left e.toRingHom (ZMod.castHom (dvd_refl p) O') (fun i => e.symm (τ i)) f
  rw [show e (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O') (fun i => e.symm (τ i)) f) =
    e.toRingHom (MvPolynomial.eval₂ (ZMod.castHom (dvd_refl p) O') (fun i => e.symm (τ i)) f) from rfl, hc]
  congr 2
  · exact Subsingleton.elim _ _
  · funext i; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.aleph0_lt_card_residueClasses_transferValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (h : Cardinal.aleph0 < Cardinal.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResClasses V)) :
    Cardinal.aleph0 < Cardinal.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResClasses (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V)) := by
  let f : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResClasses V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResClasses (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation e V) := fun s => ⟨e ⁻¹' s.1, by
    obtain ⟨x, hx⟩ := s.2
    refine ⟨e.symm x, ?_⟩
    rw [hx]; ext y; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.transferValuation_v]⟩
  have hf : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    exact Set.preimage_injective.2 e.surjective (congrArg Subtype.val hst)
  have h1 := Cardinal.lift_mk_le'.2 ⟨⟨f, hf⟩⟩
  have h2 : Cardinal.aleph0 < Cardinal.lift.{u} (Cardinal.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResClasses V)) := by
    simpa using (Cardinal.lift_lt.{v, u}).2 h
  exact Cardinal.aleph0_lt_lift.1 (h2.trans_le h1)
end

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.ValuationTransfer
