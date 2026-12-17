import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AlgebraBaseChange
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) (B : EquivariantData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylorExpansion a)) ∧ supNorm (c : series j P) = ‖(a : P)‖)
  (Θ : Matrix (Fin U.M) (Fin U.M) U.O) (hΘint : ∀ a l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Θ a l : series j P))
  (G : MvPolynomial (Fin U.M) U.K') (hG : ∀ α, ‖((G.coeff α : U.K') : P)‖ ≤ 1)

noncomputable def stabilizerGroup : MvPolynomial (Fin U.M) (integralStalk U) :=
  ∑ α ∈ G.support, MvPolynomial.C (⟨seriesTruncation U H hT (G.coeff α),
    isIntegral_of_supNorm U (by rw [supNorm_truncatedTaylor]; exact hG α)⟩ : integralStalk U) *
    α.prod (fun a e => (∑ l, MvPolynomial.C (⟨Θ a l, hΘint a l⟩ : integralStalk U) * MvPolynomial.X l) ^ e)

lemma eval_perturbedPolynomial {S : Type*} [CommRing S] (φ : U.O →+* S) (v : Fin U.M → S) :
    MvPolynomial.eval₂ (φ.comp (integralStalk U).subtype) v (stabilizerGroup U H hT Θ hΘint G hG) =
      MvPolynomial.eval₂ (φ.comp (seriesTruncation U H hT)) (fun a => ∑ l, φ (Θ a l) * v l) G := by
  conv_rhs => rw [MvPolynomial.as_sum G]
  simp only [stabilizerGroup, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, Finsupp.prod, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, RingHom.comp_apply, Subring.coe_subtype]

noncomputable def stalkLinearMap : U.O →+* PowerSeries U.OO := (PowerSeries.map U.jO).comp (substitutionStalkHom U B)

noncomputable def algebraLinearMap : U.AA →+* PowerSeries U.OO := (PowerSeries.map U.jA).comp (substitutionAlgebraHom U B)

lemma linearMapRing_fieldInclusion (z : U.K') : algebraLinearMap U B (fieldInclusion U z) = stalkLinearMap U B (U.taylorExpansion z) := by
  have hpt := RingHom.congr_fun (substMapIntegers_taylor U B) z
  simp only [RingHom.comp_apply] at hpt
  ext n
  simp only [algebraLinearMap, stalkLinearMap, RingHom.comp_apply, PowerSeries.coeff_map, substMapRing_fieldInclusion, hpt, ringEmbedding_fieldInclusion]

lemma shiftMap_basisElement (m : Fin U.M) : substitutionAlgebraHom U B (algebraEmbedding U m) = PowerSeries.C (algebraEmbedding U m) := by
  apply map_injective_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_substMapRing, PowerSeries.map_C, algebraEmbedding, B.invariant]; rfl

lemma linearMapRing_ringBasisElement (m : Fin U.M) : algebraLinearMap U B (algebraEmbedding U m) = PowerSeries.C (U.jA (algebraEmbedding U m)) := by
  rw [algebraLinearMap, RingHom.comp_apply, shiftMap_basisElement, PowerSeries.map_C]

theorem phiMap_eq {h : P ≃ₐ[k] P} {σ : Fin j → series j P} (hact : U.IsAction h H σ)
    (hβ : H (U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylorExpansion (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)))
    (hΘ : ∀ a, H (U.jA (algebraVariable U a)) = ∑ l, U.jO (Θ a l) * U.jA (algebraVariable U l)) :
    MvPolynomial.eval₂ ((stalkLinearMap U B).comp (integralStalk U).subtype) (fun a => algebraLinearMap U B (algebraVariable U a))
        (stabilizerGroup U H hT Θ hΘint G hG) =
      PowerSeries.rescale (U.jO (algebraMap P U.O (B.lam / h B.lam)))
        (PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)
          (substitutionAlgebraHom U B (MvPolynomial.eval₂ (fieldInclusion U) (algebraVariable U) G))) := by
  set χO := U.jO (algebraMap P U.O (B.lam / h B.lam))
  set Rc : U.AA →+* PowerSeries U.OO := (PowerSeries.rescale χO).comp
    ((PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)).comp (substitutionAlgebraHom U B)) with hRc
  have hfix : ∀ m, H (U.jA (algebraEmbedding U m)) = U.jA (algebraEmbedding U m) := fun m => hact.2.1 (U.h m)
  have hpT := fun z => RingHom.congr_fun (substMapIntegers_truncatedTaylor U B H hT hact hβ) z
  simp only [RingHom.comp_apply] at hpT
  have hf : (stalkLinearMap U B).comp (seriesTruncation U H hT) = Rc.comp (fieldInclusion U) := by
    ext z n
    simp only [Rc, stalkLinearMap, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_rescale, hpT,
      substMapRing_fieldInclusion, map_mul, map_pow, ringEmbedding_fieldInclusion, RingEquiv.coe_toRingHom, χO, integersEmbedding_truncatedTaylor]
  have hRe : ∀ m, Rc (algebraEmbedding U m) = PowerSeries.C (U.jA (algebraEmbedding U m)) := by
    intro m
    simp only [Rc, RingHom.comp_apply, shiftMap_basisElement, PowerSeries.map_C, RingEquiv.coe_toRingHom, hfix,
      rescale_C_apply]
  have hv : ∀ a, ∑ l, stalkLinearMap U B (Θ a l) * algebraLinearMap U B (algebraVariable U l) = Rc (algebraVariable U a) := by
    intro a
    have e1 : Rc (algebraVariable U a) = ∑ m, stalkLinearMap U B (seriesTruncation U H hT (algebraBaseChange U a m)) * PowerSeries.C (U.jA (algebraEmbedding U m)) := by
      rw [ringGenerator_eq, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hRe, ← RingHom.comp_apply Rc (fieldInclusion U), ← hf, RingHom.comp_apply]
    rw [e1]
    simp only [ringGenerator_eq U, map_sum, map_mul, linearMapRing_fieldInclusion, linearMapRing_ringBasisElement, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← theta_relation U H hT hact Θ hΘ a m, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  rw [eval_perturbedPolynomial]
  change _ = Rc (MvPolynomial.eval₂ (fieldInclusion U) (algebraVariable U) G)
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  congr 1
  funext a
  exact hv a

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
