import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.PrincipalUnitFactorization
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : Polynomial Ω}
  {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} {i : S.Index} {w₀ θ₀ U' : Ω}

noncomputable def substitution (S : MonomialChart w l) (i : S.Index) (w₀ θ₀ : Ω) : Subalgebra (valuationRing k w) Ω :=
  center w (Algebra.adjoin (valuationRing k w) (insert θ₀ (Set.range (update S i w₀))))

theorem t_zero_mem_baseSubring (o : Option S.Index) : update S i w₀ o ∈ substitution S i w₀ θ₀ :=
  mem_center_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨o, rfl⟩))

theorem theta_zero_mem_baseSubring : θ₀ ∈ substitution S i w₀ θ₀ := mem_center_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem nu_mem_baseSubring : valuationAt S i w₀ ∈ substitution S i w₀ θ₀ := by
  rcases valuation_cases S i w₀ with hn | hn <;> rw [hn]
  · have := t_zero_mem_baseSubring (S := S) (i := i) (w₀ := w₀) (θ₀ := θ₀) (some i)
    rwa [update_self] at this
  · exact one_mem _

theorem ExpansionHypotheses.sumBound_le (h : ExpansionHypotheses S θ G Gt i w₀ θ₀ U') : ∀ x ∈ substitution S i w₀ θ₀, w x ≤ 1 := fun _ hx =>
  center_le_one (adjoin_le_one (by
    rintro y (rfl | ⟨o, rfl⟩)
    · exact h.initialTheta_le
    · exact h.initialParam_le o)) hx

noncomputable def constantCoeff (S : MonomialChart w l) (i : S.Index) (w₀ θ₀ : Ω) : Option S.Index → substitution S i w₀ θ₀ :=
  fun o => ⟨update S i w₀ o, t_zero_mem_baseSubring o⟩

noncomputable def centerPoint (S : MonomialChart w l) (i : S.Index) (w₀ θ₀ : Ω) : substitution S i w₀ θ₀ := ⟨θ₀, theta_zero_mem_baseSubring⟩

noncomputable def powerSeries (S : MonomialChart w l) (i : S.Index) (w₀ θ₀ : Ω) : Option S.Index → PowerSeries (substitution S i w₀ θ₀) :=
  fun o => Option.elim o
    (PowerSeries.C (constantCoeff S i w₀ θ₀ none) *
      (if i.isLeft then PowerSeries.mk (fun n => (-1 : substitution S i w₀ θ₀) ^ n) else 1))
    (fun j => PowerSeries.C (constantCoeff S i w₀ θ₀ (some j)) +
      if j = i then PowerSeries.C (⟨valuationAt S i w₀, nu_mem_baseSubring⟩ : substitution S i w₀ θ₀) * PowerSeries.X else 0)

theorem coe_eval_constantCoeff (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    ((eval (constantCoeff S i w₀ θ₀) (centerPoint S i w₀ θ₀) H : substitution S i w₀ θ₀) : Ω) = eval (update S i w₀) θ₀ H :=
  (eval_lift _ t_zero_mem_baseSubring theta_zero_mem_baseSubring H).symm

theorem constantCoeff_binomialSeries (o : Option S.Index) :
    PowerSeries.constantCoeff (powerSeries S i w₀ θ₀ o) = constantCoeff S i w₀ θ₀ o := by
  cases o with
  | none => by_cases hi : i.isLeft <;> simp [powerSeries, hi]
  | some j =>
    by_cases hj : j = i <;>
      simp only [powerSeries, Option.elim, hj, if_true, if_false, RingHom.map_add, map_mul, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, add_zero]

theorem one_add_X_mul_geometricSeries {R : Type*} [CommRing R] :
    (1 + PowerSeries.X) * PowerSeries.mk (fun n => (-1 : R) ^ n) = 1 := by
  ext n
  rw [add_mul, one_mul, map_add]
  cases n with
  | zero => simp [PowerSeries.coeff_mk]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simp [pow_succ]

theorem binomialSeries_X (j : Fin S.r) : powerSeries S i w₀ θ₀ (some (Sum.inl j)) =
    PowerSeries.C (constantCoeff S i w₀ θ₀ (some (Sum.inl j))) * (if Sum.inl j = i then 1 + PowerSeries.X else 1) := by
  by_cases hj : Sum.inl j = i
  · subst hj
    have e : (⟨valuationAt S (Sum.inl j) w₀, nu_mem_baseSubring⟩ : substitution S (Sum.inl j) w₀ θ₀) = constantCoeff S (Sum.inl j) w₀ θ₀ (some (Sum.inl j)) :=
      Subtype.ext (by show valuationAt S (Sum.inl j) w₀ = update S (Sum.inl j) w₀ (some (Sum.inl j)); rw [update_self]; rfl)
    simp only [powerSeries, Option.elim_some, if_true, e]
    ring
  · simp [powerSeries, hj]

namespace ExpansionHypotheses
variable (h : ExpansionHypotheses S θ G Gt i w₀ θ₀ U')
include h

theorem binomialSeries_mul_eq : powerSeries S i w₀ θ₀ none * ∏ j, powerSeries S i w₀ θ₀ (some (Sum.inl j)) =
      algebraMap (valuationRing k w) (PowerSeries (substitution S i w₀ θ₀)) (valuationRingUniformizer S) ∧
    ∏ j, powerSeries S i w₀ θ₀ (some (Sum.inl j)) ≠ 0 := by
  have hc : constantCoeff S i w₀ θ₀ none * ∏ j, constantCoeff S i w₀ θ₀ (some (Sum.inl j)) = algebraMap (valuationRing k w) (substitution S i w₀ θ₀) (valuationRingUniformizer S) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
    show update S i w₀ none * ∏ j, update S i w₀ (some (Sum.inl j)) = algebraMap k Ω S.π
    rw [mul_comm, update_none]; exact h.prod_update.1
  have hp : ∏ j, powerSeries S i w₀ θ₀ (some (Sum.inl j)) =
      PowerSeries.C (∏ j, constantCoeff S i w₀ θ₀ (some (Sum.inl j))) *
        ∏ j : Fin S.r, (if Sum.inl j = i then 1 + PowerSeries.X else 1) := by
    simp only [binomialSeries_X, Finset.prod_mul_distrib, map_prod]
  refine ⟨?_, ?_⟩
  · rw [hp, PowerSeries.algebraMap_apply, ← hc, map_mul]
    rcases i with ii | ii
    · have e1 : ∏ j : Fin S.r, (if (Sum.inl j : S.Index) = Sum.inl ii then (1 + PowerSeries.X : PowerSeries (substitution S (Sum.inl ii) w₀ θ₀)) else 1)
          = 1 + PowerSeries.X := by
        simp only [Sum.inl.injEq]
        rw [Finset.prod_ite_eq' Finset.univ ii]; simp
      rw [e1]
      simp only [powerSeries, Option.elim_none, Sum.isLeft_inl, if_true]
      rw [show ∀ a b c d : PowerSeries (substitution S (Sum.inl ii) w₀ θ₀), a * b * (c * d) = a * c * (d * b) by intros; ring,
        one_add_X_mul_geometricSeries, mul_one]
    · have e1 : ∏ j : Fin S.r, (if (Sum.inl j : S.Index) = Sum.inr ii then (1 + PowerSeries.X : PowerSeries (substitution S (Sum.inr ii) w₀ θ₀)) else 1)
          = 1 := by
        simp
      rw [e1]
      simp only [powerSeries, Option.elim_none, Sum.isLeft_inr]
      simp
  · rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have h1 := congrArg PowerSeries.constantCoeff h0
    rw [constantCoeff_binomialSeries, map_zero] at h1
    have h2 : update S i w₀ (some (Sum.inl j)) = 0 := congrArg Subtype.val h1
    exact (Finset.prod_ne_zero_iff.1 h.prod_update.2) j (Finset.mem_univ j) h2

theorem exists_thetaSeries :
    ∃ Th, eval (powerSeries S i w₀ θ₀) Th h.multiplicativeGroup = 0 ∧ PowerSeries.constantCoeff Th = centerPoint S i w₀ θ₀ :=
  exists_root_hensel h.factor_monic (constantCoeff S i w₀ θ₀) (centerPoint S i w₀ θ₀)
    (Subtype.ext (by rw [coe_eval_constantCoeff, h.isRoot_zero]; rfl))
    (center_isUnit _ (by rw [coe_eval_constantCoeff]; exact h.close_eq h.derivative_spec)) _ constantCoeff_binomialSeries

noncomputable def thetaSet : PowerSeries (substitution S i w₀ θ₀) := Classical.choose h.exists_thetaSeries

theorem thetaSeries_isRoot : eval (powerSeries S i w₀ θ₀) h.thetaSet h.multiplicativeGroup = 0 := (Classical.choose_spec h.exists_thetaSeries).1

theorem constantCoeff_thetaSeries : PowerSeries.constantCoeff h.thetaSet = centerPoint S i w₀ θ₀ := (Classical.choose_spec h.exists_thetaSeries).2

theorem constantCoeff_eval (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    PowerSeries.constantCoeff (eval (powerSeries S i w₀ θ₀) h.thetaSet H) = eval (constantCoeff S i w₀ θ₀) (centerPoint S i w₀ θ₀) H := by
  rw [Desingularization.SemistableReduction.RegularModels.ChartExpansion.BinomialSeriesExpansion.constantCoeff_eval, h.constantCoeff_thetaSeries,
    show (fun o => PowerSeries.constantCoeff (powerSeries S i w₀ θ₀ o)) = constantCoeff S i w₀ θ₀ from
      _root_.funext constantCoeff_binomialSeries]

theorem evalHom_eq_eval_map {T : Type*} [CommRing T] [Algebra (valuationRing k w) T] (a : Option S.Index → T) (x : T)
    (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) : eval a x H = (H.map (MvPolynomial.aeval a).toRingHom).eval x := by
  rw [Polynomial.eval_map]; rfl

theorem exists_lift : LiftingData k w (translatedCoordinate S) θ (powerSeries S i w₀ θ₀) h.thetaSet where
  ker {H} hH := by
    have hF0 : (specialization H (translatedCoordinate S)).eval θ = 0 := by rw [eval_spec]; exact hH
    have hFc : ∀ n, (specialization H (translatedCoordinate S)).coeff n ∈ S.base := by
      intro n; rw [specialization, Polynomial.coeff_map]; exact aeval_mem_ideal S _
    obtain ⟨Q, hQ, hFQ⟩ := h.std.2.2.1 (specialization H (translatedCoordinate S)) hFc hF0
    have hl : Q ∈ Polynomial.lifts (MvPolynomial.aeval (R := valuationRing k w) (translatedCoordinate S)).toRingHom := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      obtain ⟨c, hc⟩ := chartRingHom_surjective S (hQ n)
      exact ⟨c, hc⟩
    obtain ⟨Qt, hQt⟩ := (Polynomial.mem_lifts Q).1 hl
    have e : specialization H (translatedCoordinate S) = specialization (h.multiplicativeGroup * Qt) (translatedCoordinate S) := by
      have hG' : h.multiplicativeGroup.map (MvPolynomial.aeval (translatedCoordinate S)).toRingHom = G := h.factor_spec
      show _ = (h.multiplicativeGroup * Qt).map (MvPolynomial.aeval (translatedCoordinate S)).toRingHom
      rw [Polynomial.map_mul, hG', hQt]; exact hFQ
    have hm := map_eq_of_spec S h.indep (powerSeries S i w₀ θ₀) h.binomialSeries_mul_eq.1 h.binomialSeries_mul_eq.2 e
    rw [h.evalHom_eq_eval_map, hm, Polynomial.map_mul, eval_mul, ← h.evalHom_eq_eval_map, h.thetaSeries_isRoot, zero_mul]
  unit H h1 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, h.constantCoeff_eval]
    exact center_isUnit _ (by rw [coe_eval_constantCoeff]; exact h.close_eq h1)

noncomputable def thetaDerivative : S.R →ₐ[valuationRing k w] PowerSeries (substitution S i w₀ θ₀) :=
  (liftAlgHom h.exists_lift).comp (Subalgebra.equivOfEq _ _ h.remainder_eq).toAlgHom

noncomputable def theta : S.R →ₐ[valuationRing k w] PowerSeries Ω :=
  (PowerSeries.mapAlgHom (substitution S i w₀ θ₀).val).comp h.thetaDerivative

theorem derivative_thetaSeries_spec (x : S.R) {H1 H2 : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} (h2 : w (eval (translatedCoordinate S) θ H2) = 1)
    (hx : (x : Ω) * eval (translatedCoordinate S) θ H2 = eval (translatedCoordinate S) θ H1) :
    h.thetaDerivative x * eval (powerSeries S i w₀ θ₀) h.thetaSet H2 = eval (powerSeries S i w₀ θ₀) h.thetaSet H1 :=
  liftAlgHom_spec h.exists_lift _ h2 hx

theorem derivative_thetaSeries_apply_t (o : Option S.Index) (g : S.R) (hg : (g : Ω) = translatedCoordinate S o) : h.thetaDerivative g = powerSeries S i w₀ θ₀ o := by
  have := h.derivative_thetaSeries_spec g (H1 := Polynomial.C (MvPolynomial.X o)) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one, eval_C, MvPolynomial.aeval_X, hg])
  rwa [map_one, mul_one, eval_C, MvPolynomial.aeval_X] at this

theorem derivative_thetaSeries_apply_theta (g : S.R) (hg : (g : Ω) = θ) : h.thetaDerivative g = h.thetaSet := by
  have := h.derivative_thetaSeries_spec g (H1 := Polynomial.X) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one, eval_X, hg])
  rwa [map_one, mul_one, eval_X] at this

theorem coeff_thetaSeries (g : S.R) (n : ℕ) :
    PowerSeries.coeff n (h.theta g) = ((PowerSeries.coeff n (h.thetaDerivative g) : substitution S i w₀ θ₀) : Ω) := by
  simp [ExpansionHypotheses.theta, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]

end ExpansionHypotheses

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
