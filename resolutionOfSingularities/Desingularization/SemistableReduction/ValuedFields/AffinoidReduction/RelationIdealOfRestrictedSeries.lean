import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TateAlgebraSeries
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

lemma quotient_isUltrametric {R : Type u} [SeminormedCommRing R] [IsUltrametricDist R] (I : Ideal R)
    (a b : R ⧸ I) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, rfl, hr⟩ := Ideal.Quotient.norm_mk_lt a hε
  obtain ⟨s, rfl, hs⟩ := Ideal.Quotient.norm_mk_lt b hε
  calc ‖Ideal.Quotient.mk I r + Ideal.Quotient.mk I s‖ = ‖Ideal.Quotient.mk I (r + s)‖ := by
        rw [_root_.map_add]
    _ ≤ ‖r + s‖ := Ideal.Quotient.norm_mk_le I _
    _ ≤ max ‖r‖ ‖s‖ := IsUltrametricDist.norm_add_le_max r s
    _ < max ‖Ideal.Quotient.mk I r‖ ‖Ideal.Quotient.mk I s‖ + ε := by
        rcases le_total ‖r‖ ‖s‖ with h | h
        · rw [max_eq_right h]; exact hs.trans_le (by gcongr; exact le_max_right _ _)
        · rw [max_eq_left h]; exact hr.trans_le (by gcongr; exact le_max_left _ _)

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} (hι : ∀ c, ‖ι c‖ = ‖c‖)
  {M M' : ℕ} {x : Fin M → P} {x' : Fin M' → P}

noncomputable def relationPolynomial (ι : F →+* P) (x' : Fin M' → P) : Set (TateCarrier (Fin M') F) :=
  tatePolynomial '' {Q | MvPolynomial.eval₂ ι x' Q = 0}

noncomputable def relationIdeal (ι : F →+* P) (x' : Fin M' → P) : Ideal (TateCarrier (Fin M') F) :=
  (Ideal.span (relationPolynomial ι x')).closure

instance instIsClosedRelationIdeal : IsClosed (relationIdeal ι x' : Set (TateCarrier (Fin M') F)) := by
  rw [relationIdeal, Ideal.coe_closure]; exact isClosed_closure

lemma relations_le {Q : MvPolynomial (Fin M') F} (hQ : MvPolynomial.eval₂ ι x' Q = 0) :
    tatePolynomial Q ∈ relationIdeal ι x' :=
  show tatePolynomial Q ∈ ((relationIdeal ι x' : Ideal _) : Set (TateCarrier (Fin M') F)) by
    rw [relationIdeal, Ideal.coe_closure]; exact subset_closure (Ideal.subset_span ⟨Q, hQ, rfl⟩)

lemma eval_C {R : Type u} [NormedCommRing R] [IsUltrametricDist R] {σ : Type} (φ : F →+* R)
    (w : σ → R) (c : F) : tateEval φ w (tateCoeff c) = φ c := by
  have := eval_polynomial (φ := φ) (w := w) (MvPolynomial.C c)
  rwa [show tatePolynomial (MvPolynomial.C c) = (tateCoeff c : TateCarrier σ F) from MvPolynomial.eval₂_C _ _ _,
    MvPolynomial.eval₂_C] at this

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} {M M' s : ℕ} {x : Fin M → P} {x' : Fin M' → P}
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

def IsRestrictedCoeff (ι : F →+* P) (x : Fin M → P) (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) : Prop :=
  ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
      (φ : F →+* R) (z : Fin M → R), (∀ c, ‖φ c‖ ≤ ‖c‖) → ‖(1 : R)‖ ≤ 1 → (∀ a, ‖z a‖ ≤ 1) →
      (∀ Gk : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x Gk = 0 →
        MvPolynomial.eval₂ φ z Gk = 0) →
      (∀ l, ‖MvPolynomial.eval₂ φ z (G l)‖ ≤ ε) →
      ∀ c : MvPowerSeries (Fin M) F, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted c → evalRing ι x c = 0 → evalRing φ z c = 0

lemma eval_sub_linear (ℓ : Fin M → MvPolynomial (Fin M') F) (Q : MvPolynomial (Fin M) F) :
    tateEval tateCoeff (fun a => tatePolynomial (ℓ a)) (tatePolynomial Q) = (tatePolynomial (MvPolynomial.bind₁ ℓ Q) : TateCarrier (Fin M') F) := by
  rw [eval_polynomial]
  change _ = MvPolynomial.eval₂Hom tateCoeff tateVariable (MvPolynomial.bind₁ ℓ Q)
  rw [MvPolynomial.eval₂Hom_bind₁]; rfl

lemma eval_bind (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (Q : MvPolynomial (Fin M) F) :
    MvPolynomial.eval₂ ι x' (MvPolynomial.bind₁ ℓ Q) = MvPolynomial.eval₂ ι x Q := by
  change MvPolynomial.eval₂Hom ι x' (MvPolynomial.bind₁ ℓ Q) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  simp only [MvPolynomial.coe_eval₂Hom, hℓ]

set_option maxHeartbeats 1600000 in
lemma ker_eq_span_relations (π : TateCarrier (Fin M') F →+* R) (hπn : ∀ r, ‖π r‖ ≤ ‖r‖) (hπc : Continuous π)
    (hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → π (tatePolynomial A) = 0)
    (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) (hRestrictedCoeff : IsRestrictedCoeff ι x G ε)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(tatePolynomial (ℓ a) : TateCarrier (Fin M') F)‖ ≤ 1)
    (hG : ∀ l, ∃ L : MvPolynomial (Fin M') F, ‖(tatePolynomial L : TateCarrier (Fin M') F)‖ ≤ ε ∧
      MvPolynomial.eval₂ ι x' L = MvPolynomial.eval₂ ι x (G l))
    (c : TateCarrier (Fin M) F) (hc : tateEval ι x c = 0) : π (tateEval tateCoeff (fun a => tatePolynomial (ℓ a)) c) = 0 := by
  have hC : ∀ c : F, ‖(tateCoeff c : TateCarrier (Fin M') F)‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [← map_one π]; exact (hπn 1).trans norm_one_restrictedSeries
  have hφ' : ∀ c, ‖(π.comp tateCoeff) c‖ ≤ ‖c‖ := fun c => (hπn _).trans (hC c)
  have hz : ∀ a, ‖(π ∘ fun a => tatePolynomial (ℓ a)) a‖ ≤ 1 := fun a => (hπn _).trans (hℓ1 a)
  have hπpoly : ∀ Q : MvPolynomial (Fin M) F, MvPolynomial.eval₂ (π.comp tateCoeff)
      (π ∘ fun a => tatePolynomial (ℓ a)) Q = π (tatePolynomial (MvPolynomial.bind₁ ℓ Q)) := by
    intro Q
    rw [← eval_sub_linear, eval_polynomial, MvPolynomial.eval₂_comp_left]
  have h := hRestrictedCoeff R (π.comp tateCoeff) (π ∘ fun a => tatePolynomial (ℓ a)) hφ' h1R hz
    (fun Gk hGk => by
      rw [hπpoly]
      exact hπJ _ (by rw [eval_bind ℓ hℓ, hGk]))
    (fun l => by
      obtain ⟨L, hL1, hL2⟩ := hG l
      have h0 := hπJ (MvPolynomial.bind₁ ℓ (G l) - L) (by
        rw [MvPolynomial.eval₂_sub, eval_bind ℓ hℓ, hL2, sub_self])
      rw [_root_.map_sub, _root_.map_sub, sub_eq_zero] at h0
      rw [hπpoly, h0]
      exact (hπn _).trans hL1)
    (series c) (isRestricted_series c) hc
  rw [map_eval hC norm_one_restrictedSeries hℓ1 π hπc]
  exact h

set_option maxHeartbeats 1600000 in
lemma relationIdeal_eq_span (π : TateCarrier (Fin M') F →+* R) (hπn : ∀ r, ‖π r‖ ≤ ‖r‖) (hπc : Continuous π)
    (hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → π (tatePolynomial A) = 0)
    (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx : ∀ a, ‖x a‖ ≤ 1)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(tatePolynomial (ℓ a) : TateCarrier (Fin M') F)‖ ≤ 1)
    (key : ∀ c : TateCarrier (Fin M) F, tateEval ι x c = 0 → π (tateEval tateCoeff (fun a => tatePolynomial (ℓ a)) c) = 0)
    (q : Fin M' → MvPolynomial (Fin M) F) (hq : ∀ b, MvPolynomial.eval₂ ι x (q b) = x' b)
    (d : Fin M' → TateCarrier (Fin M) F) (hd1 : ∀ b, ‖d b‖ ≤ 1) (hd : ∀ b, tateEval ι x (d b) = x' b)
    (c' : TateCarrier (Fin M') F) (hc' : tateEval ι x' c' = 0) : π c' = 0 := by
  have hC : ∀ c : F, ‖(tateCoeff c : TateCarrier (Fin M') F)‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have hC' : ∀ c : F, ‖(tateCoeff c : TateCarrier (Fin M) F)‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have hDc : Continuous (tateEvalHom hC norm_one_restrictedSeries hℓ1) := continuous_eval hC norm_one_restrictedSeries hℓ1
  have hψc : Continuous (tateEvalHom hι h1P hx) := continuous_eval hι h1P hx
  have hcd : tateEval ι x (tateEval tateCoeff d c') = 0 := by
    have := map_eval hC' norm_one_restrictedSeries hd1 (tateEvalHom hι h1P hx) hψc c'
    rw [show (tateEvalHom hι h1P hx).comp tateCoeff = ι from RingHom.ext fun c => _root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.eval_C ι x c,
      show (⇑(tateEvalHom hι h1P hx) ∘ d) = x' from funext hd] at this
    exact this.trans hc'
  have h2 := key _ hcd
  have e1 : tateEval tateCoeff (fun a => tatePolynomial (ℓ a)) (tateEval tateCoeff d c') =
      tateEval tateCoeff (⇑(tateEvalHom hC norm_one_restrictedSeries hℓ1) ∘ d) c' := by
    have := map_eval hC' norm_one_restrictedSeries hd1 (tateEvalHom hC norm_one_restrictedSeries hℓ1) hDc c'
    rwa [show (tateEvalHom hC norm_one_restrictedSeries hℓ1).comp tateCoeff = tateCoeff from
      RingHom.ext fun c => _root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.eval_C tateCoeff _ c] at this
  have hDd1 : ∀ b, ‖(⇑(tateEvalHom hC norm_one_restrictedSeries hℓ1) ∘ d) b‖ ≤ 1 := fun b =>
    (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.norm_eval_le hC norm_one_restrictedSeries hℓ1 (d b)).trans (hd1 b)
  rw [e1, map_eval hC norm_one_restrictedSeries hDd1 π hπc] at h2
  have e2 : (⇑π ∘ ⇑(tateEvalHom hC norm_one_restrictedSeries hℓ1) ∘ d) = ⇑π ∘ tateVariable := by
    funext b
    simp only [Function.comp_apply, evalHom_apply]
    have hdb : tateEval ι x (d b - tatePolynomial (q b)) = 0 := by
      rw [← evalHom_apply hι h1P hx, _root_.map_sub, evalHom_apply, evalHom_apply, hd, eval_polynomial, hq, sub_self]
    have k1 := key _ hdb
    rw [← evalHom_apply hC norm_one_restrictedSeries hℓ1, _root_.map_sub, _root_.map_sub, sub_eq_zero, evalHom_apply,
      evalHom_apply, eval_sub_linear] at k1
    rw [k1]
    have h0 := hπJ (MvPolynomial.bind₁ ℓ (q b) - MvPolynomial.X b) (by
      rw [MvPolynomial.eval₂_sub, eval_bind ℓ hℓ, hq, MvPolynomial.eval₂_X, sub_self])
    rw [_root_.map_sub, _root_.map_sub, sub_eq_zero] at h0
    rw [h0, show (tatePolynomial (MvPolynomial.X b) : TateCarrier (Fin M') F) = tateVariable b from MvPolynomial.eval₂_X _ _ _]
  rw [e2, ← map_eval hC norm_one_restrictedSeries (fun b => (norm_X b).le) π hπc, eval_id] at h2
  exact h2

theorem relations_map (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx : ∀ a, ‖x a‖ ≤ 1)
    (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) (hRestrictedCoeff : IsRestrictedCoeff ι x G ε)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(tatePolynomial (ℓ a) : TateCarrier (Fin M') F)‖ ≤ 1)
    (q : Fin M' → MvPolynomial (Fin M) F) (hq : ∀ b, MvPolynomial.eval₂ ι x (q b) = x' b)
    (d : Fin M' → TateCarrier (Fin M) F) (hd1 : ∀ b, ‖d b‖ ≤ 1) (hd : ∀ b, tateEval ι x (d b) = x' b)
    (hG : ∀ l, ∃ L : MvPolynomial (Fin M') F, ‖(tatePolynomial L : TateCarrier (Fin M') F)‖ ≤ ε ∧
      MvPolynomial.eval₂ ι x' L = MvPolynomial.eval₂ ι x (G l))
    (c' : TateCarrier (Fin M') F) (hc' : tateEval ι x' c' = 0) : c' ∈ relationIdeal ι x' := by
  have : IsUltrametricDist (TateCarrier (Fin M') F ⧸ relationIdeal ι x') :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (quotient_isUltrametric _)
  have hπn : ∀ r, ‖Ideal.Quotient.mk (relationIdeal ι x') r‖ ≤ ‖r‖ := Ideal.Quotient.norm_mk_le _
  have hπc : Continuous (Ideal.Quotient.mk (relationIdeal ι x')) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun r => by rw [one_mul]; exact hπn r
  have hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → Ideal.Quotient.mk (relationIdeal ι x') (tatePolynomial A) = 0 :=
    fun A hA => Ideal.Quotient.eq_zero_iff_mem.2 (relations_le hA)
  have key := ker_eq_span_relations _ hπn hπc hπJ G ε hRestrictedCoeff ℓ hℓ hℓ1 hG
  exact Ideal.Quotient.eq_zero_iff_mem.1
    (relationIdeal_eq_span _ hπn hπc hπJ hι hx ℓ hℓ hℓ1 key q hq d hd1 hd c' hc')

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
