import Desingularization.LogResolution.OrthonormalFrames.TateAlgebra
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

lemma quotient_norm_add_le_max {R : Type u} [SeminormedCommRing R] [IsUltrametricDist R] (I : Ideal R)
    (a b : R ⧸ I) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, rfl, hr⟩ := Ideal.Quotient.norm_mk_lt a hε
  obtain ⟨s, rfl, hs⟩ := Ideal.Quotient.norm_mk_lt b hε
  calc ‖Ideal.Quotient.mk I r + Ideal.Quotient.mk I s‖ = ‖Ideal.Quotient.mk I (r + s)‖ := by
        rw [map_add]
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

noncomputable def polynomialRelations (ι : F →+* P) (x' : Fin M' → P) : Set (TateAlgebra (Fin M') F) :=
  ofPolynomial '' {Q | MvPolynomial.eval₂ ι x' Q = 0}

noncomputable def closedRelationIdeal (ι : F →+* P) (x' : Fin M' → P) : Ideal (TateAlgebra (Fin M') F) :=
  (Ideal.span (polynomialRelations ι x')).closure

instance instIsClosedClosedRelationIdeal : IsClosed (closedRelationIdeal ι x' : Set (TateAlgebra (Fin M') F)) := by
  rw [closedRelationIdeal, Ideal.coe_closure]; exact isClosed_closure

lemma ofPolynomial_mem_closedRelationIdeal {Q : MvPolynomial (Fin M') F} (hQ : MvPolynomial.eval₂ ι x' Q = 0) :
    ofPolynomial Q ∈ closedRelationIdeal ι x' :=
  show ofPolynomial Q ∈ ((closedRelationIdeal ι x' : Ideal _) : Set (TateAlgebra (Fin M') F)) by
    rw [closedRelationIdeal, Ideal.coe_closure]; exact subset_closure (Ideal.subset_span ⟨Q, hQ, rfl⟩)

lemma eval_C_eq_ringHom_apply {R : Type u} [NormedCommRing R] [IsUltrametricDist R] {σ : Type} (φ : F →+* R)
    (w : σ → R) (c : F) : eval φ w (C c) = φ c := by
  have := eval_ofPolynomial (φ := φ) (w := w) (MvPolynomial.C c)
  rwa [show ofPolynomial (MvPolynomial.C c) = (C c : TateAlgebra σ F) from MvPolynomial.eval₂_C _ _ _,
    MvPolynomial.eval₂_C] at this

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} {M M' s : ℕ} {x : Fin M → P} {x' : Fin M' → P}
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

def RestrictedRelationsTransfer (ι : F →+* P) (x : Fin M → P) (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) : Prop :=
  ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
      (φ : F →+* R) (z : Fin M → R), (∀ c, ‖φ c‖ ≤ ‖c‖) → ‖(1 : R)‖ ≤ 1 → (∀ a, ‖z a‖ ≤ 1) →
      (∀ Gk : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x Gk = 0 →
        MvPolynomial.eval₂ φ z Gk = 0) →
      (∀ l, ‖MvPolynomial.eval₂ φ z (G l)‖ ≤ ε) →
      ∀ c : MvPowerSeries (Fin M) F, Desingularization.NonarchimedeanAnalysis.IsRestricted c → evalSeriesVia ι x c = 0 → evalSeriesVia φ z c = 0

lemma eval_ofPolynomial_eq_ofPolynomial_bind₁ (ℓ : Fin M → MvPolynomial (Fin M') F) (Q : MvPolynomial (Fin M) F) :
    eval C (fun a => ofPolynomial (ℓ a)) (ofPolynomial Q) = (ofPolynomial (MvPolynomial.bind₁ ℓ Q) : TateAlgebra (Fin M') F) := by
  rw [eval_ofPolynomial]
  change _ = MvPolynomial.eval₂Hom C tateAlgebraX (MvPolynomial.bind₁ ℓ Q)
  rw [MvPolynomial.eval₂Hom_bind₁]; rfl

lemma eval₂_bind₁_of_eval₂_eq (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (Q : MvPolynomial (Fin M) F) :
    MvPolynomial.eval₂ ι x' (MvPolynomial.bind₁ ℓ Q) = MvPolynomial.eval₂ ι x Q := by
  change MvPolynomial.eval₂Hom ι x' (MvPolynomial.bind₁ ℓ Q) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  simp only [MvPolynomial.coe_eval₂Hom, hℓ]

set_option maxHeartbeats 1600000 in
lemma apply_eval_subst_eq_zero_of_restrictedRelationsTransfer (π : TateAlgebra (Fin M') F →+* R) (hπn : ∀ r, ‖π r‖ ≤ ‖r‖) (hπc : Continuous π)
    (hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → π (ofPolynomial A) = 0)
    (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) (hRestrictedRelationsTransfer : RestrictedRelationsTransfer ι x G ε)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(ofPolynomial (ℓ a) : TateAlgebra (Fin M') F)‖ ≤ 1)
    (hG : ∀ l, ∃ L : MvPolynomial (Fin M') F, ‖(ofPolynomial L : TateAlgebra (Fin M') F)‖ ≤ ε ∧
      MvPolynomial.eval₂ ι x' L = MvPolynomial.eval₂ ι x (G l))
    (c : TateAlgebra (Fin M) F) (hc : eval ι x c = 0) : π (eval C (fun a => ofPolynomial (ℓ a)) c) = 0 := by
  have hC : ∀ c : F, ‖(C c : TateAlgebra (Fin M') F)‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [← map_one π]; exact (hπn 1).trans norm_one_le
  have hφ' : ∀ c, ‖(π.comp C) c‖ ≤ ‖c‖ := fun c => (hπn _).trans (hC c)
  have hz : ∀ a, ‖(π ∘ fun a => ofPolynomial (ℓ a)) a‖ ≤ 1 := fun a => (hπn _).trans (hℓ1 a)
  have hπpoly : ∀ Q : MvPolynomial (Fin M) F, MvPolynomial.eval₂ (π.comp C)
      (π ∘ fun a => ofPolynomial (ℓ a)) Q = π (ofPolynomial (MvPolynomial.bind₁ ℓ Q)) := by
    intro Q
    rw [← eval_ofPolynomial_eq_ofPolynomial_bind₁, eval_ofPolynomial, MvPolynomial.eval₂_comp_left]
  have h := hRestrictedRelationsTransfer R (π.comp C) (π ∘ fun a => ofPolynomial (ℓ a)) hφ' h1R hz
    (fun Gk hGk => by
      rw [hπpoly]
      exact hπJ _ (by rw [eval₂_bind₁_of_eval₂_eq ℓ hℓ, hGk]))
    (fun l => by
      obtain ⟨L, hL1, hL2⟩ := hG l
      have h0 := hπJ (MvPolynomial.bind₁ ℓ (G l) - L) (by
        rw [MvPolynomial.eval₂_sub, eval₂_bind₁_of_eval₂_eq ℓ hℓ, hL2, sub_self])
      rw [map_sub, map_sub, sub_eq_zero] at h0
      rw [hπpoly, h0]
      exact (hπn _).trans hL1)
    (toSeries c) (isRestricted_toSeries c) hc
  rw [map_eval hC norm_one_le hℓ1 π hπc]
  exact h

set_option maxHeartbeats 1600000 in
lemma apply_eq_zero_of_eval_eq_zero (π : TateAlgebra (Fin M') F →+* R) (hπn : ∀ r, ‖π r‖ ≤ ‖r‖) (hπc : Continuous π)
    (hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → π (ofPolynomial A) = 0)
    (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx : ∀ a, ‖x a‖ ≤ 1)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(ofPolynomial (ℓ a) : TateAlgebra (Fin M') F)‖ ≤ 1)
    (key : ∀ c : TateAlgebra (Fin M) F, eval ι x c = 0 → π (eval C (fun a => ofPolynomial (ℓ a)) c) = 0)
    (q : Fin M' → MvPolynomial (Fin M) F) (hq : ∀ b, MvPolynomial.eval₂ ι x (q b) = x' b)
    (d : Fin M' → TateAlgebra (Fin M) F) (hd1 : ∀ b, ‖d b‖ ≤ 1) (hd : ∀ b, eval ι x (d b) = x' b)
    (c' : TateAlgebra (Fin M') F) (hc' : eval ι x' c' = 0) : π c' = 0 := by
  have hC : ∀ c : F, ‖(C c : TateAlgebra (Fin M') F)‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have hC' : ∀ c : F, ‖(C c : TateAlgebra (Fin M) F)‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have hDc : Continuous (evalHom hC norm_one_le hℓ1) := continuous_eval hC norm_one_le hℓ1
  have hψc : Continuous (evalHom hι h1P hx) := continuous_eval hι h1P hx
  have hcd : eval ι x (eval C d c') = 0 := by
    have := map_eval hC' norm_one_le hd1 (evalHom hι h1P hx) hψc c'
    rw [show (evalHom hι h1P hx).comp C = ι from RingHom.ext fun c => eval_C_eq_ringHom_apply ι x c,
      show (⇑(evalHom hι h1P hx) ∘ d) = x' from funext hd] at this
    exact this.trans hc'
  have h2 := key _ hcd
  have e1 : eval C (fun a => ofPolynomial (ℓ a)) (eval C d c') =
      eval C (⇑(evalHom hC norm_one_le hℓ1) ∘ d) c' := by
    have := map_eval hC' norm_one_le hd1 (evalHom hC norm_one_le hℓ1) hDc c'
    rwa [show (evalHom hC norm_one_le hℓ1).comp C = C from
      RingHom.ext fun c => eval_C_eq_ringHom_apply C _ c] at this
  have hDd1 : ∀ b, ‖(⇑(evalHom hC norm_one_le hℓ1) ∘ d) b‖ ≤ 1 := fun b =>
    (norm_eval_le hC norm_one_le hℓ1 (d b)).trans (hd1 b)
  rw [e1, map_eval hC norm_one_le hDd1 π hπc] at h2
  have e2 : (⇑π ∘ ⇑(evalHom hC norm_one_le hℓ1) ∘ d) = ⇑π ∘ tateAlgebraX := by
    funext b
    simp only [Function.comp_apply, evalHom_apply]
    have hdb : eval ι x (d b - ofPolynomial (q b)) = 0 := by
      rw [← evalHom_apply hι h1P hx, map_sub, evalHom_apply, evalHom_apply, hd, eval_ofPolynomial, hq, sub_self]
    have k1 := key _ hdb
    rw [← evalHom_apply hC norm_one_le hℓ1, map_sub, map_sub, sub_eq_zero, evalHom_apply,
      evalHom_apply, eval_ofPolynomial_eq_ofPolynomial_bind₁] at k1
    rw [k1]
    have h0 := hπJ (MvPolynomial.bind₁ ℓ (q b) - MvPolynomial.X b) (by
      rw [MvPolynomial.eval₂_sub, eval₂_bind₁_of_eval₂_eq ℓ hℓ, hq, MvPolynomial.eval₂_X, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, show (ofPolynomial (MvPolynomial.X b) : TateAlgebra (Fin M') F) = tateAlgebraX b from MvPolynomial.eval₂_X _ _ _]
  rw [e2, ← map_eval hC norm_one_le (fun b => (norm_X b).le) π hπc, eval_C_X] at h2
  exact h2

theorem mem_closedRelationIdeal_of_eval_eq_zero (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx : ∀ a, ‖x a‖ ≤ 1)
    (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) (hRestrictedRelationsTransfer : RestrictedRelationsTransfer ι x G ε)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(ofPolynomial (ℓ a) : TateAlgebra (Fin M') F)‖ ≤ 1)
    (q : Fin M' → MvPolynomial (Fin M) F) (hq : ∀ b, MvPolynomial.eval₂ ι x (q b) = x' b)
    (d : Fin M' → TateAlgebra (Fin M) F) (hd1 : ∀ b, ‖d b‖ ≤ 1) (hd : ∀ b, eval ι x (d b) = x' b)
    (hG : ∀ l, ∃ L : MvPolynomial (Fin M') F, ‖(ofPolynomial L : TateAlgebra (Fin M') F)‖ ≤ ε ∧
      MvPolynomial.eval₂ ι x' L = MvPolynomial.eval₂ ι x (G l))
    (c' : TateAlgebra (Fin M') F) (hc' : eval ι x' c' = 0) : c' ∈ closedRelationIdeal ι x' := by
  have : IsUltrametricDist (TateAlgebra (Fin M') F ⧸ closedRelationIdeal ι x') :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (quotient_norm_add_le_max _)
  have hπn : ∀ r, ‖Ideal.Quotient.mk (closedRelationIdeal ι x') r‖ ≤ ‖r‖ := Ideal.Quotient.norm_mk_le _
  have hπc : Continuous (Ideal.Quotient.mk (closedRelationIdeal ι x')) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun r => by rw [one_mul]; exact hπn r
  have hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → Ideal.Quotient.mk (closedRelationIdeal ι x') (ofPolynomial A) = 0 :=
    fun A hA => Ideal.Quotient.eq_zero_iff_mem.2 (ofPolynomial_mem_closedRelationIdeal hA)
  have key := apply_eval_subst_eq_zero_of_restrictedRelationsTransfer _ hπn hπc hπJ G ε hRestrictedRelationsTransfer ℓ hℓ hℓ1 hG
  exact Ideal.Quotient.eq_zero_iff_mem.1
    (apply_eq_zero_of_eval_eq_zero _ hπn hπc hπJ hι hx ℓ hℓ hℓ1 key q hq d hd1 hd c' hc')

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
