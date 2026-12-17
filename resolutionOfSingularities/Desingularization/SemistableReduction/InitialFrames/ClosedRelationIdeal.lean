import Desingularization.SemistableReduction.InitialFrames.TateAlgebraSeries
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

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

lemma tateEval_tateConst {R : Type u} [NormedCommRing R] [IsUltrametricDist R] {σ : Type} (φ : F →+* R)
    (w : σ → R) (c : F) : tateEval φ w (tateConst c) = φ c := by
  have := tateEval_ofPolynomial (φ := φ) (w := w) (MvPolynomial.C c)
  rwa [show ofPolynomial (MvPolynomial.C c) = (tateConst c : TateAlgebra σ F) from MvPolynomial.eval₂_C _ _ _,
    MvPolynomial.eval₂_C] at this

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {ι : F →+* P} {M M' s : ℕ} {x : Fin M → P} {x' : Fin M' → P}
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

def VanishesOnRestrictedRelations (ι : F →+* P) (x : Fin M → P) (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) : Prop :=
  ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
      (φ : F →+* R) (z : Fin M → R), (∀ c, ‖φ c‖ ≤ ‖c‖) → ‖(1 : R)‖ ≤ 1 → (∀ a, ‖z a‖ ≤ 1) →
      (∀ Gk : MvPolynomial (Fin M) F, MvPolynomial.eval₂ ι x Gk = 0 →
        MvPolynomial.eval₂ φ z Gk = 0) →
      (∀ l, ‖MvPolynomial.eval₂ φ z (G l)‖ ≤ ε) →
      ∀ c : MvPowerSeries (Fin M) F, Desingularization.NonarchimedeanAnalysis.IsRestricted c → evalSeries ι x c = 0 → evalSeries φ z c = 0

lemma tateEval_tateConst_ofPolynomial_eq_bind₁ (ℓ : Fin M → MvPolynomial (Fin M') F) (Q : MvPolynomial (Fin M) F) :
    tateEval tateConst (fun a => ofPolynomial (ℓ a)) (ofPolynomial Q) = (ofPolynomial (MvPolynomial.bind₁ ℓ Q) : TateAlgebra (Fin M') F) := by
  rw [tateEval_ofPolynomial]
  change _ = MvPolynomial.eval₂Hom tateConst tateX (MvPolynomial.bind₁ ℓ Q)
  rw [MvPolynomial.eval₂Hom_bind₁]; rfl

lemma eval₂_bind₁ (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (Q : MvPolynomial (Fin M) F) :
    MvPolynomial.eval₂ ι x' (MvPolynomial.bind₁ ℓ Q) = MvPolynomial.eval₂ ι x Q := by
  change MvPolynomial.eval₂Hom ι x' (MvPolynomial.bind₁ ℓ Q) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  simp only [MvPolynomial.coe_eval₂Hom, hℓ]

set_option maxHeartbeats 1600000 in
lemma map_tateEval_ofPolynomial_eq_zero_of_tateEval_eq_zero (π : TateAlgebra (Fin M') F →+* R) (hπn : ∀ r, ‖π r‖ ≤ ‖r‖) (hπc : Continuous π)
    (hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → π (ofPolynomial A) = 0)
    (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) (hRestrictedRelationsTransfer : VanishesOnRestrictedRelations ι x G ε)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(ofPolynomial (ℓ a) : TateAlgebra (Fin M') F)‖ ≤ 1)
    (hG : ∀ l, ∃ L : MvPolynomial (Fin M') F, ‖(ofPolynomial L : TateAlgebra (Fin M') F)‖ ≤ ε ∧
      MvPolynomial.eval₂ ι x' L = MvPolynomial.eval₂ ι x (G l))
    (c : TateAlgebra (Fin M) F) (hc : tateEval ι x c = 0) : π (tateEval tateConst (fun a => ofPolynomial (ℓ a)) c) = 0 := by
  have hC : ∀ c : F, ‖(tateConst c : TateAlgebra (Fin M') F)‖ ≤ ‖c‖ := fun c => (norm_tateConst c).le
  have h1R : ‖(1 : R)‖ ≤ 1 := by rw [← map_one π]; exact (hπn 1).trans norm_one_le
  have hφ' : ∀ c, ‖(π.comp tateConst) c‖ ≤ ‖c‖ := fun c => (hπn _).trans (hC c)
  have hz : ∀ a, ‖(π ∘ fun a => ofPolynomial (ℓ a)) a‖ ≤ 1 := fun a => (hπn _).trans (hℓ1 a)
  have hπpoly : ∀ Q : MvPolynomial (Fin M) F, MvPolynomial.eval₂ (π.comp tateConst)
      (π ∘ fun a => ofPolynomial (ℓ a)) Q = π (ofPolynomial (MvPolynomial.bind₁ ℓ Q)) := by
    intro Q
    rw [← tateEval_tateConst_ofPolynomial_eq_bind₁, tateEval_ofPolynomial, MvPolynomial.eval₂_comp_left]
  have h := hRestrictedRelationsTransfer R (π.comp tateConst) (π ∘ fun a => ofPolynomial (ℓ a)) hφ' h1R hz
    (fun Gk hGk => by
      rw [hπpoly]
      exact hπJ _ (by rw [eval₂_bind₁ ℓ hℓ, hGk]))
    (fun l => by
      obtain ⟨L, hL1, hL2⟩ := hG l
      have h0 := hπJ (MvPolynomial.bind₁ ℓ (G l) - L) (by
        rw [MvPolynomial.eval₂_sub, eval₂_bind₁ ℓ hℓ, hL2, sub_self])
      rw [map_sub, map_sub, sub_eq_zero] at h0
      rw [hπpoly, h0]
      exact (hπn _).trans hL1)
    (toSeries c) (isRestr_toSeries c) hc
  rw [map_tateEval hC norm_one_le hℓ1 π hπc]
  exact h

set_option maxHeartbeats 1600000 in
lemma map_eq_zero_of_tateEval_eq_zero (π : TateAlgebra (Fin M') F →+* R) (hπn : ∀ r, ‖π r‖ ≤ ‖r‖) (hπc : Continuous π)
    (hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → π (ofPolynomial A) = 0)
    (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx : ∀ a, ‖x a‖ ≤ 1)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(ofPolynomial (ℓ a) : TateAlgebra (Fin M') F)‖ ≤ 1)
    (key : ∀ c : TateAlgebra (Fin M) F, tateEval ι x c = 0 → π (tateEval tateConst (fun a => ofPolynomial (ℓ a)) c) = 0)
    (q : Fin M' → MvPolynomial (Fin M) F) (hq : ∀ b, MvPolynomial.eval₂ ι x (q b) = x' b)
    (d : Fin M' → TateAlgebra (Fin M) F) (hd1 : ∀ b, ‖d b‖ ≤ 1) (hd : ∀ b, tateEval ι x (d b) = x' b)
    (c' : TateAlgebra (Fin M') F) (hc' : tateEval ι x' c' = 0) : π c' = 0 := by
  have hC : ∀ c : F, ‖(tateConst c : TateAlgebra (Fin M') F)‖ ≤ ‖c‖ := fun c => (norm_tateConst c).le
  have hC' : ∀ c : F, ‖(tateConst c : TateAlgebra (Fin M) F)‖ ≤ ‖c‖ := fun c => (norm_tateConst c).le
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have hDc : Continuous (tateEvalRingHom hC norm_one_le hℓ1) := continuous_tateEval hC norm_one_le hℓ1
  have hψc : Continuous (tateEvalRingHom hι h1P hx) := continuous_tateEval hι h1P hx
  have hcd : tateEval ι x (tateEval tateConst d c') = 0 := by
    have := map_tateEval hC' norm_one_le hd1 (tateEvalRingHom hι h1P hx) hψc c'
    rw [show (tateEvalRingHom hι h1P hx).comp tateConst = ι from RingHom.ext fun c => tateEval_tateConst ι x c,
      show (⇑(tateEvalRingHom hι h1P hx) ∘ d) = x' from funext hd] at this
    exact this.trans hc'
  have h2 := key _ hcd
  have e1 : tateEval tateConst (fun a => ofPolynomial (ℓ a)) (tateEval tateConst d c') =
      tateEval tateConst (⇑(tateEvalRingHom hC norm_one_le hℓ1) ∘ d) c' := by
    have := map_tateEval hC' norm_one_le hd1 (tateEvalRingHom hC norm_one_le hℓ1) hDc c'
    rwa [show (tateEvalRingHom hC norm_one_le hℓ1).comp tateConst = tateConst from
      RingHom.ext fun c => tateEval_tateConst tateConst _ c] at this
  have hDd1 : ∀ b, ‖(⇑(tateEvalRingHom hC norm_one_le hℓ1) ∘ d) b‖ ≤ 1 := fun b =>
    (norm_tateEval_le hC norm_one_le hℓ1 (d b)).trans (hd1 b)
  rw [e1, map_tateEval hC norm_one_le hDd1 π hπc] at h2
  have e2 : (⇑π ∘ ⇑(tateEvalRingHom hC norm_one_le hℓ1) ∘ d) = ⇑π ∘ tateX := by
    funext b
    simp only [Function.comp_apply, tateEvalRingHom_apply]
    have hdb : tateEval ι x (d b - ofPolynomial (q b)) = 0 := by
      rw [← tateEvalRingHom_apply hι h1P hx, map_sub, tateEvalRingHom_apply, tateEvalRingHom_apply, hd, tateEval_ofPolynomial, hq, sub_self]
    have k1 := key _ hdb
    rw [← tateEvalRingHom_apply hC norm_one_le hℓ1, map_sub, map_sub, sub_eq_zero, tateEvalRingHom_apply,
      tateEvalRingHom_apply, tateEval_tateConst_ofPolynomial_eq_bind₁] at k1
    rw [k1]
    have h0 := hπJ (MvPolynomial.bind₁ ℓ (q b) - MvPolynomial.X b) (by
      rw [MvPolynomial.eval₂_sub, eval₂_bind₁ ℓ hℓ, hq, MvPolynomial.eval₂_X, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h0
    rw [h0, show (ofPolynomial (MvPolynomial.X b) : TateAlgebra (Fin M') F) = tateX b from MvPolynomial.eval₂_X _ _ _]
  rw [e2, ← map_tateEval hC norm_one_le (fun b => (norm_tateX b).le) π hπc, tateEval_tateConst_tateX] at h2
  exact h2

theorem mem_closedRelationIdeal_of_tateEval_eq_zero (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (hx : ∀ a, ‖x a‖ ≤ 1)
    (G : Fin s → MvPolynomial (Fin M) F) (ε : ℝ) (hRestrictedRelationsTransfer : VanishesOnRestrictedRelations ι x G ε)
    (ℓ : Fin M → MvPolynomial (Fin M') F) (hℓ : ∀ a, MvPolynomial.eval₂ ι x' (ℓ a) = x a)
    (hℓ1 : ∀ a, ‖(ofPolynomial (ℓ a) : TateAlgebra (Fin M') F)‖ ≤ 1)
    (q : Fin M' → MvPolynomial (Fin M) F) (hq : ∀ b, MvPolynomial.eval₂ ι x (q b) = x' b)
    (d : Fin M' → TateAlgebra (Fin M) F) (hd1 : ∀ b, ‖d b‖ ≤ 1) (hd : ∀ b, tateEval ι x (d b) = x' b)
    (hG : ∀ l, ∃ L : MvPolynomial (Fin M') F, ‖(ofPolynomial L : TateAlgebra (Fin M') F)‖ ≤ ε ∧
      MvPolynomial.eval₂ ι x' L = MvPolynomial.eval₂ ι x (G l))
    (c' : TateAlgebra (Fin M') F) (hc' : tateEval ι x' c' = 0) : c' ∈ closedRelationIdeal ι x' := by
  have : IsUltrametricDist (TateAlgebra (Fin M') F ⧸ closedRelationIdeal ι x') :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (quotient_norm_add_le_max _)
  have hπn : ∀ r, ‖Ideal.Quotient.mk (closedRelationIdeal ι x') r‖ ≤ ‖r‖ := Ideal.Quotient.norm_mk_le _
  have hπc : Continuous (Ideal.Quotient.mk (closedRelationIdeal ι x')) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun r => by rw [one_mul]; exact hπn r
  have hπJ : ∀ A, MvPolynomial.eval₂ ι x' A = 0 → Ideal.Quotient.mk (closedRelationIdeal ι x') (ofPolynomial A) = 0 :=
    fun A hA => Ideal.Quotient.eq_zero_iff_mem.2 (ofPolynomial_mem_closedRelationIdeal hA)
  have key := map_tateEval_ofPolynomial_eq_zero_of_tateEval_eq_zero _ hπn hπc hπJ G ε hRestrictedRelationsTransfer ℓ hℓ hℓ1 hG
  exact Ideal.Quotient.eq_zero_iff_mem.1
    (map_eq_zero_of_tateEval_eq_zero _ hπn hπc hπJ hι hx ℓ hℓ hℓ1 key q hq d hd1 hd c' hc')

end
end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
