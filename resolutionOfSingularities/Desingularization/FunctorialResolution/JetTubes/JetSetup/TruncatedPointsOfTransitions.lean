import Desingularization.FunctorialResolution.JetTubes.TruncatedLifts.ReductionModuloPowers
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

theorem shift_relation_transport {R : Type u} [CommRing R] {J : JetPresentation R} {Λ : Type u} [CommRing Λ] (ε : J.BasisChange Λ)
    (lam lam' : Fin J.rank → Λ) (t : Λ) (hl : ∀ l, lam l = ∑ s, ε.matrix s l * lam' s)
    (hfl : ∀ i n n', J.degree i = (n, n' + 1) → ∑ l, ε.source (J.levelMap i l) * lam l = t * lam i) :
    ∀ a n n', J.degree a = (n, n' + 1) → ∑ s, ε.target (J.levelMap a s) * lam' s = t * lam' a := by
  classical
  intro a n n' ha
  obtain ⟨w, hw⟩ : ∃ w : Fin J.rank → Λ, ∀ b, w b =
      if (J.degree b).2 = 0 then 0 else ∑ s, ε.target (J.levelMap b s) * lam' s - t * lam' b :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ i n n', J.degree i = (n, n' + 1) →
      ∑ b, ε.matrix b i * (∑ s, ε.target (J.levelMap b s) * lam' s - t * lam' b) = 0 := by
    intro i n n' hi
    have h2 : ∑ l, ε.source (J.levelMap i l) * lam l
        = ∑ b, ε.matrix b i * ∑ s, ε.target (J.levelMap b s) * lam' s := by
      calc ∑ l, ε.source (J.levelMap i l) * lam l
          = ∑ s, (∑ l, ε.matrix s l * ε.source (J.levelMap i l)) * lam' s := by
            simp only [hl, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ s, (∑ b, ε.matrix b i * ε.target (J.levelMap b s)) * lam' s := by
            simp only [ε.matrix_levelMap i]
        _ = ∑ b, ε.matrix b i * ∑ s, ε.target (J.levelMap b s) * lam' s := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring
    have h3 : t * lam i = ∑ b, ε.matrix b i * (t * lam' b) := by
      rw [hl i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← h2, hfl i n n' hi, h3, sub_self]
  have hw0 : w = 0 := by
    apply Rees.eq_of_transpose_mul_eq_of_isUnit ε.matrix ε.matrix_unitCoeff
    intro i
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    by_cases hi : (J.degree i).2 = 0
    · refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : ε.matrix b i = 0
      · rw [hb, zero_mul]
      · rw [hw b, if_pos (by rw [ε.matrix_degree b i hb]; exact hi), mul_zero]
    · obtain ⟨n, n', hn⟩ : ∃ n n', J.degree i = (n, n' + 1) :=
        ⟨(J.degree i).1, (J.degree i).2 - 1,
          Prod.ext rfl (by show (J.degree i).2 = (J.degree i).2 - 1 + 1; omega)⟩
      refine (Finset.sum_congr rfl fun b _ => ?_).trans (key i n n' hn)
      by_cases hb : ε.matrix b i = 0
      · rw [hb, zero_mul, zero_mul]
      · rw [hw b, if_neg (by rw [ε.matrix_degree b i hb]; exact hi)]
  have h := hw a
  rw [hw0, Pi.zero_apply, if_neg (by rw [ha]; exact Nat.succ_ne_zero n')] at h
  exact sub_eq_zero.mp h.symm

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

lemma eval_generator_shift {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (F : Q.bigradedAlgebra →+* Λ)
    (hlev : ∀ a ∈ Q.baseIdeal ^ m, F (algebraMap A Q.bigradedAlgebra a) = 0)
    (hσ : ∀ c, F (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) = σ c) (i : Fin S.jetData.rank) (n n' : ℕ)
    (hi : S.jetData.degree i = (n, n' + 1)) :
    F (Q.generator (Q.piece_step n n' (hi ▸ S.isJetOf.1 i))) = ∑ l, σ (S.jetData.levelMap i l) * F (Q.generator (S.isJetOf.1 l)) := by
  have hrep : Rees.JetRepresents S.truncatedJetMap S.jetData S.jetElements (n + 1, n') (S.jetElements i)
      (fun l => S.jetData.levelMap i l) := by
    unfold Rees.JetRepresents
    rw [Rees.jetCombination_eq_sum_subtype]
    simpa only [Rees.jetCoeffLift.eq_1] using S.isJetOf.2.2.2.2 i n n' hi
  rw [Rees.eval_bigradedGenerator_of_jetRepresents S.isJetOf σ F hlev hσ _ hrep]
  unfold Rees.jetValue
  apply Rees.sum_ite_eq_sum_of_eq_zero
  intro l hl
  by_cases h0 : S.jetData.levelMap i l = 0
  · simp only [h0, map_zero, zero_mul]
  · exfalso
    apply hl
    obtain ⟨a, b, h1, h2⟩ := S.jetData.levelMap_degree i l h0
    rw [hi, Prod.mk.injEq] at h1
    rw [h2, Prod.mk.injEq]
    constructor <;> omega

theorem exists_truncated_point_of_transition {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (hT : P.HasParameter t) (ht1 : hahnNorm t < 1)
    (hm : m ≠ 0) (ε : S.jetData.BasisChange (HahnRing κ ⧸ Ideal.span {t ^ m}))
    (hσ : ∀ c, ε.source c = Ideal.Quotient.mk _ (P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))))) :
    ∃ Pb : Q.FibrePoint (HahnRing κ ⧸ Ideal.span {t ^ m}), Pb.LiesOnLevel m ∧
      (∀ c, Pb.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) = ε.target c) ∧
      (∀ l, Ideal.Quotient.mk _ (P.eval (Q.generator (S.isJetOf.1 l))) = ∑ s, ε.matrix s l * Pb.eval (Q.generator (S.isJetOf.1 s))) ∧
      (∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (_ : S.jetData.degree i = (a' + 1, 0)) (_ : S.jetData.degree j = (0, b' + 1)),
        IsUnit (Pb.eval (Q.generator (S.isJetOf.1 i)) * Pb.eval (Q.generator (S.isJetOf.1 j)))) ∧
      ∀ (j : Fin S.jetData.rank) (b' : ℕ) (hj : S.jetData.degree j = (0, b' + 1)),
        Pb.eval (Q.generator (Q.piece_step 0 b' (hj ▸ S.isJetOf.1 j))) = Ideal.Quotient.mk _ t * Pb.eval (Q.generator (S.isJetOf.1 j)) := by
  classical
  have : IsLocalRing (HahnRing κ ⧸ Ideal.span {t ^ m}) := TruncatedLifts.isLocalRing_quotient_pow ht1 hm
  let P0 := TruncatedLifts.pointMod P (Ideal.span {t ^ m})
  have hP0 : P0.LiesOnLevel m := S.pointMod_onLevel P t hT
  have hP0σ : ∀ c, P0.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (S.truncatedJetMap c))) = ε.source c :=
    fun c => (hσ c).symm
  let lam := Rees.levelPointToJetHom S.isJetOf S.presented ε.source ⟨P0, hP0, hP0σ⟩
  have htr := Rees.existsUnique_transport_of_jetBasisChange
  unfold Rees.JetFrameTransitionUnique at htr
  obtain ⟨lam', hlam', -⟩ := htr _ S.jetData _ ε lam
  let Pb := Rees.jetHomToLevelPoint S.isJetOf S.presented ε.target lam'
  have hPb : ∀ s, Pb.1.eval (Q.generator (S.isJetOf.1 s)) = lam'.coords s :=
    fun s => Rees.jetHomToRingHom_generator S.isJetOf S.presented ε.target lam' s
  refine ⟨Pb.1, Pb.2.1, Pb.2.2, ?_, ?_, ?_⟩
  · intro l
    simp only [hPb]
    exact hlam' l
  · obtain ⟨i, j, ⟨a', ha⟩, ⟨b', hb⟩, hu⟩ :=
      Rees.exists_unit_generators_of_levelPoint S.isJetOf S.presented ε.target Pb.1 Pb.2.1 Pb.2.2
    exact ⟨i, j, a', b', ha, hb, hu⟩
  · intro j b' hj
    rw [eval_generator_shift S ε.target Pb.1.eval Pb.2.1 Pb.2.2 j 0 b' hj]
    simp only [hPb]
    refine shift_relation_transport ε lam.coords lam'.coords (Ideal.Quotient.mk _ t) hlam' ?_ j 0 b' hj
    intro i n n' hi
    have h1 := eval_generator_shift S ε.source P0.eval hP0 hP0σ i n n' hi
    have h2 := hT n n' (S.jetElements i) (hi ▸ S.isJetOf.1 i)
    calc ∑ l, ε.source (S.jetData.levelMap i l) * lam.coords l
        = P0.eval (Q.generator (Q.piece_step n n' (hi ▸ S.isJetOf.1 i))) := h1.symm
      _ = Ideal.Quotient.mk _ (t * P.eval (Q.generator (hi ▸ S.isJetOf.1 i))) :=
          congrArg (Ideal.Quotient.mk _) h2
      _ = Ideal.Quotient.mk _ t * lam.coords i := by
          show _ = Ideal.Quotient.mk _ t * Ideal.Quotient.mk _ (P.eval (Q.generator (S.isJetOf.1 i)))
          rw [map_mul, Rees.bigradedGenerator_congr Q hi.symm rfl (hi ▸ S.isJetOf.1 i) (S.isJetOf.1 i)]

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
