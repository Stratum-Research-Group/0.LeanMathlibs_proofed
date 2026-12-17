import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ShiftSubstitution
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DescendedIdeal
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (residue K'))} {CC : Subring P}
  {Cb : Subalgebra (residue K') (MvPolynomial (Fin M) (residue K'))} {F : CoordinateFrame I Cb}

structure DomainHypotheses (K' : Subfield P) (x : Fin M → P) (I : Ideal (MvPolynomial (Fin M) (residue K')))
    (CC : Subring P) (Cb : Subalgebra (residue K') (MvPolynomial (Fin M) (residue K'))) (F : CoordinateFrame I Cb)
    (γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (residue K'))) : Prop where
  hI : descendedIdeal K' x I
  Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.SemistableReduction.RegularModels.AdditiveCurves.reduction (G : MvPowerSeries (Fin M) K') Gb ∧
    ∃ y ∈ CC, ‖evalAtField K' x G - y‖ < 1
  cl : ∀ z ∈ CC, ‖z‖ ≤ 1 → ∃ W ∈ Cb, representationRing K' x I z W
  stab : Stabilizer Polynomial.C F.ideal γ
  one : OneParameterFamily γ
  ne1 : γ ≠ 1

variable {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (residue K'))} (H : DomainHypotheses K' x I CC Cb F γ)
include H

lemma DomainHypotheses.aeval_mem (Q : MvPolynomial (Fin F.m) (residue K')) : aeval F.y Q ∈ Cb := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact Cb.algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact Cb.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact Cb.mul_mem hp (F.mem i)

lemma DomainHypotheses.exists_factor (z : CC) (hz : ‖(z : P)‖ ≤ 1) :
    ∃ Q : MvPolynomial (Fin F.m) (residue K'), representationRing K' x I z (aeval F.y Q) := by
  obtain ⟨W, hW, hR⟩ := H.cl z z.2 hz
  obtain ⟨Q, hQ⟩ := F.gen W hW
  exact ⟨Q, hR.congr_weight H.hI (by rw [← neg_sub]; exact I.neg_mem hQ)⟩

lemma DomainHypotheses.exists_lift (Q : MvPolynomial (Fin F.m) (residue K')) : ∃ y : CC, representationRing K' x I y (aeval F.y Q) := by
  obtain ⟨G, hG, y, hy, hlt⟩ := (H.Cb_eq _).1 (H.aeval_mem Q)
  exact ⟨⟨y, hy⟩, representationRing.of_reduction_of_norm_sub_lt H.hI hG hlt⟩

open Classical in
noncomputable def DomainHypotheses.quotient (z : CC) : MvPolynomial (Fin F.m) (residue K') :=
  if h : ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_factor z h) else 0

open Classical in
noncomputable def DomainHypotheses.domain (m : ℕ) (z : CC) : CC :=
  if m = 0 then z else
    if ‖(z : P)‖ ≤ 1 then Classical.choose (H.exists_lift ((comparisonMap γ (H.quotient z)).coeff m)) else 0

lemma DomainHypotheses.relation (Q Q' : MvPolynomial (Fin F.m) (residue K')) (h : aeval F.y Q - aeval F.y Q' ∈ I) (m : ℕ) :
    aeval F.y ((comparisonMap γ Q).coeff m) - aeval F.y ((comparisonMap γ Q').coeff m) ∈ I := by
  have h1 : Q - Q' ∈ Ideal.span F.ideal := F.rel _ (by rwa [map_sub])
  have h2 := subst_mem_ideal γ F.ideal H.stab _ h1 m
  have h3 : Ideal.span F.ideal ≤ I.comap (aeval F.y).toRingHom :=
    Ideal.span_le.2 fun Q hQ => hQ.2
  have := h3 h2
  simpa [map_sub, Polynomial.coeff_sub] using this

lemma DomainHypotheses.property (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (residue K'))
    (hQ : representationRing K' x I z (aeval F.y Q)) (m : ℕ) : representationRing K' x I (H.domain m z) (aeval F.y ((comparisonMap γ Q).coeff m)) := by
  have hQz : representationRing K' x I z (aeval F.y (H.quotient z)) := by
    rw [DomainHypotheses.quotient, dif_pos hz]; exact Classical.choose_spec (H.exists_factor z hz)
  by_cases hm : m = 0
  · subst hm
    rw [DomainHypotheses.domain, if_pos rfl, constantCoeff_subst γ H.one.1]; exact hQ
  · rw [DomainHypotheses.domain, if_neg hm, if_pos hz]
    refine (Classical.choose_spec (H.exists_lift ((comparisonMap γ (H.quotient z)).coeff m))).congr_weight H.hI ?_
    exact H.relation Q (H.quotient z) (hQ.unique H.hI hQz) m
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (residue K'))} {CC : Subring P}
  {Cb : Subalgebra (residue K') (MvPolynomial (Fin M) (residue K'))} {F : CoordinateFrame I Cb}
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (residue K'))} (H : DomainHypotheses K' x I CC Cb F γ)
include H

lemma DomainHypotheses.norm_lt (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (residue K'))
    (hQ : representationRing K' x I z (aeval F.y Q)) (m : ℕ) (hW : aeval F.y ((comparisonMap γ Q).coeff m) ∈ I) :
    ‖(H.domain m z : P)‖ < 1 :=
  ((H.property z hz Q hQ m).mem_iff H.hI).1 hW

theorem DomainHypotheses.isAdditive (K'' : Subfield P)
    (hbase : ∀ z : CC, (z : P) ∈ K'' → ‖(z : P)‖ ≤ 1 → ∃ c : residue K', representationRing K' x I z (C c)) :
    IsGaussValuation K'' CC H.domain where
  le m z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_factor z hz
    refine ⟨(H.property z hz Q hQ m).1, fun hlt => H.norm_lt z hz Q hQ m ?_⟩
    have h0 : aeval F.y Q - aeval F.y (0 : MvPolynomial (Fin F.m) (residue K')) ∈ I := by
      rw [map_zero, sub_zero]; exact (hQ.mem_iff H.hI).2 hlt
    have := H.relation Q 0 h0 m
    simpa using this
  zero z := by simp [DomainHypotheses.domain]
  fin z hz := by
    obtain ⟨Q, hQ⟩ := H.exists_factor z hz
    refine ⟨(comparisonMap γ Q).natDegree, fun m hm => H.norm_lt z hz Q hQ m ?_⟩
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero]; exact I.zero_mem
  add m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_factor a ha
    obtain ⟨Qb, hQb⟩ := H.exists_factor b hb
    have hab : ‖((a + b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_add_le_one ha hb
    have hQab : representationRing K' x I ((a + b : CC) : P) (aeval F.y (Qa + Qb)) := by
      push_cast; rw [map_add]; exact hQa.add H.hI hQb
    have h := ((H.property _ hab _ hQab m).sub H.hI (H.property a ha Qa hQa m)).sub H.hI (H.property b hb Qb hQb m)
    have h0 := (h.mem_iff H.hI).1 (by simp)
    push_cast; exact h0
  mul m a b ha hb := by
    obtain ⟨Qa, hQa⟩ := H.exists_factor a ha
    obtain ⟨Qb, hQb⟩ := H.exists_factor b hb
    have hab : ‖((a * b : CC) : P)‖ ≤ 1 := by push_cast; exact norm_mul_le_one ha hb
    have hQab : representationRing K' x I ((a * b : CC) : P) (aeval F.y (Qa * Qb)) := by
      push_cast; rw [map_mul]; exact hQa.mul H.hI hQb
    have hs := representationRing.sum H.hI (Finset.range (m + 1)) (w := fun i => (H.domain i a : P) * H.domain (m - i) b)
      (W := fun i => aeval F.y ((comparisonMap γ Qa).coeff i) * aeval F.y ((comparisonMap γ Qb).coeff (m - i)))
      fun i _ => (H.property a ha Qa hQa i).mul H.hI (H.property b hb Qb hQb (m - i))
    have h := (H.property _ hab _ hQab m).sub H.hI hs
    rw [map_mul, Polynomial.coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have h0 := (h.mem_iff H.hI).1 (by simp)
    push_cast; exact h0
  iter l m a ha := by
    obtain ⟨Q, hQ⟩ := H.exists_factor a ha
    have h1 := H.property a ha Q hQ m
    have h2 := H.property _ h1.1 _ h1 l
    have h3 := (representationRing.natCast H.hI ((l + m).choose l)).mul H.hI (H.property a ha Q hQ (l + m))
    have h := h2.sub H.hI h3
    rw [subst_iterate H.one, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_natCast,
      ← Nat.choose_symm_add] at h
    have h0 := (h.mem_iff H.hI).1 (by simp)
    push_cast; exact h0
  base m z hm hz hz1 := by
    obtain ⟨c, hc⟩ := hbase z hz hz1
    have hc' : representationRing K' x I z (aeval F.y (C c)) := by rwa [aeval_C, MvPolynomial.algebraMap_eq]
    refine H.norm_lt z hz1 _ hc' m ?_
    rw [subst_C, Polynomial.coeff_C, if_neg hm.ne', map_zero]; exact I.zero_mem
  ne := by
    obtain ⟨n, a, hn, hnot⟩ := subst_ne_zero F γ H.one.1 H.ne1
    obtain ⟨z, hz⟩ := H.exists_lift (X a)
    have h := H.property z hz.1 _ hz n
    refine ⟨n, z, hn, hz.1, le_antisymm h.1 (not_lt.1 fun hlt => hnot ((h.mem_iff H.hI).2 hlt))⟩
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
