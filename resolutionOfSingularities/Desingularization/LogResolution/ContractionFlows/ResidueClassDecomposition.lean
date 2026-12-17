import Desingularization.LogResolution.ContractionFlows.PolynomialClosure
open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

structure ResidueClassDecomposition {j : ℕ} (c : P) (G : Fin j → P[X]) (H Q₁ H₂ : P[X]) (G₁ G₂ : Fin j → P[X]) : Prop where
  eqH : H = Q₁ * H₂
  monic : Q₁.Monic
  rootsIn : ∀ z ∈ Q₁.roots, ‖z - c‖ < 1
  rootsOut : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖
  eqG : ∀ m, G m = G₁ m * H₂ + G₂ m * Q₁
  deg : ∀ m, (G₁ m).degree < Q₁.degree

theorem residueClassDecomposition_exists [IsAlgClosed P] {j : ℕ} (c : P) (G : Fin j → P[X]) (H : P[X]) (hH : H ≠ 0) :
    ∃ Q₁ H₂ G₁ G₂, ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂ := by
  classical
  set s := H.roots.filter (fun z => ‖z - c‖ < 1) with hs
  set t := H.roots.filter (fun z => ¬ ‖z - c‖ < 1) with ht
  set Q₁ : P[X] := (s.map fun a => X - C a).prod with hQ₁
  set H₂ : P[X] := C H.leadingCoeff * (t.map fun a => X - C a).prod with hH₂
  have hQm : Q₁.Monic := monic_multisetProd_X_sub_C s
  have hlc : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hH
  have e1 : (H.roots.map fun a => X - C a).prod =
      (s.map fun a => X - C a).prod * (t.map fun a => X - C a).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, hs, ht, Multiset.filter_add_not]
  have eqH : H = Q₁ * H₂ := by
    have h0 := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := H))
    rw [e1] at h0
    exact h0.symm.trans (by rw [hQ₁, hH₂]; ring)
  have hH₂0 : H₂ ≠ 0 := right_ne_zero_of_mul (eqH ▸ hH)
  have rQ : Q₁.roots = s := roots_multiset_prod_X_sub_C s
  have rH : H₂.roots = t := by rw [hH₂, roots_C_mul _ hlc, roots_multiset_prod_X_sub_C]
  have hin : ∀ z ∈ Q₁.roots, ‖z - c‖ < 1 := by
    intro z hz; rw [rQ, hs, Multiset.mem_filter] at hz; exact hz.2
  have hout : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖ := by
    intro z hz; rw [rH, ht, Multiset.mem_filter] at hz; exact not_lt.1 hz.2
  have hcop : IsCoprime Q₁ H₂ := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed P P Q₁ H₂).2 ?_
    intro a
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [coe_aeval_eq_eval] at h1 h2
    have m1 : a ∈ Q₁.roots := (mem_roots hQm.ne_zero).2 h1
    have m2 : a ∈ H₂.roots := (mem_roots hH₂0).2 h2
    exact absurd (hin a m1) (not_lt.2 (hout a m2))
  obtain ⟨u, w, huw⟩ := hcop
  refine ⟨Q₁, H₂, fun m => (G m * w) %ₘ Q₁, fun m => (G m * w) /ₘ Q₁ * H₂ + G m * u,
    ⟨eqH, hQm, hin, hout, fun m => ?_, fun m => degree_modByMonic_lt _ hQm⟩⟩
  have hd := modByMonic_add_div (G m * w) Q₁
  linear_combination (-(G m)) * huw - H₂ * hd

namespace ResidueClassDecomposition

lemma norm_sub_le_max_in_base (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma norm_sub_le_max_in_extension (a b : Q) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

variable {j : ℕ}

lemma class_denominator_ne_zero {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) : Q₁ ≠ 0 := d.monic.ne_zero

lemma rest_denominator_ne_zero {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) : H₂ ≠ 0 := right_ne_zero_of_mul (d.eqH ▸ hH)

lemma residueClassDecomposition_of_one_le_norm_sub {c c' : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) {Q₁' H₂' : P[X]} {G₁' G₂' : Fin j → P[X]}
    (d' : ResidueClassDecomposition c' G₂ H₂ Q₁' H₂' G₁' G₂') (hcc : 1 ≤ ‖c' - c‖) :
    ResidueClassDecomposition c' G H Q₁' (Q₁ * H₂') G₁' (fun m => G₁ m * H₂' + G₂' m * Q₁) := by
  have hH₂' : H₂' ≠ 0 := rest_denominator_ne_zero d' (rest_denominator_ne_zero d hH)
  refine ⟨by rw [d.eqH, d'.eqH]; ring, d'.monic, d'.rootsIn, fun z hz => ?_, fun m => ?_, d'.deg⟩
  · rw [roots_mul (mul_ne_zero (class_denominator_ne_zero d) hH₂'), Multiset.mem_add] at hz
    rcases hz with hz | hz
    · have h1 := d.rootsIn z hz
      by_contra hlt
      push Not at hlt
      have key : ‖c' - c‖ ≤ max ‖z - c‖ ‖z - c'‖ := by
        have e : c' - c = (z - c) - (z - c') := by ring
        rw [e]; exact norm_sub_le_max_in_base _ _
      exact absurd (key.trans_lt (max_lt h1 hlt)) (not_lt.2 hcc)
    · exact d'.rootsOut z hz
  · rw [d.eqG m, d'.eqG m, d'.eqH]; ring

lemma residueClassDecomposition_of_norm_sub_lt_one {c c' : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) {Q₁' H₂' : P[X]} {G₁' G₂' : Fin j → P[X]}
    (d' : ResidueClassDecomposition c' G₂ H₂ Q₁' H₂' G₁' G₂') (hcc : ‖c' - c‖ < 1) :
    ResidueClassDecomposition c' G H (Q₁ * Q₁') H₂' (fun m => G₁ m * Q₁' + G₁' m * Q₁) G₂' := by
  refine ⟨by rw [d.eqH, d'.eqH]; ring, d.monic.mul d'.monic, fun z hz => ?_, d'.rootsOut,
    fun m => ?_, fun m => ?_⟩
  · rw [roots_mul (mul_ne_zero (class_denominator_ne_zero d) (class_denominator_ne_zero d')), Multiset.mem_add] at hz
    rcases hz with hz | hz
    · have e : z - c' = (z - c) - (c' - c) := by ring
      rw [e]; exact (norm_sub_le_max_in_base _ _).trans_lt (max_lt (d.rootsIn z hz) hcc)
    · exact d'.rootsIn z hz
  · rw [d.eqG m, d'.eqG m, d'.eqH]; ring
  · have hb1 : Q₁.degree ≠ ⊥ := by rw [Ne, degree_eq_bot]; exact class_denominator_ne_zero d
    have hb2 : Q₁'.degree ≠ ⊥ := by rw [Ne, degree_eq_bot]; exact class_denominator_ne_zero d'
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hb2 (d.deg m)
    · rw [degree_mul, degree_mul, add_comm Q₁.degree]
      exact WithBot.add_lt_add_right hb1 (d'.deg m)

def ResidueClassPartsBounded (ι : P →+* Q) (T : Q) (δ : ℝ) (G : Fin j → P[X]) (H : P[X]) : Prop :=
  ∀ c : P, ‖c‖ ≤ 1 → ∀ Q₁ H₂ G₁ G₂, ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂ → ∀ m,
    ‖(G₁ m).eval₂ ι T / Q₁.eval₂ ι T‖ ≤ δ

section
variable [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T)
include hι hT

lemma eval₂_div_eq_add {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) (m : Fin j) :
    (G m).eval₂ ι T / H.eval₂ ι T =
      (G₁ m).eval₂ ι T / Q₁.eval₂ ι T + (G₂ m).eval₂ ι T / H₂.eval₂ ι T := by
  have h1 := hT.eval₂_ne_zero hι (class_denominator_ne_zero d)
  have h2 := hT.eval₂_ne_zero hι (rest_denominator_ne_zero d hH)
  rw [d.eqG m, d.eqH, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]
  field_simp

lemma residueClassPartsBounded_rest {δ : ℝ} {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) (hc : ‖c‖ ≤ 1) (hpc : ResidueClassPartsBounded ι T δ G H) :
    ResidueClassPartsBounded ι T δ G₂ H₂ := by
  intro c' hc' Q₁' H₂' G₁' G₂' d' m
  rcases lt_or_ge ‖c' - c‖ 1 with h | h
  · have hs : ‖(G₁ m * Q₁' + G₁' m * Q₁).eval₂ ι T / (Q₁ * Q₁').eval₂ ι T‖ ≤ δ :=
      hpc c' hc' _ _ _ _ (residueClassDecomposition_of_norm_sub_lt_one d d' h) m
    have h0 := hpc c hc _ _ _ _ d m
    have a1 := hT.eval₂_ne_zero hι (class_denominator_ne_zero d)
    have a2 := hT.eval₂_ne_zero hι (class_denominator_ne_zero d')
    have e : (G₁ m * Q₁' + G₁' m * Q₁).eval₂ ι T / (Q₁ * Q₁').eval₂ ι T =
        (G₁ m).eval₂ ι T / Q₁.eval₂ ι T + (G₁' m).eval₂ ι T / Q₁'.eval₂ ι T := by
      rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]; field_simp
    rw [e] at hs
    have e2 : (G₁' m).eval₂ ι T / Q₁'.eval₂ ι T =
        ((G₁ m).eval₂ ι T / Q₁.eval₂ ι T + (G₁' m).eval₂ ι T / Q₁'.eval₂ ι T) -
          (G₁ m).eval₂ ι T / Q₁.eval₂ ι T := by ring
    rw [e2]; exact (norm_sub_le_max_in_extension _ _).trans (max_le hs h0)
  · exact hpc c' hc' _ _ _ _ (residueClassDecomposition_of_one_le_norm_sub d hH d' h) m

omit hι hT in
lemma card_roots_filter_norm_le_one_lt {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) (hcH : c ∈ H.roots) (hc : ‖c‖ ≤ 1) :
    Multiset.card (H₂.roots.filter fun z => ‖z‖ ≤ 1) <
      Multiset.card (H.roots.filter fun z => ‖z‖ ≤ 1) := by
  have hr : H.roots = Q₁.roots + H₂.roots := by
    rw [d.eqH]; exact roots_mul (mul_ne_zero (class_denominator_ne_zero d) (rest_denominator_ne_zero d hH))
  have hcQ : c ∈ Q₁.roots := by
    rw [hr, Multiset.mem_add] at hcH
    rcases hcH with h | h
    · exact h
    · exact absurd (d.rootsOut c h) (by simp)
  have hpos : 0 < Multiset.card (Q₁.roots.filter fun z => ‖z‖ ≤ 1) :=
    Multiset.card_pos_iff_exists_mem.2 ⟨c, Multiset.mem_filter.2 ⟨hcQ, hc⟩⟩
  rw [hr, Multiset.filter_add, Multiset.card_add]
  omega

lemma exists_approx_roots_norm_gt_one_of_card_eq {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : ∀ (G : Fin j → P[X]) (H : P[X]), H ≠ 0 →
    Multiset.card (H.roots.filter fun z => ‖z‖ ≤ 1) = n → ResidueClassPartsBounded ι T δ G H →
    ∃ (G' : Fin j → P[X]) (H' : P[X]), H' ≠ 0 ∧ (∀ z ∈ H'.roots, 1 < ‖z‖) ∧
      ∀ m, ‖(G m).eval₂ ι T / H.eval₂ ι T - (G' m).eval₂ ι T / H'.eval₂ ι T‖ ≤ δ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G H hH hn hpc
  by_cases hex : ∃ z ∈ H.roots, ‖z‖ ≤ 1
  · obtain ⟨z₀, hz₀, hz₀1⟩ := hex
    obtain ⟨Q₁, H₂, G₁, G₂, d⟩ := residueClassDecomposition_exists z₀ G H hH
    obtain ⟨G', H', hH', hroots, hb⟩ := ih _ (hn ▸ card_roots_filter_norm_le_one_lt d hH hz₀ hz₀1) G₂ H₂ (rest_denominator_ne_zero d hH) rfl
      (residueClassPartsBounded_rest hι hT d hH hz₀1 hpc)
    refine ⟨G', H', hH', hroots, fun m => ?_⟩
    rw [eval₂_div_eq_add hι hT d hH m, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hpc z₀ hz₀1 _ _ _ _ d m) (hb m))
  · push Not at hex
    exact ⟨G, H, hH, hex, fun m => by rw [sub_self, norm_zero]; exact hδ⟩

end
end ResidueClassDecomposition

theorem exists_approx_roots_norm_gt_one [IsAlgClosed P] [CompleteSpace Q] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {j : ℕ}
    (G : Fin j → P[X]) (H : P[X]) (hH : H ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpc : ∀ c : P, ‖c‖ ≤ 1 → ∀ Q₁ H₂ G₁ G₂, ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂ → ∀ m,
      ‖(G₁ m).eval₂ ι T / Q₁.eval₂ ι T‖ ≤ δ) :
    ∃ (G' : Fin j → P[X]) (H' : P[X]), H' ≠ 0 ∧ (∀ z ∈ H'.roots, 1 < ‖z‖) ∧
      ∀ m, ‖(G m).eval₂ ι T / H.eval₂ ι T - (G' m).eval₂ ι T / H'.eval₂ ι T‖ ≤ δ :=
  ResidueClassDecomposition.exists_approx_roots_norm_gt_one_of_card_eq hι hT hδ _ G H hH rfl hpc

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition
