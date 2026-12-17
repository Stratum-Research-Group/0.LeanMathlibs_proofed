import Desingularization.FunctorialResolution.FormalTubes.ArcNorms.CramerEntries
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ArcNorms

open HahnNorm ArcApproximation

variable {κ : Type u} [Field κ] {k : Type u} [Field k] [Algebra k κ]
  {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u} [CommRing A] [Algebra k A]

lemma sameResidues_symm {P Q : A →ₐ[k] HahnRing κ} (h : SameResidues P Q) : SameResidues Q P := by
  intro a
  exact (h a).symm

lemma newtonEntries_subset_newtonIdeal (E : EtaleCoordinateChart F A) (N : ℕ) : E.newtonEntries N ⊆ (E.newtonIdeal N : Set A) := by
  unfold EtaleCoordinateChart.newtonIdeal
  exact Ideal.subset_span

private lemma hahnNorm_pow_aux (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

private lemma hahnNorm_ge_of_sub_lt {a b : HahnRing κ} (h : hahnNorm (a - b) < hahnNorm b) :
    hahnNorm b ≤ hahnNorm a := by
  have h1 := hahnNorm_add_le_max a (-(a - b))
  rw [show a + -(a - b) = b by ring, hahnNorm_neg] at h1
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  exact lt_irrefl _ (h1.trans_lt (max_lt hlt h))

private lemma arcDist_eq_iSup_aux {R : ℕ} (c : Fin R → A) {P Q : A →ₐ[k] HahnRing κ} (hs : SameResidues P Q) :
    arcDist c P Q = ⨆ l, hahnNorm (P (c l) - Q (c l)) := by
  unfold arcDist
  exact if_pos hs

private lemma hahnNorm_sub_le_arcDist_aux {R : ℕ} (c : Fin R → A) {P Q : A →ₐ[k] HahnRing κ} (hs : SameResidues P Q)
    (l : Fin R) : hahnNorm (P (c l) - Q (c l)) ≤ arcDist c P Q := by
  rw [arcDist_eq_iSup_aux c hs]
  exact le_ciSup (Finite.bddAbove_range (fun l => hahnNorm (P (c l) - Q (c l)))) l

private lemma hahnNorm_vanishing_le_aux (E : EtaleCoordinateChart F A) (P' : B →ₐ[k] HahnRing κ) {N : ℕ} {a : A}
    (ha : a ∈ E.vanishingIdeal N) : hahnNorm ((P'.comp E.restriction) a) ≤ hahnNorm (P' F.parameter) ^ N := by
  have hmem : E.restriction a ∈ Ideal.span {F.parameter ^ N} := by
    unfold EtaleCoordinateChart.vanishingIdeal at ha
    exact Ideal.mem_comap.mp ha
  refine hahnNorm_le_of_mem_span P' (pow_nonneg (hahnNorm_nonneg _) N) ?_ _ hmem
  intro b hb
  rw [Set.mem_singleton_iff] at hb
  rw [hb, map_pow, hahnNorm_pow_aux]

private lemma newtonVector_expansion_aux (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {N : ℕ}
    (P' : HahnArc k κ B F.parameter) (hPT : P'.toAlgHom F.parameter = y.toAlgHom E.parameter)
    (hρ1 : arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) < 1)
    (hρt : arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) ≤ hahnNorm (y.toAlgHom E.parameter))
    (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (hg : ∀ i, g i ∈ E.vanishingIdeal N) (i : Fin E.codim) :
    hahnNorm (y.toAlgHom (E.newtonVector g J i) - ∑ l, (y.toAlgHom (E.coord l) - (P'.toAlgHom.comp E.restriction) (E.coord l)) *
        (P'.toAlgHom.comp E.restriction) (cramerEntry E g J l i)) ≤
      max (hahnNorm (y.toAlgHom E.parameter) ^ N) (arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) ^ 2) := by
  have hs := sameResidue_of_dist_lt_one E.coord _ _ hρ1
  have hpar : (P'.toAlgHom.comp E.restriction) E.parameter = y.toAlgHom E.parameter := by
    rw [AlgHom.comp_apply, E.restriction_parameter, hPT]
  refine newtonVector_first_order_approx E (P'.toAlgHom.comp E.restriction) y.toAlgHom (hpar ▸ y.2) (hpar ▸ y.3)
    hpar.symm (sameResidues_symm hs) (arcDist_nonneg _ _ _) (hpar ▸ hρt)
    (fun l => hahnNorm_sub_le_arcDist_aux E.coord hs l) g J (pow_nonneg (hahnNorm_nonneg _) N) ?_ i
  intro m
  rw [← hPT]
  exact hahnNorm_vanishing_le_aux E P'.toAlgHom (hg m)

theorem newton_norm_le (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {M₄ M N : ℕ} (h4 : F.fittingExponent + 1 ≤ M₄)
    (hMN : M₄ ≤ N) (hNM : F.fittingExponent + M ≤ N) (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal M₄) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄) (P' : HahnArc k κ B F.parameter)
    (hPT : P'.toAlgHom F.parameter = y.toAlgHom E.parameter) (hρh : arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) < hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent)
    (hρt : arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) ≤ hahnNorm (y.toAlgHom E.parameter)) :
    max (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.newtonIdeal N)) (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) * hahnNorm (y.toAlgHom E.parameter) ^ M) ≤
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) * max (arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction)) (hahnNorm (y.toAlgHom E.parameter) ^ M) := by
  have he : F.fittingExponent < N := by omega
  have htδ : hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) := by
    rw [supNorm_jacobianIdeal_eq hFJ E y h4 hMN hI]
    exact pow_le_setSupNorm_jacobianDets hFJ E y (by omega) hMN hI
  have hcr : setSupNorm (P'.toAlgHom.comp E.restriction) (E.jacobianDets N) ≤
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) :=
    (setSupNorm_jacobianDets_le_fittingIdeal hFJ E he P').trans
      (supNorm_fittingIdeal_eq_jacobianIdeal hFJ E y h4 hMN hI P' hPT hρh).le
  have ht0 : 0 ≤ hahnNorm (y.toAlgHom E.parameter) := hahnNorm_nonneg _
  have ht1 : hahnNorm (y.toAlgHom E.parameter) ≤ 1 := y.3.le
  have hδ0 : 0 ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) :=
    (pow_nonneg ht0 _).trans htδ
  have hρ0 : 0 ≤ arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) := arcDist_nonneg _ _ _
  have hρ1 : arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) < 1 := hρh.trans_le (pow_le_one₀ ht0 ht1)
  have hs := sameResidue_of_dist_lt_one E.coord _ _ hρ1
  refine max_le ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hδ0)
  rw [supNorm_eq_setSupNorm]
  unfold EtaleCoordinateChart.newtonIdeal
  rw [setSupNorm_span]
  refine setSupNorm_le ?_ (mul_nonneg hδ0 (le_max_of_le_left hρ0))
  intro x hx
  unfold EtaleCoordinateChart.newtonEntries at hx
  obtain ⟨g, hg, J, i, rfl⟩ := hx
  have happ := newtonVector_expansion_aux E y P' hPT hρ1 hρt g J hg i
  have hcramer : ∀ l, hahnNorm ((P'.toAlgHom.comp E.restriction) (cramerEntry E g J l i)) ≤
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) := by
    intro l
    rcases cramerEntry_mem_jacobianDets_or_eq_zero E g hg J l i with h | h
    · exact (hahnNorm_le_setSupNorm h).trans hcr
    · rw [h, map_zero, hahnNorm_zero]
      exact hδ0
  have hsum := hahnNorm_sum_le Finset.univ
    (fun l => (y.toAlgHom (E.coord l) - (P'.toAlgHom.comp E.restriction) (E.coord l)) *
      (P'.toAlgHom.comp E.restriction) (cramerEntry E g J l i)) (mul_nonneg hρ0 hδ0)
    (fun l _ => by
      rw [hahnNorm_mul]
      exact mul_le_mul (hahnNorm_sub_le_arcDist_aux E.coord hs l) (hcramer l) (hahnNorm_nonneg _) hρ0)
  have hx := hahnNorm_add_le_max
    (y.toAlgHom (E.newtonVector g J i) - ∑ l, (y.toAlgHom (E.coord l) - (P'.toAlgHom.comp E.restriction) (E.coord l)) *
      (P'.toAlgHom.comp E.restriction) (cramerEntry E g J l i))
    (∑ l, (y.toAlgHom (E.coord l) - (P'.toAlgHom.comp E.restriction) (E.coord l)) *
      (P'.toAlgHom.comp E.restriction) (cramerEntry E g J l i))
  rw [sub_add_cancel] at hx
  refine hx.trans (max_le (happ.trans (max_le ?_ ?_)) (hsum.trans ?_))
  · calc hahnNorm (y.toAlgHom E.parameter) ^ N
        ≤ hahnNorm (y.toAlgHom E.parameter) ^ (F.fittingExponent + M) := pow_le_pow_of_le_one ht0 ht1 hNM
      _ = hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent * hahnNorm (y.toAlgHom E.parameter) ^ M := pow_add _ _ _
      _ ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) *
            hahnNorm (y.toAlgHom E.parameter) ^ M := mul_le_mul_of_nonneg_right htδ (pow_nonneg ht0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ0
  · rw [sq]
    exact (mul_le_mul_of_nonneg_right (hρh.le.trans htδ) hρ0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ0)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hδ0

theorem newton_norm_ge (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {M₄ M N : ℕ} (h4 : F.fittingExponent + 1 ≤ M₄)
    (hMN : M₄ ≤ N) (hNM : F.fittingExponent + M + 1 ≤ N) (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal M₄) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄)
    (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) (hg : ∀ i, g i ∈ E.vanishingIdeal N)
    (hδ : hahnNorm (y.toAlgHom (E.jacobianDet g J)) = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N)) (P : HahnArc k κ B F.parameter)
    (hPT : P.toAlgHom F.parameter = y.toAlgHom E.parameter) (hoff : ∀ i, i ∉ Set.range J → P.toAlgHom (E.restriction (E.coord i)) = y.toAlgHom (E.coord i))
    (hρh : arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) < hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent)
    (hρt : arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) ≤ hahnNorm (y.toAlgHom E.parameter)) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) * max (arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction)) (hahnNorm (y.toAlgHom E.parameter) ^ M) ≤
      max (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.newtonIdeal N)) (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) * hahnNorm (y.toAlgHom E.parameter) ^ M) := by
  have htδ : hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) := by
    rw [supNorm_jacobianIdeal_eq hFJ E y h4 hMN hI]
    exact pow_le_setSupNorm_jacobianDets hFJ E y (by omega) hMN hI
  have ht0 : 0 ≤ hahnNorm (y.toAlgHom E.parameter) := hahnNorm_nonneg _
  have ht1 : hahnNorm (y.toAlgHom E.parameter) ≤ 1 := y.3.le
  have htpos : 0 < hahnNorm (y.toAlgHom E.parameter) :=
    lt_of_le_of_ne ht0 (fun h => y.2 (hahnNorm_eq_zero_iff.mp h.symm))
  have hδpos : 0 < _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) :=
    (pow_pos htpos _).trans_le htδ
  have hρ0 : 0 ≤ arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) := arcDist_nonneg _ _ _
  have hρ1 : arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) < 1 := hρh.trans_le (pow_le_one₀ ht0 ht1)
  have hs := sameResidue_of_dist_lt_one E.coord _ _ hρ1
  rcases le_or_gt (arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction)) (hahnNorm (y.toAlgHom E.parameter) ^ M)
    with hle | hlt
  · rw [max_eq_right hle]
    exact le_max_right _ _
  rw [max_eq_left hlt.le]
  refine le_max_of_le_left ?_
  have hρpos : 0 < arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) := (pow_nonneg ht0 M).trans_lt hlt
  have hne : Nonempty (Fin E.numCoords) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [arcDist_eq_iSup_aux E.coord hs, Real.iSup_of_isEmpty] at hρpos
    exact lt_irrefl _ hρpos
  obtain ⟨l, hl⟩ := exists_eq_ciSup_of_finite
    (f := fun l => hahnNorm (y.toAlgHom (E.coord l) - (P.toAlgHom.comp E.restriction) (E.coord l)))
  rw [← arcDist_eq_iSup_aux E.coord hs] at hl
  have hlJ : l ∈ Set.range J := by
    by_contra hn
    have h0 := hoff l hn
    rw [AlgHom.comp_apply, h0, sub_self, hahnNorm_zero] at hl
    exact hρpos.ne hl
  obtain ⟨i, rfl⟩ := hlJ
  have hsum : ∑ l, (y.toAlgHom (E.coord l) - (P.toAlgHom.comp E.restriction) (E.coord l)) *
      (P.toAlgHom.comp E.restriction) (cramerEntry E g J l i) =
      (y.toAlgHom (E.coord (J i)) - (P.toAlgHom.comp E.restriction) (E.coord (J i))) *
        (P.toAlgHom.comp E.restriction) (E.jacobianDet g J) := by
    rw [Finset.sum_eq_single (J i)]
    · rw [cramerEntry_apply_embedding, if_pos rfl]
    · intro l' _ hl'
      by_cases hr : l' ∈ Set.range J
      · obtain ⟨j, rfl⟩ := hr
        have hij : i ≠ j := fun h => hl' (h ▸ rfl)
        rw [cramerEntry_apply_embedding, if_neg hij, map_zero, mul_zero]
      · rw [AlgHom.comp_apply P.toAlgHom E.restriction (E.coord l'), hoff l' hr, sub_self, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have happ := newtonVector_expansion_aux E y P hPT hρ1 hρt g J hg i
  rw [hsum] at happ
  have hpar : (P.toAlgHom.comp E.restriction) E.parameter = y.toAlgHom E.parameter := by
    rw [AlgHom.comp_apply, E.restriction_parameter, hPT]
  have hD : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) ≤
      hahnNorm ((P.toAlgHom.comp E.restriction) (E.jacobianDet g J)) := by
    rw [← hδ]
    apply hahnNorm_ge_of_sub_lt
    have h := hahnNorm_sub_le_of_coords E (P.toAlgHom.comp E.restriction) y.toAlgHom hpar.symm (sameResidues_symm hs)
      hρpos (fun l => hahnNorm_sub_le_arcDist_aux E.coord hs l) (E.jacobianDet g J)
    rw [← neg_sub, hahnNorm_neg, hδ]
    exact h.trans_lt (hρh.trans_le htδ)
  have hmain : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) *
      arcDist E.coord y.toAlgHom (P.toAlgHom.comp E.restriction) ≤
      hahnNorm ((y.toAlgHom (E.coord (J i)) - (P.toAlgHom.comp E.restriction) (E.coord (J i))) *
        (P.toAlgHom.comp E.restriction) (E.jacobianDet g J)) := by
    rw [hahnNorm_mul, hl, mul_comm]
    exact mul_le_mul_of_nonneg_left hD hρ0
  have hmem : E.newtonVector g J i ∈ (E.newtonIdeal N : Set A) :=
    newtonEntries_subset_newtonIdeal E N (by
      unfold EtaleCoordinateChart.newtonEntries
      exact ⟨g, hg, J, i, rfl⟩)
  rw [supNorm_eq_setSupNorm]
  refine le_trans ?_ (hahnNorm_le_setSupNorm hmem)
  refine hmain.trans (hahnNorm_ge_of_sub_lt (happ.trans_lt (lt_of_lt_of_le (max_lt ?_ ?_) hmain)))
  · calc hahnNorm (y.toAlgHom E.parameter) ^ N
        ≤ hahnNorm (y.toAlgHom E.parameter) ^ (F.fittingExponent + M) := pow_le_pow_of_le_one ht0 ht1 (by omega)
      _ = hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent * hahnNorm (y.toAlgHom E.parameter) ^ M := pow_add _ _ _
      _ ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) *
            hahnNorm (y.toAlgHom E.parameter) ^ M := mul_le_mul_of_nonneg_right htδ (pow_nonneg ht0 _)
      _ < _ := mul_lt_mul_of_pos_left hlt hδpos
  · rw [sq]
    exact mul_lt_mul_of_pos_right (hρh.trans_le htδ) hρpos

end ArcNorms
end Desingularization.FunctorialResolution.FormalTubes
