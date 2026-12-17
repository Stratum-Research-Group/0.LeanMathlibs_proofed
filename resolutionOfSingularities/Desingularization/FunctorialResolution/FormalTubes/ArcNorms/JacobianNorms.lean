import Desingularization.FunctorialResolution.FormalTubes.ArcNorms.SetSupNorm
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes
namespace ArcNorms

open HahnNorm ArcApproximation

variable {κ : Type u} [Field κ] {k : Type u} [Field k] [Algebra k κ]
  {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B} {A : Type u} [CommRing A] [Algebra k A]

private lemma hahnNorm_le_max_sub_aux (x z : HahnRing κ) : hahnNorm x ≤ max (hahnNorm (x - z)) (hahnNorm z) := by
  have h := hahnNorm_add_le_max (x - z) z
  rwa [sub_add_cancel] at h

private lemma hahnNorm_eq_of_sub_lt_aux {x z : HahnRing κ} (h : hahnNorm (x - z) < hahnNorm z) : hahnNorm x = hahnNorm z := by
  apply le_antisymm
  · exact (hahnNorm_le_max_sub_aux x z).trans (max_le h.le le_rfl)
  · have h2 := hahnNorm_le_max_sub_aux z x
    rw [← neg_sub, hahnNorm_neg] at h2
    rcases le_max_iff.mp h2 with h3 | h3
    · exact absurd h3 (not_le.mpr h)
    · exact h3

private lemma isNoetherianRing_of_etale_aux {R S : Type u} [CommRing R] [IsNoetherianRing R] [CommRing S] (inst : Algebra R S)
    (h : @Algebra.Etale R S _ _ inst) : IsNoetherianRing S := by
  letI := inst
  haveI := h
  exact Algebra.FiniteType.isNoetherianRing R S

lemma arcDist_nonneg {R : ℕ} (y : Fin R → A) (P Q : A →ₐ[k] HahnRing κ) : 0 ≤ arcDist y P Q := by
  rw [arcDist.eq_1]
  split_ifs
  · exact Real.iSup_nonneg fun _ => hahnNorm_nonneg _
  · exact zero_le_one

lemma supNorm_eq_setSupNorm {T : A} (y : HahnArc k κ A T) (S : Set A) : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y S = setSupNorm y.toAlgHom S := rfl

lemma vanishingIdeal_antitone (E : EtaleCoordinateChart F A) {n N : ℕ} (h : n ≤ N) : E.vanishingIdeal N ≤ E.vanishingIdeal n := by
  rw [EtaleCoordinateChart.vanishingIdeal.eq_1, EtaleCoordinateChart.vanishingIdeal.eq_1]
  exact Ideal.comap_mono (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h))

lemma jacobianDets_subset_jacobianIdeal (E : EtaleCoordinateChart F A) (N : ℕ) : E.jacobianDets N ⊆ (E.jacobianIdeal N : Set A) := by
  intro x hx
  rw [SetLike.mem_coe, EtaleCoordinateChart.jacobianIdeal.eq_1]
  exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span hx))

lemma pow_le_setSupNorm_jacobianDets (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {M₄ N : ℕ} (h4 : F.fittingExponent < M₄)
    (hMN : M₄ ≤ N) (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal M₄) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄) :
    hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent ≤ setSupNorm y.toAlgHom (E.jacobianDets N) := by
  have hI' : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal N) ≤
      hahnNorm (y.toAlgHom E.parameter) ^ M₄ := by
    refine le_trans ?_ hI
    rw [supNorm_eq_setSupNorm, supNorm_eq_setSupNorm]
    exact setSupNorm_mono _ (vanishingIdeal_antitone E hMN)
  obtain ⟨g, J, hg, hle⟩ := exists_jacobian_minor_norm_ge hFJ E y h4 hI'
  refine hle.trans (hahnNorm_le_setSupNorm ?_)
  rw [EtaleCoordinateChart.jacobianDets.eq_1]
  exact ⟨g, hg, J, rfl⟩

lemma supNorm_jacobianIdeal_eq (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {M₄ N : ℕ} (h4 : F.fittingExponent + 1 ≤ M₄)
    (hMN : M₄ ≤ N) (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal M₄) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄) :
    _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) = setSupNorm y.toAlgHom (E.jacobianDets N) := by
  have ht0 : 0 < hahnNorm (y.toAlgHom E.parameter) := ArcApproximation.norm_pos y.2
  have ht1 : hahnNorm (y.toAlgHom E.parameter) < 1 := y.3
  have hS := pow_le_setSupNorm_jacobianDets hFJ E y (M₄ := M₄) (by omega) hMN hI
  have h1 : setSupNorm y.toAlgHom (E.vanishingIdeal N : Set A) ≤
      hahnNorm (y.toAlgHom E.parameter) ^ (F.fittingExponent + 1) := by
    calc setSupNorm y.toAlgHom (E.vanishingIdeal N : Set A)
        ≤ setSupNorm y.toAlgHom (E.vanishingIdeal M₄ : Set A) := setSupNorm_mono _ (vanishingIdeal_antitone E hMN)
      _ ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄ := by rw [← supNorm_eq_setSupNorm]; exact hI
      _ ≤ hahnNorm (y.toAlgHom E.parameter) ^ (F.fittingExponent + 1) := pow_le_pow_of_le_one ht0.le ht1.le h4
  have h2 : hahnNorm (y.toAlgHom E.parameter) ^ (F.fittingExponent + 1) ≤
      hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent := pow_le_pow_of_le_one ht0.le ht1.le (Nat.le_succ _)
  rw [supNorm_eq_setSupNorm, EtaleCoordinateChart.jacobianIdeal.eq_1, setSupNorm_sup, setSupNorm_sup,
    setSupNorm_span y.toAlgHom (E.jacobianDets N), setSupNorm_span_singleton, map_pow, ArcApproximation.norm_pow]
  apply le_antisymm
  · exact max_le (max_le (h1.trans (h2.trans hS)) le_rfl) (h2.trans hS)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma supNorm_jacobianIdeal_attained (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {M₄ N : ℕ} (h4 : F.fittingExponent + 1 ≤ M₄)
    (hMN : M₄ ≤ N) (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal M₄) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄) :
    ∃ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords), (∀ i, g i ∈ E.vanishingIdeal N) ∧
      hahnNorm (y.toAlgHom (E.jacobianDet g J)) = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) := by
  haveI : IsNoetherianRing A := isNoetherianRing_of_etale_aux _ E.6
  have ht0 : 0 < hahnNorm (y.toAlgHom E.parameter) := ArcApproximation.norm_pos y.2
  obtain ⟨s, hsub, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (E.jacobianDets N)).mp
      (IsNoetherian.noetherian (Ideal.span (E.jacobianDets N)))
  have hspan' : Ideal.span (E.jacobianDets N) = Ideal.span (s : Set A) := hspan
  have hS' : setSupNorm y.toAlgHom (E.jacobianDets N) = setSupNorm y.toAlgHom (s : Set A) := by
    rw [← setSupNorm_span y.toAlgHom (E.jacobianDets N), hspan', setSupNorm_span]
  have hpos : 0 < setSupNorm y.toAlgHom (s : Set A) := by
    rw [← hS']
    exact lt_of_lt_of_le (pow_pos ht0 _) (pow_le_setSupNorm_jacobianDets hFJ E y (M₄ := M₄) (by omega) hMN hI)
  have hne : ((fun a => hahnNorm (y.toAlgHom a)) '' (s : Set A)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : setSupNorm y.toAlgHom (s : Set A) = 0 := by
      simp only [setSupNorm, h, Real.sSup_empty]
    linarith
  obtain ⟨d, hds, hd⟩ := hne.csSup_mem ((s : Set A).toFinite.image _)
  have hdJ := hsub hds
  rw [EtaleCoordinateChart.jacobianDets.eq_1] at hdJ
  obtain ⟨g, hg, J, rfl⟩ := hdJ
  refine ⟨g, J, hg, ?_⟩
  rw [supNorm_jacobianIdeal_eq hFJ E y h4 hMN hI, hS']
  exact hd

lemma supNorm_fittingIdeal_eq_jacobianIdeal (hFJ : FittingIdealEqJacobian.{u}) (E : EtaleCoordinateChart F A) (y : HahnArc k κ A E.parameter) {M₄ N : ℕ} (h4 : F.fittingExponent + 1 ≤ M₄)
    (hMN : M₄ ≤ N) (hI : _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.vanishingIdeal M₄) ≤ hahnNorm (y.toAlgHom E.parameter) ^ M₄) (P' : HahnArc k κ B F.parameter) (hPT : P'.toAlgHom F.parameter = y.toAlgHom E.parameter)
    (hPd : arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) < hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent) :
    (letI := polynomialAlgebraOf (k := k) F.parameter
     _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm P' (fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension)) = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y (E.jacobianIdeal N) := by
  have ht0 : 0 < hahnNorm (y.toAlgHom E.parameter) := ArcApproximation.norm_pos y.2
  have ht1 : hahnNorm (y.toAlgHom E.parameter) < 1 := y.3
  have hSe := pow_le_setSupNorm_jacobianDets hFJ E y (M₄ := M₄) (by omega) hMN hI
  have hS0 := setSupNorm_nonneg y.toAlgHom (E.jacobianDets N)
  have hNe : hahnNorm (y.toAlgHom E.parameter) ^ N < hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent :=
    pow_lt_pow_right_of_lt_one₀ ht0 ht1 (by omega)
  have hδ0 := arcDist_nonneg E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction)
  have hρ0 : 0 < (arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) +
      hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent) / 2 := by
    have := pow_pos ht0 F.fittingExponent; linarith
  have hsame : SameResidues y.toAlgHom (P'.toAlgHom.comp E.restriction) :=
    sameResidue_of_dist_lt_one _ _ _ (hPd.trans_le (pow_le_one₀ ht0.le ht1.le))
  have hT : (P'.toAlgHom.comp E.restriction) E.parameter = y.toAlgHom E.parameter := by
    rw [AlgHom.comp_apply, E.9, hPT]
  have hclose : ∀ a, hahnNorm ((P'.toAlgHom.comp E.restriction) a - y.toAlgHom a) ≤
      (arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) +
        hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent) / 2 := by
    refine hahnNorm_sub_le_of_coords E y.toAlgHom (P'.toAlgHom.comp E.restriction) hT hsame hρ0 fun l => ?_
    rw [← neg_sub, hahnNorm_neg]
    have := norm_sub_le_dist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) hsame l
    linarith
  have hρlt : (arcDist E.coord y.toAlgHom (P'.toAlgHom.comp E.restriction) +
      hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent) / 2 <
      hahnNorm (y.toAlgHom E.parameter) ^ F.fittingExponent := by linarith
  have key := hFJ k B A F E N
  rw [supNorm_jacobianIdeal_eq hFJ E y h4 hMN hI, supNorm_eq_setSupNorm]
  apply le_antisymm
  · refine setSupNorm_le (fun b hb => ?_) hS0
    have hb' := key.le (Ideal.mem_sup_left hb)
    refine (hahnNorm_le_of_mem_sup P'.toAlgHom hb').trans (max_le ?_ ?_)
    · refine setSupNorm_le (fun x hx => ?_) hS0
      refine (hahnNorm_le_of_mem_map P'.toAlgHom E.restriction hx).trans (setSupNorm_le (fun d hd => ?_) hS0)
      refine (hahnNorm_le_max_sub_aux _ (y.toAlgHom d)).trans (max_le ?_ (hahnNorm_le_setSupNorm hd))
      linarith [hclose d]
    · rw [setSupNorm_span_singleton, map_pow, hPT, ArcApproximation.norm_pow]
      linarith
  · obtain ⟨g, J, hg, hd⟩ := supNorm_jacobianIdeal_attained hFJ E y h4 hMN hI
    rw [supNorm_jacobianIdeal_eq hFJ E y h4 hMN hI] at hd
    have hdJ : E.jacobianDet g J ∈ E.jacobianDets N := by
      rw [EtaleCoordinateChart.jacobianDets.eq_1]
      exact ⟨g, hg, J, rfl⟩
    have hmem := key.ge (Ideal.mem_sup_left (Ideal.mem_map_of_mem E.restriction (Ideal.subset_span hdJ)))
    obtain ⟨f, hf, v, hv, hfv⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    have hv' : hahnNorm (P'.toAlgHom (c * F.parameter ^ N)) < setSupNorm y.toAlgHom (E.jacobianDets N) := by
      rw [map_mul, hahnNorm_mul, map_pow, hPT, ArcApproximation.norm_pow]
      have := hahnNorm_le_one (P'.toAlgHom c)
      have := hahnNorm_nonneg (P'.toAlgHom c)
      nlinarith [pow_pos ht0 N]
    have hρd : hahnNorm ((P'.toAlgHom.comp E.restriction) (E.jacobianDet g J)) =
        setSupNorm y.toAlgHom (E.jacobianDets N) := by
      rw [← hd]
      refine hahnNorm_eq_of_sub_lt_aux ?_
      rw [hd]
      linarith [hclose (E.jacobianDet g J)]
    have hfeq : f = E.restriction (E.jacobianDet g J) - c * F.parameter ^ N := by
      rw [← hfv]; ring
    have hψf : hahnNorm (P'.toAlgHom f) = setSupNorm y.toAlgHom (E.jacobianDets N) := by
      rw [← hρd]
      refine hahnNorm_eq_of_sub_lt_aux ?_
      rw [hρd, hfeq, map_sub, AlgHom.comp_apply, sub_sub_cancel_left, hahnNorm_neg]
      exact hv'
    rw [← hψf]
    exact hahnNorm_le_setSupNorm hf

end ArcNorms
end Desingularization.FunctorialResolution.FormalTubes
