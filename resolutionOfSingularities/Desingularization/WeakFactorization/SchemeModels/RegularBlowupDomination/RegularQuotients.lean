import Mathlib
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
namespace Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination
open IsLocalRing Polynomial
universe u

theorem withBot_enat_eq_nat_of_bounded {d : WithBot ℕ∞} {N : ℕ} (h0 : 0 ≤ d) (h : d ≤ N) : ∃ m : ℕ, d = m := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h (by norm_cast)
    | coe m => exact ⟨m, rfl⟩

theorem maximalIdeal_eq_comap_quotient {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    [IsLocalRing (R ⧸ I)] : maximalIdeal R = (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) := by
  exact (IsLocalRing.eq_maximalIdeal
    (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)).symm

theorem maximalIdeal_quotient_eq_map {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    [IsLocalRing (R ⧸ I)] : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  rw [maximalIdeal_eq_comap_quotient I, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem isRegularLocalRing_of_quotient_span_singleton {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsDomain B]
    {t : B} (ht : t ∈ maximalIdeal B) (ht0 : t ≠ 0) (hq : IsRegularLocalRing (B ⧸ Ideal.span {t})) :
    IsRegularLocalRing B := by
  have hdim : ringKrullDim (B ⧸ Ideal.span {t}) + 1 = ringKrullDim B :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ht0) ht
  have hreg := hq.spanFinrank_maximalIdeal
  have hfg : (maximalIdeal (B ⧸ Ideal.span {t})).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hfg
  have hs' : Ideal.span s = maximalIdeal (B ⧸ Ideal.span {t}) := hs_span
  let g := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {t}))
  have hg : ∀ y, Ideal.Quotient.mk (Ideal.span {t}) (g y) = y := Function.surjInv_eq _
  have himg : Ideal.Quotient.mk (Ideal.span {t}) '' (g '' s) = s := by
    rw [Set.image_image]; simp [hg]
  have hmB : maximalIdeal B = Ideal.span (insert t (g '' s)) := by
    have h1 : maximalIdeal (B ⧸ Ideal.span {t}) =
        (Ideal.span (g '' s)).map (Ideal.Quotient.mk (Ideal.span {t})) := by
      rw [Ideal.map_span, himg]; exact hs'.symm
    rw [maximalIdeal_eq_comap_quotient (Ideal.span {t}), h1,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, Ideal.span_insert]
    exact sup_comm _ _
  have hle : ((maximalIdeal B).spanFinrank : ℕ∞) ≤
      ((maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank : ℕ∞) + 1 := by
    rw [hmB]
    calc ((Ideal.span (insert t (g '' s))).spanFinrank : ℕ∞) ≤ (insert t (g '' s)).encard :=
          Submodule.spanFinrank_span_le_encard _
      _ ≤ (g '' s).encard + 1 := Set.encard_insert_le _ _
      _ ≤ s.encard + 1 := by gcongr; exact Set.encard_image_le _ _
      _ = _ := by rw [hs_card]
  have hle' : (maximalIdeal B).spanFinrank ≤ (maximalIdeal (B ⧸ Ideal.span {t})).spanFinrank + 1 := by
    exact_mod_cast hle
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B ?_
  rw [← hdim, ← hreg]
  exact_mod_cast hle'

private theorem natCast_le_of_le_add_natCast {D : WithBot ℕ∞} {a b n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ D + b) (hab : a + b ≤ n) : (a : WithBot ℕ∞) ≤ D := by
  induction D using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)
    | coe d =>
      have h' : n ≤ d + b := by exact_mod_cast h
      exact_mod_cast (show a ≤ d by omega)

theorem isRegularLocalRing_quotient_span_regularSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (z : Fin n → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n) (V : Finset (Fin n)) :
    IsRegularLocalRing (R ⧸ Ideal.span (z '' (V : Set (Fin n)))) := by
  classical
  set I := Ideal.span (z '' (V : Set (Fin n))) with hI
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span (Set.mem_range_self i)
  have hIm : I ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact hzm i)
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hIm
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  haveI : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hdimle : ringKrullDim R ≤ ringKrullDim (R ⧸ I) + ((V.image z).card : ℕ) := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_card (V.image z) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hzm i)
    rw [Finset.coe_image] at this
    exact this
  have hmS : maximalIdeal (R ⧸ I) =
      Ideal.span ↑(Vᶜ.image (fun i => Ideal.Quotient.mk I (z i))) := by
    rw [maximalIdeal_quotient_eq_map I, ← hz, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i ∈ V
      · have h0 : Ideal.Quotient.mk I (z i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, hi, rfl⟩)
        rw [h0]; exact (Ideal.span _).zero_mem
      · exact Ideal.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hi)))
    · rw [Ideal.span_le]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact Ideal.subset_span ⟨z i, ⟨i, rfl⟩, rfl⟩
  have hcardS : (maximalIdeal (R ⧸ I)).spanFinrank ≤ n - V.card := by
    rw [hmS]
    calc _ ≤ (↑(Vᶜ.image fun i => Ideal.Quotient.mk I (z i)) : Set (R ⧸ I)).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)
      _ = (Vᶜ.image fun i => Ideal.Quotient.mk I (z i)).card := Set.ncard_coe_finset _
      _ ≤ Vᶜ.card := Finset.card_image_le
      _ = n - V.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hVn : V.card ≤ n := by simpa using V.card_le_univ
  have hcardI : (V.image z).card ≤ V.card := Finset.card_image_le
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [hdim] at hdimle
  exact natCast_le_of_le_add_natCast hdimle (by omega)

theorem mem_span_C_mul_X_sub_C_of_eval_ratio {R L : Type*} [CommRing R] [Field L] (f : R →+* L) (hf : Function.Injective f) {a b : R}
    (ha : f a ≠ 0) (hp : (Ideal.span {a}).IsPrime) (hb : b ∉ Ideal.span {a}) :
    ∀ (d : ℕ) (F : R[X]), F.natDegree = d → F.eval₂ f (f b / f a) = 0 → F ∈ Ideal.span {C a * X - C b} := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F hFd hF
  set r := f b / f a with hr
  have hfr : f a * r = f b := by rw [hr]; field_simp
  have hlin : (C a * X - C b).eval₂ f r = 0 := by
    simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, hfr, sub_self]
  rcases d with _ | k
  · rw [eq_C_of_natDegree_eq_zero hFd] at hF ⊢
    rw [eval₂_C] at hF
    have h0 : F.coeff 0 = 0 := hf (by rw [hF, map_zero])
    rw [h0, map_zero]; exact Ideal.zero_mem _
  · have hroot : (scaleRoots F a).IsRoot b := by
      have h1 := scaleRoots_eval₂_mul (p := F) f r a
      rw [hF, mul_zero, hfr, eval₂_at_apply] at h1
      exact hf (h1.trans (map_zero f).symm)
    have hdvd := dvd_term_of_isRoot_of_dvd_terms (p := a) (k + 1) hroot (by
      intro j hj
      rw [coeff_scaleRoots]
      rcases lt_or_gt_of_ne hj with hj | hj
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self a (by omega)) _) _
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul]; exact dvd_zero a)
    rw [coeff_scaleRoots, hFd, Nat.sub_self, pow_zero, mul_one] at hdvd
    have hc : F.coeff (k + 1) ∈ Ideal.span {a} := by
      rcases hp.mem_or_mem (Ideal.mem_span_singleton.mpr hdvd) with h | h
      · exact h
      · exact absurd (hp.mem_of_pow_mem _ h) hb
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hc
    set G := F - C e * X ^ k * (C a * X - C b) with hG
    have hGe : G.eval₂ f r = 0 := by simp [hG, hF, hfr]
    have hexp : C e * X ^ k * (C a * X - C b) = C (e * a) * X ^ (k + 1) - C (e * b) * X ^ k := by
      simp only [map_mul]; ring
    have hGdeg : G.natDegree < k + 1 := by
      have hle : G.natDegree ≤ k + 1 := by
        rw [hG, hexp]
        refine (natDegree_sub_le _ _).trans (max_le hFd.le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)))
        · exact natDegree_C_mul_X_pow_le _ _
        · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_succ k)
      have hcoeff : G.coeff (k + 1) = 0 := by
        rw [hG, hexp, coeff_sub, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow, if_pos rfl,
          if_neg (by omega), ← he]
        ring
      by_contra hcon
      have hGd : G.natDegree = k + 1 := by omega
      have hG0 : G = 0 := by
        rw [← leadingCoeff_eq_zero, leadingCoeff, hGd, hcoeff]
      rw [hG0, natDegree_zero] at hGd
      omega
    have hGmem := ih _ hGdeg G rfl hGe
    have hFG : F = G + C e * X ^ k * (C a * X - C b) := by rw [hG]; ring
    rw [hFG]
    exact Ideal.add_mem _ hGmem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

end Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination
