import Foliation.Curves.LocalToGlobal.RegularLocalAndHenselizationFacts
import ResolutionCharZero.ForMathlib.RegularLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing MvPolynomial

theorem notMem_maximalIdeal_sq_of_regularSystemOfParameters {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)
    (hspan : Ideal.span (Set.range x) = maximalIdeal R) (hdim : ringKrullDim R = n) (i : Fin n) :
    x i ∉ maximalIdeal R ^ 2 := by
  have hx : ∀ j, x j ∈ maximalIdeal R := fun j => hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  apply IsRegularLocalRing.notMem_maximalIdeal_sq x hx
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rintro v -
    obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal R) v
    have hy' : y ∈ Ideal.span (Set.range x) := hspan ▸ hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hy'
    have hsub : (⟨y, hy⟩ : maximalIdeal R) = ∑ j, c j • (⟨x j, hx j⟩ : maximalIdeal R) := by
      apply Subtype.ext
      simp [← hc]
    rw [hsub, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, ← algebraMap_smul (ResidueField R)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
    rw [hdim] at h
    simp only [Fintype.card_fin]
    exact_mod_cast h.symm

theorem aeval_eq_eval₂_finSuccEquiv {F R : Type u} [Field F] [CommRing R] [Algebra F R] {d : ℕ}
    (x : Fin (d + 1) → R) (p : MvPolynomial (Fin (d + 1)) F) :
    aeval x p = Polynomial.eval₂ (aeval (fun i => x i.succ)).toRingHom (x 0) (MvPolynomial.finSuccEquiv F d p) := by
  have key : (Polynomial.eval₂RingHom (aeval (fun i : Fin d => x i.succ)).toRingHom (x 0)).comp
      (MvPolynomial.finSuccEquiv F d).toRingEquiv.toRingHom = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact (RingHom.congr_fun key p).symm

theorem algebraicIndependent_of_regularSystemOfParameters (F : Type u) [Field F] : ∀ (d : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [Algebra F R] (x : Fin d → R), Ideal.span (Set.range x) = maximalIdeal R → ringKrullDim R = d →
    AlgebraicIndependent F x := by
  intro d
  induction d with
  | zero =>
    intro R _ _ _ x _ _
    exact algebraicIndependent_empty_type
  | succ d ih =>
    intro R _ _ _ x hspan hdim
    have hx0m : x 0 ∈ maximalIdeal R := hspan ▸ Ideal.subset_span ⟨0, rfl⟩
    have hx0sq : x 0 ∉ maximalIdeal R ^ 2 := notMem_maximalIdeal_sq_of_regularSystemOfParameters x hspan hdim 0
    have hx0ne : x 0 ≠ 0 := by
      rintro h
      exact hx0sq (h ▸ Submodule.zero_mem _)

    set I : Ideal R := Ideal.span ({x 0} : Set R) with hI
    have hreg : IsRegularLocalRing (R ⧸ I) := IsRegularLocalRing.quotient_span_singleton hx0m hx0sq
    have hdimQ : ringKrullDim (R ⧸ I) = d := by
      have h := IsRegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hx0m hx0sq
      rw [hdim, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)] at h
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I)]
      have h' : (maximalIdeal (R ⧸ I)).spanFinrank + 1 = d + 1 := by exact_mod_cast h
      exact_mod_cast (by omega : (maximalIdeal (R ⧸ I)).spanFinrank = d)
    set y : Fin d → R ⧸ I := fun i => Ideal.Quotient.mk I (x i.succ) with hy
    have hspanQ : Ideal.span (Set.range y) = maximalIdeal (R ⧸ I) := by
      have hmax : (Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R)).IsMaximal := by
        refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
          (IsLocalRing.maximalIdeal.isMaximal R)).resolve_left fun htop => ?_
        have h1 : (1 : R ⧸ I) ∈ Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R) := htop ▸ Submodule.mem_top
        obtain ⟨r, hr, hr1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
        rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at hr1
        obtain ⟨c, hc⟩ := hr1
        have h1m : (1 : R) ∈ maximalIdeal R := by
          have : (1 : R) = r - x 0 * c := by rw [← hc]; ring
          rw [this]
          exact Ideal.sub_mem _ hr (Ideal.mul_mem_right _ _ hx0m)
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1m)
      rw [← IsLocalRing.eq_maximalIdeal hmax, ← hspan, Ideal.map_span]
      have hr : Ideal.Quotient.mk I '' Set.range x = insert 0 (Set.range y) := by
        rw [← Set.range_comp]
        ext z
        simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff]
        constructor
        · rintro ⟨j, rfl⟩
          refine Fin.cases (Or.inl ?_) (fun k => Or.inr ⟨k, ?_⟩) j
          · simp [Ideal.Quotient.eq_zero_iff_mem, hI]
          · simp [y]
        · rintro (rfl | ⟨k, rfl⟩)
          · exact ⟨0, by simp [Ideal.Quotient.eq_zero_iff_mem, hI]⟩
          · exact ⟨k.succ, by simp [y]⟩
      rw [hr, Ideal.span_insert_zero]
    have hyind := ih (R ⧸ I) y hspanQ hdimQ
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    set q := MvPolynomial.finSuccEquiv F d p with hq
    have hq0 : q ≠ 0 := by
      rw [hq]; exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv F d).injective).2 hp0
    obtain ⟨q1, hqq1, hndvd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq0 0
    simp only [map_zero, sub_zero] at hqq1 hndvd
    have hc0 : q1.coeff 0 ≠ 0 := fun h => hndvd (Polynomial.X_dvd_iff.2 h)
    set φ := (aeval (R := F) (fun i : Fin d => x i.succ)).toRingHom with hφ
    have hev : Polynomial.eval₂ φ (x 0) q = 0 := by
      rw [← aeval_eq_eval₂_finSuccEquiv]; exact hp
    rw [hqq1, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hev
    have hq1 : Polynomial.eval₂ φ (x 0) q1 = 0 :=
      (mul_eq_zero.1 hev).resolve_left (pow_ne_zero _ hx0ne)
    obtain ⟨s, hs⟩ : Polynomial.X ∣ q1 - Polynomial.C (q1.coeff 0) := by
      rw [Polynomial.X_dvd_iff]; simp
    have hq1' : φ (q1.coeff 0) + x 0 * Polynomial.eval₂ φ (x 0) s = 0 := by
      have h2 : q1 = Polynomial.C (q1.coeff 0) + Polynomial.X * s := by rw [← hs]; ring
      rw [h2, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hq1
      exact hq1
    have hred : aeval y (q1.coeff 0) = 0 := by
      have h3 : aeval y (q1.coeff 0) = Ideal.Quotient.mkₐ F I (φ (q1.coeff 0)) := by
        rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rfl
      rw [h3, eq_neg_of_add_eq_zero_left hq1', map_neg, neg_eq_zero, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem, hI]
      exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    exact hc0 ((algebraicIndependent_iff.1 hyind) _ hred)

theorem regularSystemOfParametersAlgebraicIndependent : RegularSystemOfParametersAlgebraicIndependent.{u} := by
  intro F R _ _ _ _ d x hspan hdim
  exact algebraicIndependent_of_regularSystemOfParameters F d R x hspan hdim

end Foliation.Curves.LocalToGlobal
