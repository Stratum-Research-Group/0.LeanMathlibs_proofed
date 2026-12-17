import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.PolynomialRegularity

theorem isRegularLocalRing_congr_iff {A : Type*} [CommRing A] {I I' : Ideal A} [I.IsPrime] [I'.IsPrime] :
    I = I' → (IsRegularLocalRing (Localization.AtPrime I) ↔ IsRegularLocalRing (Localization.AtPrime I')) := by
  rintro rfl
  exact Iff.rfl

theorem nonempty_atPrime_equiv_comap {A : Type*} {B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (Q : Ideal B) [Q.IsPrime] :
    Nonempty (Localization.AtPrime (Ideal.comap e Q) ≃+* Localization.AtPrime Q) := by
  refine ⟨IsLocalization.ringEquivOfRingEquiv (M := (Ideal.comap e Q).primeCompl)
    (T := Q.primeCompl) (Localization.AtPrime (Ideal.comap e Q)) (Localization.AtPrime Q) e ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    show e.symm x ∉ Ideal.comap e Q
    rw [Ideal.mem_comap, e.apply_symm_apply]
    exact hx

theorem isRegularLocalRing_comap_ringEquiv_iff {A : Type*} {B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (Q : Ideal B) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (Ideal.comap e Q)) ↔
      IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨f⟩ := nonempty_atPrime_equiv_comap e Q
  constructor
  · intro _
    exact IsRegularLocalRing.of_ringEquiv f
  · intro _
    exact IsRegularLocalRing.of_ringEquiv f.symm

theorem isRegularLocalRing_polynomial_of_comap_C {R : Type u} [CommRing R] [IsNoetherianRing R] (p : Ideal (Polynomial R))
    [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (Ideal.comap Polynomial.C p)) →
      IsRegularLocalRing (Localization.AtPrime p) := by
  open Polynomial Ideal IsLocalRing in
  (intro h
   let q := p.comap C
   let S := (Localization.AtPrime q)[X]
   let pc := Submonoid.map (C : R →+* R[X]).toMonoidHom q.primeCompl
   let : Algebra R[X] S := Polynomial.algebra R (Localization.AtPrime q)
   have : IsLocalization pc S := Polynomial.isLocalization _ _
   let pS := p.map (algebraMap R[X] S)
   have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by
     rw [Set.disjoint_left]
     rintro _ ⟨a, ha, rfl⟩ hp
     exact ha hp
   have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
   have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
     convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
       (Localization.AtPrime pS) pS
     exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
   have : IsRegularLocalRing (Localization.AtPrime q) := h
   have eq : comap C pS = maximalIdeal (Localization.AtPrime q) := by
     rw [← IsLocalization.map_under q.primeCompl _ (comap C pS),
       ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
     simp only [comap_comap, S, pS]
     rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
       ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
       IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← comap_comap,
       ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
     simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
   have := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal _ pS eq
   exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl
     (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv)

theorem isRegularLocalRing_of_polynomial_constantCoeff {A : Type u} [CommRing A] [IsNoetherianRing A] (q : Ideal A) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (Ideal.comap Polynomial.constantCoeff q)) →
      IsRegularLocalRing (Localization.AtPrime q) := by
  intro hS
  set P : Ideal (Polynomial A) := Ideal.comap Polynomial.constantCoeff q with hP
  set S := Localization.AtPrime P with hSdef
  set R := Localization.AtPrime q with hRdef
  have hmemP : ∀ g : Polynomial A, g ∈ P ↔ g.coeff 0 ∈ q := by
    intro g
    simp [P, Ideal.mem_comap, Polynomial.constantCoeff_apply]
  have hcc : Function.Surjective (Polynomial.constantCoeff : Polynomial A →+* A) :=
    fun a => ⟨Polynomial.C a, by simp⟩
  let φ : S →+* R := Localization.localRingHom P q Polynomial.constantCoeff rfl
  have hφ : Function.Surjective φ :=
    RingHom.surjective_localRingHom_of_surjective (Polynomial.constantCoeff : Polynomial A →+* A) hcc q
  obtain ⟨x, hxdef⟩ : ∃ x : S, x = algebraMap (Polynomial A) S Polynomial.X := ⟨_, rfl⟩
  have hφx : φ x = 0 := by
    rw [hxdef]
    refine (Localization.localRingHom_to_map P q _ rfl Polynomial.X).trans ?_
    simp
  have hxm : x ∈ IsLocalRing.maximalIdeal S := by
    rw [hxdef, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ ((hmemP _).mpr (by simp))
  have hker : RingHom.ker φ = Ideal.span {x} := by
    apply le_antisymm
    · intro s hs
      rw [RingHom.mem_ker] at hs
      obtain ⟨⟨f, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl s
      rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hs
      obtain ⟨m, hm⟩ := hs
      have hm' : (m : A) * f.coeff 0 = 0 := by
        simpa [Polynomial.constantCoeff_apply] using hm
      have hu : Polynomial.C (m : A) ∈ P.primeCompl := by
        show Polynomial.C (m : A) ∉ P
        rw [hmemP, Polynomial.coeff_C_zero]
        exact m.2
      let u : P.primeCompl := ⟨_, hu⟩
      have key : Polynomial.C (m : A) * f = Polynomial.X * (Polynomial.C (m : A) * f.divX) := by
        conv_lhs => rw [← Polynomial.X_mul_divX_add f]
        rw [mul_add, ← Polynomial.C_mul, hm', Polynomial.C_0, add_zero]
        ring
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' S (Polynomial.C (m : A) * f.divX) (u * t), ?_⟩
      rw [hxdef, IsLocalization.mul_mk'_eq_mk'_of_mul, ← key, IsLocalization.mk'_eq_iff_eq]
      congr 1
      simp only [u, Submonoid.coe_mul]
      ring
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hφx
  have hdim : ringKrullDim S ≤ ringKrullDim R + 1 := by
    have h1 := Ideal.height_le_ringKrullDim_quotient_add_one (p := IsLocalRing.maximalIdeal S) hxm
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h1
    have e : (S ⧸ Ideal.span {x}) ≃+* R :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
    rwa [ringKrullDim_eq_of_ringEquiv e] at h1
  have hcoeff : ∀ g ∈ P ^ 2, g.coeff 1 ∈ q := by
    intro g hg
    rw [pow_two] at hg
    refine Submodule.mul_induction_on hg ?_ ?_
    · intro a ha b hb
      have ha' : a.coeff 0 ∈ q := (hmemP a).mp ha
      have hb' : b.coeff 0 ∈ q := (hmemP b).mp hb
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add]
      exact q.add_mem (q.mul_mem_right _ ha') (q.mul_mem_left _ hb')
    · intro a b ha hb
      rw [Polynomial.coeff_add]
      exact q.add_mem ha hb
  have hxm2 : x ∉ IsLocalRing.maximalIdeal S ^ 2 := by
    intro hx
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
      IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hx
    obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, h⟩ := hx
    rw [hxdef] at h
    rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at h
    obtain ⟨⟨c, hc⟩, hcs⟩ := h
    simp only at hcs
    have h2 : c * (Polynomial.X * s) ∈ P ^ 2 := hcs ▸ Ideal.mul_mem_left _ c ha
    have h3 := hcoeff _ h2
    rw [show c * (Polynomial.X * s) = Polynomial.X * (c * s) by ring] at h3
    have e1 : (Polynomial.X * (c * s)).coeff 1 = (c * s).coeff 0 := Polynomial.coeff_X_mul _ 0
    rw [e1] at h3
    have hcs' : c * s ∉ P := fun h' => (Ideal.IsPrime.mem_or_mem inferInstance h').elim hc hs
    exact hcs' ((hmemP _).mpr h3)
  have hgen : (IsLocalRing.maximalIdeal R).spanFinrank + 1 ≤
      (IsLocalRing.maximalIdeal S).spanFinrank := by
    classical
    have fg := (IsLocalRing.maximalIdeal S).fg_of_isNoetherianRing
    obtain ⟨G, hGc, hGs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank fg
    have hxG : x ∈ Submodule.span S (G : Set S) := hGs ▸ hxm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_finset).mp hxG
    have hex : ∃ g ∈ G, IsUnit (c g) := by
      by_contra hne
      simp only [not_exists, not_and] at hne
      apply hxm2
      rw [← hc.2, pow_two]
      refine Ideal.sum_mem _ (fun g hg => ?_)
      rw [smul_eq_mul]
      refine Ideal.mul_mem_mul ?_ ?_
      · exact (IsLocalRing.mem_maximalIdeal _).mpr (hne g hg)
      · rw [← hGs]; exact Submodule.subset_span hg
    obtain ⟨g0, hg0, hu⟩ := hex
    have hmR : IsLocalRing.maximalIdeal R = Ideal.span (φ '' ↑(G.erase g0)) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective φ hφ, ← hGs]
      change Ideal.map φ (Ideal.span (G : Set S)) = _
      rw [Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨g, hg, rfl⟩
        by_cases hgg : g = g0
        · subst hgg
          have h0 : φ (c g) * φ g = - ∑ h ∈ G.erase g, φ (c h) * φ h := by
            have h' := congrArg φ hc.2
            rw [hφx, map_sum] at h'
            simp only [smul_eq_mul, map_mul] at h'
            rw [← Finset.add_sum_erase G _ hg] at h'
            exact eq_neg_of_add_eq_zero_left h'
          have hunit : IsUnit (φ (c g)) := hu.map φ
          have h4 : φ g = ↑hunit.unit⁻¹ * (- ∑ h ∈ G.erase g, φ (c h) * φ h) := by
            rw [← h0, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
          rw [SetLike.mem_coe, h4]
          refine Ideal.mul_mem_left _ _ (neg_mem (Ideal.sum_mem _ fun h hh =>
            Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨h, hh, rfl⟩)))
        · exact Ideal.subset_span ⟨g, Finset.mem_erase.mpr ⟨hgg, hg⟩, rfl⟩
      · apply Ideal.span_mono
        exact Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    rw [hmR, ← hGc, ← Finset.card_erase_add_one hg0]
    gcongr
    calc (Ideal.span (φ '' ↑(G.erase g0))).spanFinrank ≤ (φ '' ↑(G.erase g0)).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite ((G.erase g0).finite_toSet.image _)
      _ ≤ (↑(G.erase g0) : Set S).ncard := Set.ncard_image_le (G.erase g0).finite_toSet
      _ = (G.erase g0).card := Set.ncard_coe_finset _
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hreg := (isRegularLocalRing_iff S).mp hS
  have h3 : ((((IsLocalRing.maximalIdeal R).spanFinrank + 1 : ℕ)) : WithBot ℕ∞) ≤
      ringKrullDim R + 1 := by
    calc _ ≤ (((IsLocalRing.maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) := by
          exact_mod_cast hgen
      _ = ringKrullDim S := hreg
      _ ≤ _ := hdim
  generalize ringKrullDim R = d at h3 ⊢
  generalize (IsLocalRing.maximalIdeal R).spanFinrank = r at h3 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h3 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact_mod_cast le_top
    | coe k =>
      have : r + 1 ≤ k + 1 := by exact_mod_cast h3
      exact_mod_cast (by omega : r ≤ k)

theorem isRegularLocalRing_mvPolynomial_of_comap_C {R : Type u} [CommRing R] [IsNoetherianRing R] :
    ∀ (c : ℕ) (Q : Ideal (MvPolynomial (Fin c) R)) [Q.IsPrime],
      IsRegularLocalRing (Localization.AtPrime (Ideal.comap MvPolynomial.C Q)) →
        IsRegularLocalRing (Localization.AtPrime Q) := by
  intro c
  induction c with
  | zero =>
    intro Q _ h
    have key : Ideal.comap MvPolynomial.C Q =
        Ideal.comap (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm Q := by
      ext x
      change MvPolynomial.C x ∈ Q ↔ (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm x ∈ Q
      rw [MvPolynomial.isEmptyRingEquiv_symm_apply]
    rw [← isRegularLocalRing_comap_ringEquiv_iff (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm Q]
    exact (isRegularLocalRing_congr_iff key).1 h
  | succ c ih =>
    intro Q _ h
    have hx : ∀ x : R, (MvPolynomial.finSuccEquiv R c).symm (Polynomial.C (MvPolynomial.C x)) =
        MvPolynomial.C x := by
      intro x
      have h1 : (Polynomial.C (MvPolynomial.C x) : Polynomial (MvPolynomial (Fin c) R)) =
          algebraMap R (Polynomial (MvPolynomial (Fin c) R)) x := by
        rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      rw [h1, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
    rw [← isRegularLocalRing_comap_ringEquiv_iff (MvPolynomial.finSuccEquiv R c).toRingEquiv.symm Q]
    refine isRegularLocalRing_polynomial_of_comap_C _ (ih _ ?_)
    have key : Ideal.comap MvPolynomial.C Q = Ideal.comap MvPolynomial.C (Ideal.comap Polynomial.C
        (Ideal.comap (MvPolynomial.finSuccEquiv R c).toRingEquiv.symm Q)) := by
      ext x
      change MvPolynomial.C x ∈ Q ↔
        (MvPolynomial.finSuccEquiv R c).symm (Polynomial.C (MvPolynomial.C x)) ∈ Q
      rw [hx]
    exact (isRegularLocalRing_congr_iff key).1 h

theorem isRegularLocalRing_of_mvPolynomial_constantCoeff {R : Type u} [CommRing R] [IsNoetherianRing R] :
    ∀ (c : ℕ) (p : Ideal R) [p.IsPrime],
      IsRegularLocalRing (Localization.AtPrime
        (Ideal.comap (MvPolynomial.constantCoeff : MvPolynomial (Fin c) R →+* R) p)) →
        IsRegularLocalRing (Localization.AtPrime p) := by
  intro c
  induction c with
  | zero =>
    intro p hp h
    let e : MvPolynomial (Fin 0) R ≃+* R := MvPolynomial.isEmptyRingEquiv R (Fin 0)
    have he : ∀ x : MvPolynomial (Fin 0) R, MvPolynomial.constantCoeff x = e x := by
      intro x
      conv_lhs => rw [← e.symm_apply_apply x]
      rw [MvPolynomial.isEmptyRingEquiv_symm_apply, MvPolynomial.constantCoeff_C]
    have hp' : Ideal.comap (MvPolynomial.constantCoeff : MvPolynomial (Fin 0) R →+* R) p =
        Ideal.comap e p := by
      ext x
      simp only [Ideal.mem_comap, he]
    rw [isRegularLocalRing_congr_iff hp', isRegularLocalRing_comap_ringEquiv_iff] at h
    exact h
  | succ c ih =>
    intro p hp h
    let φ := (MvPolynomial.finSuccEquiv R c).toRingEquiv
    let q := Ideal.comap (MvPolynomial.constantCoeff : MvPolynomial (Fin c) R →+* R) p
    let Q := Ideal.comap (Polynomial.constantCoeff : Polynomial (MvPolynomial (Fin c) R) →+* _) q
    have key : ∀ x : MvPolynomial (Fin (c + 1)) R,
        MvPolynomial.constantCoeff (Polynomial.constantCoeff (φ x)) = MvPolynomial.constantCoeff x := by
      intro x
      rw [Polynomial.constantCoeff_apply, MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_eq]
      show MvPolynomial.coeff 0 ((MvPolynomial.finSuccEquiv R c x).coeff 0) = _
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_zero_zero]
    have hQ : IsRegularLocalRing (Localization.AtPrime Q) := by
      rw [← isRegularLocalRing_comap_ringEquiv_iff φ Q]
      refine (isRegularLocalRing_congr_iff ?_).1 h
      ext x
      simp only [Ideal.mem_comap, Q, q]
      rw [key]
    exact ih p (isRegularLocalRing_of_polynomial_constantCoeff q hQ)

end Desingularization.FunctorialResolution.FormalTubes.PolynomialRegularity
