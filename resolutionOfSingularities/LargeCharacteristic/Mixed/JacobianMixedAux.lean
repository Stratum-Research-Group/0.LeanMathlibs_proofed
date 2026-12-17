import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import LargeCharacteristic.Mixed.CohenRing
import LargeCharacteristic.Mixed.RegularMixed
import LargeCharacteristic.CharZero.FieldExcellentJacobian
import LargeCharacteristic.Foundations.RegularQuotient

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Field

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {T : Type u} [CommRing T] [IsDomain T] [CharZero T] {m : ℕ}

theorem jacobianMixedAux_span_mul_units {A : Type*} [CommRing A] {h : ℕ} (x : Fin h → A)
    (u : Fin h → A) (hu : ∀ j, IsUnit (u j)) :
    Ideal.span (Set.range fun j => x j * u j) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    obtain ⟨v, hv⟩ := (hu j).exists_right_inv
    have : x j = (x j * u j) * v := by rw [mul_assoc, hv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem jacobianMixedAux_field (r : Ideal (MvPolynomial (Fin m) T)) [r.IsPrime]
    (hr : ∀ t : T, MvPolynomial.C t ∈ r → t = 0) :
    ∃ (h : ℕ) (g : Fin h → MvPolynomial (Fin m) T) (e : Fin h → Fin m), (∀ j, g j ∈ r) ∧
      r.map (algebraMap _ (Localization.AtPrime r)) =
        Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime r) (g j)) ∧
      (Matrix.of fun i j => MvPolynomial.pderiv (e i) (g j)).det ∉ r := by
  classical
  have : CharZero (FractionRing T) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective T (FractionRing T))
  obtain ⟨M, hM⟩ : ∃ M : Submonoid (MvPolynomial (Fin m) T),
      M = (nonZeroDivisors T).map (MvPolynomial.C (σ := Fin m) (R := T)) := ⟨_, rfl⟩
  have : IsLocalization M (MvPolynomial (Fin m) (FractionRing T)) := hM ▸ inferInstance
  have hdisj : Disjoint (M : Set (MvPolynomial (Fin m) T)) (r : Set (MvPolynomial (Fin m) T)) := by
    rw [Set.disjoint_left, hM]
    rintro _ ⟨t, ht, rfl⟩ hrt
    exact nonZeroDivisors.ne_zero ht (hr t hrt)
  obtain ⟨rF, hrF⟩ : ∃ rF : Ideal (MvPolynomial (Fin m) (FractionRing T)),
      rF = r.map (algebraMap (MvPolynomial (Fin m) T) (MvPolynomial (Fin m) (FractionRing T))) :=
    ⟨_, rfl⟩
  have hrFp : rF.IsPrime := hrF ▸ IsLocalization.isPrime_of_isPrime_disjoint M _ r ‹_› hdisj
  have hcomap : rF.comap (algebraMap (MvPolynomial (Fin m) T)
      (MvPolynomial (Fin m) (FractionRing T))) = r :=
    hrF ▸ IsLocalization.under_map_of_isPrime_disjoint M _ ‹_› hdisj
  obtain ⟨h, g', e, hg', hspan', hdet'⟩ := CharZero.jacobianZero_exists (k := FractionRing T) rF
  choose x hx using fun j => IsLocalization.surj M (g' j)
  have hunit : ∀ j, IsUnit (algebraMap (MvPolynomial (Fin m) T)
      (MvPolynomial (Fin m) (FractionRing T)) ((x j).2 : MvPolynomial (Fin m) T)) :=
    fun j => IsLocalization.map_units _ (x j).2
  have hsC : ∀ j, ∃ c : FractionRing T, algebraMap (MvPolynomial (Fin m) T)
      (MvPolynomial (Fin m) (FractionRing T)) ((x j).2 : MvPolynomial (Fin m) T) =
        MvPolynomial.C c := by
    intro j
    have h2 : ((x j).2 : MvPolynomial (Fin m) T) ∈
        (nonZeroDivisors T).map (MvPolynomial.C (σ := Fin m) (R := T)) := hM ▸ (x j).2.2
    obtain ⟨t, -, ht⟩ := h2
    refine ⟨algebraMap T (FractionRing T) t, ?_⟩
    rw [← ht, MvPolynomial.algebraMap_def, MvPolynomial.map_C]
  have hmem : ∀ j, (x j).1 ∈ r := by
    intro j
    rw [← hcomap, Ideal.mem_comap, ← hx j]
    exact Ideal.mul_mem_right _ _ (hg' j)
  refine ⟨h, fun j => (x j).1, e, hmem, ?_, ?_⟩
  · have hloc : IsLocalization.AtPrime (Localization.AtPrime rF) r := by
      have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
        (Localization.AtPrime rF) rF
      convert this using 3
      exact hcomap.symm
    let E : Localization.AtPrime r ≃ₐ[MvPolynomial (Fin m) T] Localization.AtPrime rF :=
      IsLocalization.algEquiv r.primeCompl (Localization.AtPrime r) (Localization.AtPrime rF)
    have hE : ∀ y, E (algebraMap _ (Localization.AtPrime r) y) =
        algebraMap _ (Localization.AtPrime rF)
          (algebraMap (MvPolynomial (Fin m) T) (MvPolynomial (Fin m) (FractionRing T)) y) := by
      intro y
      rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) T)
        (MvPolynomial (Fin m) (FractionRing T)) (Localization.AtPrime rF)]
    have key1 : (r.map (algebraMap _ (Localization.AtPrime r))).map (E : Localization.AtPrime r →+*
        Localization.AtPrime rF) = maximalIdeal (Localization.AtPrime rF) := by
      rw [Ideal.map_map, ← Localization.AtPrime.map_eq_maximalIdeal,
        congrArg (fun I => Ideal.map (algebraMap (MvPolynomial (Fin m) (FractionRing T))
          (Localization.AtPrime rF)) I) hrF, Ideal.map_map]
      congr 1
      exact RingHom.ext fun y => hE y
    have key2 : (Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime r) (x j).1)).map
        (E : Localization.AtPrime r →+* Localization.AtPrime rF) =
        maximalIdeal (Localization.AtPrime rF) := by
      rw [Ideal.map_span, ← Set.range_comp, ← hspan']
      have hfun : ((E : Localization.AtPrime r →+* Localization.AtPrime rF) ∘
          fun j => algebraMap _ (Localization.AtPrime r) (x j).1) = fun j =>
          algebraMap _ (Localization.AtPrime rF) (g' j) *
            algebraMap _ (Localization.AtPrime rF) (algebraMap (MvPolynomial (Fin m) T)
              (MvPolynomial (Fin m) (FractionRing T)) ((x j).2 : MvPolynomial (Fin m) T)) := by
        funext j
        rw [Function.comp_apply, RingHom.coe_coe, hE, ← hx j, map_mul]
      rw [hfun]
      exact jacobianMixedAux_span_mul_units _ _ fun j => (hunit j).map _
    rw [← Ideal.comap_map_of_bijective (E : Localization.AtPrime r →+* Localization.AtPrime rF)
      E.bijective (I := r.map _), ← Ideal.comap_map_of_bijective (E : Localization.AtPrime r →+*
        Localization.AtPrime rF) E.bijective (I := Ideal.span _), key1, key2]
  · intro hdet
    have h1 := Ideal.mem_map_of_mem (algebraMap (MvPolynomial (Fin m) T)
      (MvPolynomial (Fin m) (FractionRing T))) hdet
    rw [← hrF, RingHom.map_det] at h1
    have hmat : (algebraMap (MvPolynomial (Fin m) T)
        (MvPolynomial (Fin m) (FractionRing T))).mapMatrix
        (Matrix.of fun i j => MvPolynomial.pderiv (e i) (x j).1) =
        Matrix.of fun i j => algebraMap (MvPolynomial (Fin m) T)
          (MvPolynomial (Fin m) (FractionRing T)) ((x j).2 : MvPolynomial (Fin m) T) *
            MvPolynomial.pderiv (e i) (g' j) := by
      ext i j
      obtain ⟨c, hc⟩ := hsC j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
        MvPolynomial.algebraMap_def, ← MvPolynomial.pderiv_map, ← MvPolynomial.algebraMap_def,
        ← hx j, Derivation.leibniz, hc, MvPolynomial.pderiv_C, smul_zero, zero_add, smul_eq_mul]
    have hdm := Matrix.det_mul_row (fun j => algebraMap (MvPolynomial (Fin m) T)
      (MvPolynomial (Fin m) (FractionRing T)) ((x j).2 : MvPolynomial (Fin m) T))
      (Matrix.of fun i j => MvPolynomial.pderiv (e i) (g' j))
    simp only [Matrix.of_apply] at hdm
    rw [hmat, hdm] at h1
    rcases hrFp.mem_or_mem h1 with h2 | h2
    · obtain ⟨j, -, hj⟩ := (hrFp.prod_mem_iff).1 h2
      exact hrFp.ne_top (Ideal.eq_top_of_isUnit_mem _ hj (hunit j))
    · exact hdet' h2

end Field

section Good

def jacobianMixedAux_Good {C S : Type*} [CommRing C] [CommRing S] (ι : C →+* S) (r : Ideal S)
    [r.IsPrime] : Prop :=
  ∃ (h : ℕ) (g : Fin h → S) (d : Fin h → S →+ S),
    (∀ i a b, d i (a * b) = a * d i b + b * d i a) ∧ (∀ i c, d i (ι c) = 0) ∧ (∀ j, g j ∈ r) ∧
    r.map (algebraMap S (Localization.AtPrime r)) =
      Ideal.span (Set.range fun j => algebraMap S (Localization.AtPrime r) (g j)) ∧
    (Matrix.of fun i j => d i (g j)).det ∉ r

theorem jacobianMixedAux_good_comap {C S S' : Type*} [CommRing C] [CommRing S] [CommRing S']
    (ι : C →+* S) (ι' : C →+* S') (ψ : S ≃+* S') (hψ : ∀ c, ψ (ι c) = ι' c) (r' : Ideal S')
    [r'.IsPrime] (h : jacobianMixedAux_Good ι' r') :
    jacobianMixedAux_Good ι (r'.comap (ψ : S →+* S')) := by
  classical
  obtain ⟨h, g', d', hl, hc, hg, hspan, hdet⟩ := h
  refine ⟨h, fun j => ψ.symm (g' j), fun i => ((ψ.symm : S' →+* S) : S' →+ S).comp
    ((d' i).comp ((ψ : S →+* S') : S →+ S')), ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b
    simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_coe, Function.comp_apply, RingEquiv.coe_toRingHom,
      map_mul, hl, map_add, RingEquiv.symm_apply_apply]
  · intro i c
    simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_coe, Function.comp_apply,
      RingEquiv.coe_toRingHom, hψ, hc, map_zero]
  · intro j
    rw [Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact hg j
  · let L := Localization.localRingEquiv (r'.comap (ψ : S →+* S')) r' ψ rfl
    have hL : ∀ s, L (algebraMap S _ s) = algebraMap S' (Localization.AtPrime r') (ψ s) := by
      intro s
      exact Localization.localRingHom_to_map _ _ _ rfl s
    have key1 : ((r'.comap (ψ : S →+* S')).map (algebraMap S _)).map L.toRingHom =
        r'.map (algebraMap S' (Localization.AtPrime r')) := by
      rw [Ideal.map_map]
      have : L.toRingHom.comp (algebraMap S (Localization.AtPrime (r'.comap (ψ : S →+* S')))) =
          (algebraMap S' (Localization.AtPrime r')).comp (ψ : S →+* S') := RingHom.ext hL
      rw [this, ← Ideal.map_map, Ideal.map_comap_of_surjective (ψ : S →+* S') ψ.surjective]
    have key2 : (Ideal.span (Set.range fun j => algebraMap S (Localization.AtPrime
        (r'.comap (ψ : S →+* S'))) (ψ.symm (g' j)))).map L.toRingHom =
        Ideal.span (Set.range fun j => algebraMap S' (Localization.AtPrime r') (g' j)) := by
      rw [Ideal.map_span, ← Set.range_comp]
      congr 2
      funext j
      rw [Function.comp_apply]
      exact (hL _).trans (by rw [RingEquiv.apply_symm_apply])
    rw [← Ideal.comap_map_of_bijective L.toRingHom L.bijective (I := Ideal.map _ _),
      ← Ideal.comap_map_of_bijective L.toRingHom L.bijective (I := Ideal.span _), key1, key2, hspan]
  · intro hd
    apply hdet
    have h1 : (ψ : S →+* S') ((Matrix.of fun i j => ((ψ.symm : S' →+* S) : S' →+ S).comp
        ((d' i).comp ((ψ : S →+* S') : S →+ S')) (ψ.symm (g' j))).det) ∈ r' := hd
    rw [RingHom.map_det] at h1
    convert h1 using 2
    ext i j
    simp

end Good

section Deriv

variable {A : Type*} [CommRing A]

def jacobianMixedAux_liftMv {σ : Type*} (δ : A →+ A) : MvPolynomial σ A →+ MvPolynomial σ A :=
  (AddMonoidAlgebra.coeffAddEquiv (R := A) (M := σ →₀ ℕ)).symm.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom δ).comp
      (AddMonoidAlgebra.coeffAddEquiv (R := A) (M := σ →₀ ℕ)).toAddMonoidHom)

theorem jacobianMixedAux_coeff_liftMv {σ : Type*} (δ : A →+ A) (f : MvPolynomial σ A)
    (β : σ →₀ ℕ) : MvPolynomial.coeff β (jacobianMixedAux_liftMv δ f) = δ (MvPolynomial.coeff β f) :=
  rfl

theorem jacobianMixedAux_liftMv_mul {σ : Type*} (δ : A →+ A)
    (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) (f g : MvPolynomial σ A) :
    jacobianMixedAux_liftMv δ (f * g) =
      f * jacobianMixedAux_liftMv δ g + g * jacobianMixedAux_liftMv δ f := by
  classical
  ext μ
  rw [mul_comm g]
  simp only [MvPolynomial.coeff_add_apply, jacobianMixedAux_coeff_liftMv, MvPolynomial.coeff_mul, map_sum,
    hδ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem jacobianMixedAux_liftMv_C {σ : Type*} (δ : A →+ A) (a : A) :
    jacobianMixedAux_liftMv (σ := σ) δ (MvPolynomial.C a) = MvPolynomial.C (δ a) := by
  classical
  ext μ
  rw [jacobianMixedAux_coeff_liftMv, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

theorem jacobianMixedAux_liftMv_X {σ : Type*} (δ : A →+ A)
    (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) (j : σ) :
    jacobianMixedAux_liftMv δ (MvPolynomial.X j : MvPolynomial σ A) = 0 := by
  classical
  have h1 : δ 1 = 0 := by
    have := hδ 1 1
    rw [one_mul, one_mul] at this
    linear_combination -this
  ext μ
  rw [jacobianMixedAux_coeff_liftMv, MvPolynomial.coeff_X, MvPolynomial.coeff_zero_apply]
  split_ifs <;> simp [h1]

def jacobianMixedAux_liftPS (δ : A →+ A) : PowerSeries A →+ PowerSeries A where
  toFun f := PowerSeries.mk fun n => δ (PowerSeries.coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

theorem jacobianMixedAux_coeff_liftPS (δ : A →+ A) (f : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (jacobianMixedAux_liftPS δ f) = δ (PowerSeries.coeff n f) := by
  simp [jacobianMixedAux_liftPS]

theorem jacobianMixedAux_liftPS_mul (δ : A →+ A) (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a)
    (f g : PowerSeries A) :
    jacobianMixedAux_liftPS δ (f * g) =
      f * jacobianMixedAux_liftPS δ g + g * jacobianMixedAux_liftPS δ f := by
  ext n
  rw [mul_comm g]
  simp only [map_add, jacobianMixedAux_coeff_liftPS, PowerSeries.coeff_mul, map_sum, hδ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem jacobianMixedAux_liftPS_C (δ : A →+ A) (a : A) :
    jacobianMixedAux_liftPS δ (PowerSeries.C a) = PowerSeries.C (δ a) := by
  ext n
  rw [jacobianMixedAux_coeff_liftPS, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem jacobianMixedAux_liftPS_X (δ : A →+ A) (hδ : ∀ a b, δ (a * b) = a * δ b + b * δ a) :
    jacobianMixedAux_liftPS δ (PowerSeries.X : PowerSeries A) = 0 := by
  have h1 : δ 1 = 0 := by
    have := hδ 1 1
    rw [one_mul, one_mul] at this
    linear_combination -this
  ext n
  rw [jacobianMixedAux_coeff_liftPS, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp [h1]

end Deriv

section Unique

variable {C : Type*} [CommRing C] {k m : ℕ}

theorem jacobianMixedAux_split (N : ℕ) (a : MvPowerSeries (Fin k) C)
    (ha : ∀ α : Fin k →₀ ℕ, α.degree < N + 1 → MvPowerSeries.coeff α a = 0) :
    ∃ b : Fin k → MvPowerSeries (Fin k) C, a = ∑ i, MvPowerSeries.X i * b i ∧
      ∀ i (γ : Fin k →₀ ℕ), γ.degree < N → MvPowerSeries.coeff γ (b i) = 0 := by
  classical
  let b : Fin k → MvPowerSeries (Fin k) C := fun i γ =>
    if ∀ j : Fin k, j < i → γ j = 0 then MvPowerSeries.coeff (γ + Finsupp.single i 1) a else 0
  have hb : ∀ i γ, MvPowerSeries.coeff γ (b i) = if ∀ j : Fin k, j < i → γ j = 0 then
      MvPowerSeries.coeff (γ + Finsupp.single i 1) a else 0 := fun _ _ => rfl
  refine ⟨b, ?_, ?_⟩
  · ext α
    rw [map_sum]
    simp_rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
    by_cases hα : α = 0
    · subst hα
      rw [ha 0 (by simp)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [if_neg]
      intro hle
      have := hle i
      simp at this
    · have hne : α.support.Nonempty := Finsupp.support_nonempty_iff.2 hα
      set i0 := α.support.min' hne with hi0
      have hi0mem : α i0 ≠ 0 := Finsupp.mem_support_iff.1 (α.support.min'_mem hne)
      have hlt : ∀ j, j < i0 → α j = 0 := by
        intro j hj
        by_contra hj0
        exact absurd (α.support.min'_le j (Finsupp.mem_support_iff.2 hj0)) (not_le.2 hj)
      rw [Finset.sum_eq_single i0]
      · rw [if_pos (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi0mem)), hb, if_pos,
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi0mem))]
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj), hlt j hj]
        rfl
      · intro i _ hi
        split_ifs with hle
        · rw [hb, if_neg]
          intro hall
          have hi1 : α i ≠ 0 := by
            have := Finsupp.single_le_iff.1 hle
            omega
          have hle0 : i0 ≤ i := α.support.min'_le i (Finsupp.mem_support_iff.2 hi1)
          have := hall i0 (lt_of_le_of_ne hle0 (Ne.symm hi))
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hi)] at this
          exact hi0mem (by simpa using this)
        · rfl
      · intro h
        exact absurd (Finset.mem_univ _) h
  · intro i γ hγ
    rw [hb]
    split_ifs
    · apply ha
      rw [map_add, Finsupp.degree_single]
      omega
    · rfl

theorem jacobianMixedAux_deriv_eq_zero
    (Δ : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C) →+
      MvPolynomial (Fin m) (MvPowerSeries (Fin k) C))
    (hl : ∀ a b, Δ (a * b) = a * Δ b + b * Δ a)
    (hC : ∀ c, Δ (MvPolynomial.C (MvPowerSeries.C c)) = 0)
    (hT : ∀ l, Δ (MvPolynomial.C (MvPowerSeries.X l)) = 0)
    (hX : ∀ j, Δ (MvPolynomial.X j) = 0) : Δ = 0 := by
  classical
  have hA : ∀ (N : ℕ) (a : MvPowerSeries (Fin k) C),
      (∀ α : Fin k →₀ ℕ, α.degree < N + 1 → MvPowerSeries.coeff α a = 0) →
      ∀ (β : Fin m →₀ ℕ) (α : Fin k →₀ ℕ), α.degree < N →
        MvPowerSeries.coeff α (MvPolynomial.coeff β (Δ (MvPolynomial.C a))) = 0 := by
    intro N
    induction N with
    | zero => intro a _ β α hα; omega
    | succ N ih =>
      intro a ha β α hα
      obtain ⟨b, hab, hb⟩ := jacobianMixedAux_split (N + 1) a ha
      have hsum : Δ (MvPolynomial.C a) = ∑ i, MvPolynomial.C (MvPowerSeries.X i) *
          Δ (MvPolynomial.C (b i)) := by
        rw [hab, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hl, hT, mul_zero, add_zero]
      rw [hsum, MvPolynomial.coeff_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
      split_ifs with hle
      · apply ih (b i) (hb i) β
        have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
        rw [map_add, Finsupp.degree_single] at h1
        omega
      · rfl
  have hB : ∀ P : MvPolynomial (Fin k) C, Δ (MvPolynomial.C (P : MvPowerSeries (Fin k) C)) = 0 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.coe_C, hC]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p l hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hl, hp, hT, mul_zero,
        mul_zero, add_zero]
  have hCa : ∀ a : MvPowerSeries (Fin k) C, Δ (MvPolynomial.C a) = 0 := by
    intro a
    ext β α
    have hsplit : a = (a - ((MvPowerSeries.truncTotal (α.degree + 2) a : MvPolynomial (Fin k) C) :
        MvPowerSeries (Fin k) C)) + ((MvPowerSeries.truncTotal (α.degree + 2) a :
          MvPolynomial (Fin k) C) : MvPowerSeries (Fin k) C) := by ring
    rw [hsplit, map_add, map_add, hB, add_zero, MvPolynomial.coeff_zero_apply, map_zero]
    refine hA (α.degree + 1) _ (fun γ hγ => ?_) β α (by omega)
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hγ, sub_self]
  refine AddMonoidHom.ext fun s => ?_
  induction s using MvPolynomial.induction_on with
  | C a => rw [hCa, AddMonoidHom.zero_apply]
  | add p q hp hq =>
    rw [AddMonoidHom.zero_apply] at hp hq ⊢
    rw [map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [AddMonoidHom.zero_apply] at hp ⊢
    rw [hl, hp, hX, mul_zero, mul_zero, add_zero]

def jacobianMixedAux_dT (l : Fin k) :
    MvPolynomial (Fin m) (MvPowerSeries (Fin k) C) →+ MvPolynomial (Fin m) (MvPowerSeries (Fin k) C) :=
  jacobianMixedAux_liftMv (MvPowerSeries.pderiv (R := C) l).toLinearMap.toAddMonoidHom

def jacobianMixedAux_dX (j : Fin m) :
    MvPolynomial (Fin m) (MvPowerSeries (Fin k) C) →+ MvPolynomial (Fin m) (MvPowerSeries (Fin k) C) :=
  (MvPolynomial.pderiv j).toLinearMap.toAddMonoidHom

theorem jacobianMixedAux_dT_mul (l : Fin k) (a b : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C)) :
    jacobianMixedAux_dT l (a * b) = a * jacobianMixedAux_dT l b + b * jacobianMixedAux_dT l a :=
  jacobianMixedAux_liftMv_mul _ (fun x y => by simp [Derivation.leibniz, smul_eq_mul]) a b

theorem jacobianMixedAux_dX_mul (j : Fin m) (a b : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C)) :
    jacobianMixedAux_dX j (a * b) = a * jacobianMixedAux_dX j b + b * jacobianMixedAux_dX j a := by
  simp [jacobianMixedAux_dX, Derivation.leibniz, smul_eq_mul]

theorem jacobianMixedAux_dT_C (l : Fin k) (a : MvPowerSeries (Fin k) C) :
    jacobianMixedAux_dT (m := m) l (MvPolynomial.C a) = MvPolynomial.C (MvPowerSeries.pderiv (R := C) l a) :=
  jacobianMixedAux_liftMv_C _ a

theorem jacobianMixedAux_dT_X (l : Fin k) (j : Fin m) :
    jacobianMixedAux_dT (C := C) l (MvPolynomial.X j) = 0 :=
  jacobianMixedAux_liftMv_X _ (fun x y => by simp [Derivation.leibniz, smul_eq_mul]) j

theorem jacobianMixedAux_leibniz_sum {S : Type*} [CommRing S] {ι : Type*} (s : Finset ι)
    (c : ι → S) (D : ι → S →+ S) (hD : ∀ i a b, D i (a * b) = a * D i b + b * D i a) (a b : S) :
    (∑ i ∈ s, (AddMonoidHom.mulLeft (c i)).comp (D i)) (a * b) =
      a * (∑ i ∈ s, (AddMonoidHom.mulLeft (c i)).comp (D i)) b +
        b * (∑ i ∈ s, (AddMonoidHom.mulLeft (c i)).comp (D i)) a := by
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_mulLeft, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem jacobianMixedAux_deriv_eq_sum
    (Δ : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C) →+
      MvPolynomial (Fin m) (MvPowerSeries (Fin k) C))
    (hl : ∀ a b, Δ (a * b) = a * Δ b + b * Δ a)
    (hC : ∀ c, Δ (MvPolynomial.C (MvPowerSeries.C c)) = 0) :
    Δ = ∑ l, (AddMonoidHom.mulLeft (Δ (MvPolynomial.C (MvPowerSeries.X l)))).comp
        (jacobianMixedAux_dT l) +
      ∑ j, (AddMonoidHom.mulLeft (Δ (MvPolynomial.X j))).comp (jacobianMixedAux_dX j) := by
  classical
  rw [← sub_eq_zero]
  apply jacobianMixedAux_deriv_eq_zero
  · intro a b
    have h1 := jacobianMixedAux_leibniz_sum Finset.univ
      (fun l => Δ (MvPolynomial.C (MvPowerSeries.X l))) jacobianMixedAux_dT
      (fun l => jacobianMixedAux_dT_mul l) a b
    have h2 := jacobianMixedAux_leibniz_sum Finset.univ (fun j => Δ (MvPolynomial.X j))
      jacobianMixedAux_dX (fun j => jacobianMixedAux_dX_mul j) a b
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply] at h1 h2 ⊢
    rw [hl, h1, h2]
    ring
  · intro c
    simp [jacobianMixedAux_dT_C, jacobianMixedAux_dX, hC]
  · intro l'
    simp [jacobianMixedAux_dT_C, jacobianMixedAux_dX, MvPowerSeries.pderiv_X, Pi.single_apply]
  · intro j'
    simp [jacobianMixedAux_dT_X, jacobianMixedAux_dX, MvPolynomial.pderiv_X, Pi.single_apply]

end Unique

section Weierstrass

variable {C : Type*} [CommRing C] {k m : ℕ}

def jacobianMixedAux_phi :
    MvPolynomial (Fin (m + 1)) (MvPowerSeries (Fin k) C) →+*
      MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C).comp PowerSeries.C)
    (Fin.cons (MvPolynomial.C PowerSeries.X) MvPolynomial.X)

theorem jacobianMixedAux_phi_C (a : MvPowerSeries (Fin k) C) :
    jacobianMixedAux_phi (m := m) (MvPolynomial.C a) = MvPolynomial.C (PowerSeries.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem jacobianMixedAux_phi_X_zero :
    jacobianMixedAux_phi (C := C) (k := k) (m := m) (MvPolynomial.X 0) =
      MvPolynomial.C PowerSeries.X := by
  simp [jacobianMixedAux_phi]

theorem jacobianMixedAux_phi_X_succ (j : Fin m) :
    jacobianMixedAux_phi (C := C) (k := k) (MvPolynomial.X j.succ) = MvPolynomial.X j := by
  simp [jacobianMixedAux_phi]

theorem jacobianMixedAux_twisted_ext {R T σ : Type*} [CommRing R] [CommRing T]
    (φ : MvPolynomial σ R →+* T) (F G : MvPolynomial σ R →+ T)
    (hF : ∀ a b, F (a * b) = φ a * F b + φ b * F a) (hG : ∀ a b, G (a * b) = φ a * G b + φ b * G a)
    (hC : ∀ r, F (MvPolynomial.C r) = G (MvPolynomial.C r))
    (hX : ∀ i, F (MvPolynomial.X i) = G (MvPolynomial.X i)) : F = G := by
  refine AddMonoidHom.ext fun s => ?_
  induction s using MvPolynomial.induction_on with
  | C r => exact hC r
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [hF, hG, hp, hX]

def jacobianMixedAux_dT' (l : Fin k) :
    MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) →+
      MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) :=
  jacobianMixedAux_liftMv (jacobianMixedAux_liftPS (MvPowerSeries.pderiv (R := C) l).toLinearMap.toAddMonoidHom)

def jacobianMixedAux_dX0' :
    MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) →+
      MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) :=
  jacobianMixedAux_liftMv (PowerSeries.derivative (R := MvPowerSeries (Fin k) C)).toLinearMap.toAddMonoidHom

def jacobianMixedAux_dX' (j : Fin m) :
    MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) →+
      MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) :=
  (MvPolynomial.pderiv j).toLinearMap.toAddMonoidHom

theorem jacobianMixedAux_pderiv_leib (l : Fin k) (x y : MvPowerSeries (Fin k) C) :
    (MvPowerSeries.pderiv (R := C) l).toLinearMap.toAddMonoidHom (x * y) =
      x * (MvPowerSeries.pderiv (R := C) l).toLinearMap.toAddMonoidHom y +
        y * (MvPowerSeries.pderiv (R := C) l).toLinearMap.toAddMonoidHom x := by
  simp [Derivation.leibniz, smul_eq_mul]

theorem jacobianMixedAux_dT'_mul (l : Fin k)
    (a b : MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C))) :
    jacobianMixedAux_dT' l (a * b) = a * jacobianMixedAux_dT' l b + b * jacobianMixedAux_dT' l a :=
  jacobianMixedAux_liftMv_mul _ (jacobianMixedAux_liftPS_mul _ (jacobianMixedAux_pderiv_leib l)) a b

theorem jacobianMixedAux_dX0'_mul
    (a b : MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C))) :
    jacobianMixedAux_dX0' (a * b) = a * jacobianMixedAux_dX0' b + b * jacobianMixedAux_dX0' a :=
  jacobianMixedAux_liftMv_mul _ (fun x y => by simp [Derivation.leibniz, smul_eq_mul]) a b

theorem jacobianMixedAux_dX'_mul (j : Fin m)
    (a b : MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C))) :
    jacobianMixedAux_dX' j (a * b) = a * jacobianMixedAux_dX' j b + b * jacobianMixedAux_dX' j a := by
  simp [jacobianMixedAux_dX', Derivation.leibniz, smul_eq_mul]

theorem jacobianMixedAux_dT'_CX (l : Fin k) :
    jacobianMixedAux_dT' (C := C) (m := m) l (MvPolynomial.C PowerSeries.X) = 0 := by
  rw [jacobianMixedAux_dT', jacobianMixedAux_liftMv_C,
    jacobianMixedAux_liftPS_X _ (jacobianMixedAux_pderiv_leib (C := C) l), map_zero]

theorem jacobianMixedAux_dT'_X (l : Fin k) (j : Fin m) :
    jacobianMixedAux_dT' (C := C) l (MvPolynomial.X j) = 0 :=
  jacobianMixedAux_liftMv_X _
    (jacobianMixedAux_liftPS_mul _ (jacobianMixedAux_pderiv_leib (C := C) l)) j

theorem jacobianMixedAux_comm_dT (l : Fin k) (x : MvPolynomial (Fin (m + 1)) (MvPowerSeries (Fin k) C)) :
    jacobianMixedAux_dT' l (jacobianMixedAux_phi x) = jacobianMixedAux_phi (jacobianMixedAux_dT l x) := by
  have := jacobianMixedAux_twisted_ext jacobianMixedAux_phi
    ((jacobianMixedAux_dT' l).comp (jacobianMixedAux_phi (C := C) (k := k) (m := m)).toAddMonoidHom)
    ((jacobianMixedAux_phi (C := C) (k := k) (m := m)).toAddMonoidHom.comp (jacobianMixedAux_dT l))
    (fun a b => by simp [jacobianMixedAux_dT'_mul])
    (fun a b => by simp [jacobianMixedAux_dT_mul])
    (fun a => by
      simp [jacobianMixedAux_phi_C, jacobianMixedAux_dT_C, jacobianMixedAux_dT',
        jacobianMixedAux_liftMv_C, jacobianMixedAux_liftPS_C])
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [jacobianMixedAux_phi_X_zero, jacobianMixedAux_dT_X, jacobianMixedAux_dT'_CX]
      · simp [jacobianMixedAux_phi_X_succ, jacobianMixedAux_dT_X, jacobianMixedAux_dT'_X])
  exact DFunLike.congr_fun this x

theorem jacobianMixedAux_comm_dX0 (x : MvPolynomial (Fin (m + 1)) (MvPowerSeries (Fin k) C)) :
    jacobianMixedAux_dX0' (jacobianMixedAux_phi x) = jacobianMixedAux_phi (jacobianMixedAux_dX 0 x) := by
  have hd : ∀ x y : PowerSeries (MvPowerSeries (Fin k) C),
      (PowerSeries.derivative (R := MvPowerSeries (Fin k) C)).toLinearMap.toAddMonoidHom (x * y) =
        x * (PowerSeries.derivative (R := MvPowerSeries (Fin k) C)).toLinearMap.toAddMonoidHom y +
          y * (PowerSeries.derivative (R := MvPowerSeries (Fin k) C)).toLinearMap.toAddMonoidHom x :=
    fun x y => by simp [Derivation.leibniz, smul_eq_mul]
  have := jacobianMixedAux_twisted_ext jacobianMixedAux_phi
    ((jacobianMixedAux_dX0' (C := C) (k := k) (m := m)).comp
      (jacobianMixedAux_phi (C := C) (k := k) (m := m)).toAddMonoidHom)
    ((jacobianMixedAux_phi (C := C) (k := k) (m := m)).toAddMonoidHom.comp (jacobianMixedAux_dX 0))
    (fun a b => by simp [jacobianMixedAux_dX0'_mul])
    (fun a b => by simp [jacobianMixedAux_dX_mul])
    (fun a => by
      simp [jacobianMixedAux_phi_C, jacobianMixedAux_dX, jacobianMixedAux_dX0',
        jacobianMixedAux_liftMv_C])
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [jacobianMixedAux_phi_X_zero, jacobianMixedAux_dX, jacobianMixedAux_dX0',
          jacobianMixedAux_liftMv_C]
      · simp [jacobianMixedAux_phi_X_succ, jacobianMixedAux_dX, jacobianMixedAux_dX0',
          jacobianMixedAux_liftMv_X _ hd, MvPolynomial.pderiv_X])
  exact DFunLike.congr_fun this x

theorem jacobianMixedAux_comm_dX (j : Fin m)
    (x : MvPolynomial (Fin (m + 1)) (MvPowerSeries (Fin k) C)) :
    jacobianMixedAux_dX' j (jacobianMixedAux_phi x) =
      jacobianMixedAux_phi (jacobianMixedAux_dX j.succ x) := by
  have := jacobianMixedAux_twisted_ext jacobianMixedAux_phi
    ((jacobianMixedAux_dX' (C := C) (k := k) j).comp
      (jacobianMixedAux_phi (C := C) (k := k) (m := m)).toAddMonoidHom)
    ((jacobianMixedAux_phi (C := C) (k := k) (m := m)).toAddMonoidHom.comp
      (jacobianMixedAux_dX j.succ))
    (fun a b => by simp [jacobianMixedAux_dX'_mul])
    (fun a b => by simp [jacobianMixedAux_dX_mul])
    (fun a => by simp [jacobianMixedAux_phi_C, jacobianMixedAux_dX, jacobianMixedAux_dX'])
    (fun i => by
      refine Fin.cases ?_ (fun j' => ?_) i
      · simp [jacobianMixedAux_phi_X_zero, jacobianMixedAux_dX, jacobianMixedAux_dX',
          MvPolynomial.pderiv_X]
      · simp [jacobianMixedAux_phi_X_succ, jacobianMixedAux_dX, jacobianMixedAux_dX',
          MvPolynomial.pderiv_X, Pi.single_apply])
  exact DFunLike.congr_fun this x

end Weierstrass

section WeierstrassStep

variable {C : Type*} [CommRing C] {k m : ℕ}

theorem jacobianMixedAux_surj (G : PowerSeries (MvPowerSeries (Fin k) C))
    (hdiv : ∀ f : PowerSeries (MvPowerSeries (Fin k) C), ∃ (q : PowerSeries (MvPowerSeries (Fin k) C))
      (w : Polynomial (MvPowerSeries (Fin k) C)), f = G * q + (w : PowerSeries _))
    (s : MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C))) :
    ∃ (s' : MvPolynomial (Fin (m + 1)) (MvPowerSeries (Fin k) C))
      (q : MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C))),
      s = MvPolynomial.C G * q + jacobianMixedAux_phi s' := by
  induction s using MvPolynomial.induction_on with
  | C f =>
    obtain ⟨q, w, hw⟩ := hdiv f
    refine ⟨w.eval₂ MvPolynomial.C (MvPolynomial.X 0), MvPolynomial.C q, ?_⟩
    rw [Polynomial.hom_eval₂, jacobianMixedAux_phi_X_zero]
    have : jacobianMixedAux_phi.comp (MvPolynomial.C (σ := Fin (m + 1))) =
        (MvPolynomial.C (σ := Fin m)).comp (PowerSeries.C (R := MvPowerSeries (Fin k) C)) :=
      RingHom.ext fun a => jacobianMixedAux_phi_C a
    rw [this, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X_eq_coe, hw, map_add, map_mul]
  | add p q hp hq =>
    obtain ⟨p', a, ha⟩ := hp
    obtain ⟨q', b, hb⟩ := hq
    exact ⟨p' + q', a + b, by rw [ha, hb, map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨p', a, ha⟩ := hp
    refine ⟨p' * MvPolynomial.X j.succ, a * MvPolynomial.X j, ?_⟩
    rw [ha, map_mul, jacobianMixedAux_phi_X_succ]
    ring

end WeierstrassStep

section WeierstrassGood

variable {C : Type*} [CommRing C] {k m : ℕ}

theorem jacobianMixedAux_step [IsLocalRing (MvPowerSeries (Fin k) C)]
    [IsAdicComplete (maximalIdeal (MvPowerSeries (Fin k) C)) (MvPowerSeries (Fin k) C)]
    (r : Ideal (MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)))) [r.IsPrime]
    (G : PowerSeries (MvPowerSeries (Fin k) C)) (hG : MvPolynomial.C G ∈ r)
    (W : Polynomial (MvPowerSeries (Fin k) C)) (h : PowerSeries (MvPowerSeries (Fin k) C))
    (hWh : G.IsWeierstrassFactorization W h)
    (hgood : jacobianMixedAux_Good ((MvPolynomial.C).comp (MvPowerSeries.C (σ := Fin k) (R := C)))
      (r.comap (jacobianMixedAux_phi (C := C) (k := k) (m := m)))) :
    jacobianMixedAux_Good
      ((MvPolynomial.C).comp ((PowerSeries.C).comp (MvPowerSeries.C (σ := Fin k) (R := C)))) r := by
  classical
  obtain ⟨hh, g', d', hl', hc', hg', hspan', hdet'⟩ := hgood
  have hrep : ∀ i, d' i = ∑ l, (AddMonoidHom.mulLeft (d' i (MvPolynomial.C (MvPowerSeries.X l)))).comp
        (jacobianMixedAux_dT l) +
      ∑ j, (AddMonoidHom.mulLeft (d' i (MvPolynomial.X j))).comp (jacobianMixedAux_dX j) :=
    fun i => jacobianMixedAux_deriv_eq_sum (d' i) (hl' i) (fun c => hc' i c)
  let φ := jacobianMixedAux_phi (C := C) (k := k) (m := m)
  let D : Fin hh → MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) →+
      MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) := fun i =>
    ∑ l, (AddMonoidHom.mulLeft (φ (d' i (MvPolynomial.C (MvPowerSeries.X l))))).comp
        (jacobianMixedAux_dT' l) +
      (AddMonoidHom.mulLeft (φ (d' i (MvPolynomial.X 0)))).comp jacobianMixedAux_dX0' +
      ∑ j : Fin m, (AddMonoidHom.mulLeft (φ (d' i (MvPolynomial.X j.succ)))).comp
        (jacobianMixedAux_dX' j)
  have hDφ : ∀ i x, D i (φ x) = φ (d' i x) := by
    intro i x
    conv_rhs => rw [hrep i]
    simp only [D, AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddMonoidHom.coe_mulLeft, map_add, map_sum, map_mul, Fin.sum_univ_succ]
    simp only [φ, jacobianMixedAux_comm_dT, jacobianMixedAux_comm_dX0, jacobianMixedAux_comm_dX]
    ring
  have hdiv : ∀ f : PowerSeries (MvPowerSeries (Fin k) C), ∃ (q : PowerSeries (MvPowerSeries (Fin k) C))
      (w : Polynomial (MvPowerSeries (Fin k) C)), f = G * q + (w : PowerSeries _) := by
    intro f
    obtain ⟨q, w, H⟩ := PowerSeries.exists_isWeierstrassDivision f hWh.map_ne_zero
    exact ⟨q, w, H.eq_mul_add⟩
  have hW : φ (W.eval₂ MvPolynomial.C (MvPolynomial.X 0)) = MvPolynomial.C (W : PowerSeries _) := by
    rw [Polynomial.hom_eval₂, jacobianMixedAux_phi_X_zero]
    have : jacobianMixedAux_phi.comp (MvPolynomial.C (σ := Fin (m + 1))) =
        (MvPolynomial.C (σ := Fin m)).comp (PowerSeries.C (R := MvPowerSeries (Fin k) C)) :=
      RingHom.ext fun a => jacobianMixedAux_phi_C a
    rw [this, ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X_eq_coe]
  refine ⟨hh, fun j => φ (g' j), D, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b
    have hA := jacobianMixedAux_leibniz_sum Finset.univ
      (fun l => φ (d' i (MvPolynomial.C (MvPowerSeries.X l)))) (fun l => jacobianMixedAux_dT' l)
      (fun l => jacobianMixedAux_dT'_mul l) a b
    have hC := jacobianMixedAux_leibniz_sum Finset.univ
      (fun j => φ (d' i (MvPolynomial.X j.succ))) (fun j => jacobianMixedAux_dX' j)
      (fun j => jacobianMixedAux_dX'_mul j) a b
    simp only [D, AddMonoidHom.add_apply]
    rw [hA, hC]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
      jacobianMixedAux_dX0'_mul]
    ring
  · intro i c
    simp [D, jacobianMixedAux_dT', jacobianMixedAux_dX0', jacobianMixedAux_dX',
      jacobianMixedAux_liftMv_C, jacobianMixedAux_liftPS_C]
  · intro j
    exact Ideal.mem_comap.1 (hg' j)
  · let f := Localization.localRingHom (r.comap φ) r φ rfl
    have hf : ∀ y, f (algebraMap _ (Localization.AtPrime (r.comap φ)) y) =
        algebraMap _ (Localization.AtPrime r) (φ y) :=
      fun y => Localization.localRingHom_to_map _ _ _ rfl y
    have hmem : ∀ y ∈ r.comap φ, algebraMap _ (Localization.AtPrime r) (φ y) ∈
        Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime r) (φ (g' j))) := by
      intro y hy
      have h1 : algebraMap _ (Localization.AtPrime (r.comap φ)) y ∈ Ideal.span (Set.range fun j =>
          algebraMap _ (Localization.AtPrime (r.comap φ)) (g' j)) :=
        hspan' ▸ Ideal.mem_map_of_mem _ hy
      have h2 := Ideal.mem_map_of_mem f h1
      rw [Ideal.map_span, ← Set.range_comp, hf] at h2
      have hfun : (⇑f ∘ fun j => algebraMap _ (Localization.AtPrime (r.comap φ)) (g' j)) =
          fun j => algebraMap _ (Localization.AtPrime r) (φ (g' j)) := funext fun j => hf _
      rwa [hfun] at h2
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro s hs
      rw [Ideal.mem_comap]
      obtain ⟨s', q, hsq⟩ := jacobianMixedAux_surj G hdiv s
      have hs'r : φ s' ∈ r := by
        have : φ s' = s - MvPolynomial.C G * q := by rw [hsq]; ring
        rw [this]
        exact r.sub_mem hs (r.mul_mem_right _ hG)
      have hCG : (MvPolynomial.C G : MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C))) =
          φ (W.eval₂ MvPolynomial.C (MvPolynomial.X 0)) * MvPolynomial.C h := by
        rw [hW, ← map_mul, ← hWh.eq_mul]
      have hWr : φ (W.eval₂ MvPolynomial.C (MvPolynomial.X 0)) ∈ r := by
        have hu : IsUnit (MvPolynomial.C h : MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C))) :=
          hWh.isUnit.map _
        rw [hCG] at hG
        exact (Ideal.mul_unit_mem_iff_mem r hu).1 hG
      rw [hsq, map_add, map_mul, hCG, map_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (hmem _ (Ideal.mem_comap.2 hWr)))) (hmem _ (Ideal.mem_comap.2 hs'r))
    · rw [Ideal.span_le, Set.range_subset_iff]
      intro j
      exact Ideal.mem_map_of_mem _ (Ideal.mem_comap.1 (hg' j))
  · intro hd
    apply hdet'
    rw [Ideal.mem_comap, RingHom.map_det]
    convert hd using 2
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hDφ]
    rfl

end WeierstrassGood

section Main

theorem jacobianMixedAux_good_of_eq {C S : Type*} [CommRing C] [CommRing S] (ι : C →+* S)
    {r r' : Ideal S} [r.IsPrime] [r'.IsPrime] (h : r = r') (hg : jacobianMixedAux_Good ι r') :
    jacobianMixedAux_Good ι r := by
  subst h
  exact hg

variable {p : ℕ} [Fact p.Prime] {C : Type u} [CommRing C]

theorem jacobianMixedAux_charZero (hC : IsCohenRing p C) : CharZero C := by
  have hpr : p.Prime := Fact.out
  have := hC.isLocalRing
  have := hC.isDomain
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    ext c
    exact hC.mem_nonunits_iff c
  have hCp : CharP (ResidueField C) p := (CharP.charP_iff_prime_eq_zero hpr).2 (by
    rw [← map_natCast (residue C), residue_eq_zero_iff, hmax]
    exact Ideal.mem_span_singleton_self _)
  have hne : ∀ q : ℕ, q.Prime → (q : C) ≠ 0 := by
    intro q hq h0
    by_cases hqp : q = p
    · exact hC.natCast_ne_zero (hqp ▸ h0)
    · have h1 : residue C (q : C) = 0 := by rw [h0, map_zero]
      rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField C) p] at h1
      exact hqp ((Nat.prime_dvd_prime_iff_eq hpr hq).1 h1).symm
  rcases CharP.char_is_prime_or_zero C (ringChar C) with h | h
  · exact absurd (CharP.cast_eq_zero C (ringChar C)) (hne _ h)
  · have h' := ringChar.charP C
    rw [h] at h'
    exact CharP.charP_to_charZero C

theorem jacobianMixedAux_strip [IsLocalRing C] (hC : IsCohenRing p C) {k m : ℕ}
    (r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin k) C))) [r.IsPrime]
    (hr : (p : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C)) ∉ r)
    (t : MvPowerSeries (Fin k) C) (ht : MvPolynomial.C t ∈ r) (ht0 : t ≠ 0) :
    ∃ f : MvPowerSeries (Fin k) C, MvPolynomial.C f ∈ r ∧ MvPowerSeries.map (residue C) f ≠ 0 := by
  classical
  have := hC.isDomain
  have : IsDiscreteValuationRing C := hC.isDiscreteValuationRing
  have : IsDomain (MvPowerSeries (Fin k) C) := NoZeroDivisors.to_isDomain _
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    ext c
    exact hC.mem_nonunits_iff c
  set J : Ideal (MvPowerSeries (Fin k) C) := Ideal.span {MvPowerSeries.C (p : C)} with hJ
  have hJtop : J ≠ ⊤ := by
    rw [hJ, Ne, Ideal.span_singleton_eq_top]
    intro hu
    have := hu.map (MvPowerSeries.constantCoeff (σ := Fin k) (R := C))
    rw [MvPowerSeries.constantCoeff_C] at this
    exact (mem_maximalIdeal _).1 (hmax ▸ Ideal.mem_span_singleton_self _) this
  have hex : ∃ n, t ∉ J ^ n := by
    by_contra hall
    push Not at hall
    apply ht0
    have : t ∈ ⨅ n, J ^ n := Ideal.mem_iInf.2 hall
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain J hJtop] at this
  set N := Nat.find hex with hN
  have hN0 : N ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hN, h0, pow_zero] at this
    exact this (by rw [Ideal.one_eq_top]; exact Submodule.mem_top)
  have hmem : t ∈ J ^ (N - 1) := by
    by_contra h
    exact Nat.find_min hex (by omega) h
  rw [hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨f, hf⟩ := hmem
  refine ⟨f, ?_, ?_⟩
  · have hp' : ((p : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C)) ^ (N - 1)) ∉ r :=
      fun h => hr (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
    have : MvPolynomial.C t = (p : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C)) ^ (N - 1) *
        MvPolynomial.C f := by
      rw [← hf, map_mul, map_pow, map_natCast, map_natCast, mul_comm]
    rw [this] at ht
    exact ((‹r.IsPrime›).mem_or_mem ht).resolve_left hp'
  · intro h0
    have hker : f ∈ J := by
      rw [hJ, ← regularMixed_ker_map (p : C) hmax, RingHom.mem_ker]
      exact h0
    apply Nat.find_spec hex
    rw [← hN, ← hf, show N = N - 1 + 1 by omega, pow_succ, mul_comm]
    refine Ideal.mul_mem_mul hker ?_
    rw [hJ, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _

theorem jacobianMixedAux_main [IsLocalRing C] (hC : IsCohenRing p C) (k : ℕ) :
    ∀ (m : ℕ) (r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin k) C))) [r.IsPrime],
      (p : MvPolynomial (Fin m) (MvPowerSeries (Fin k) C)) ∉ r →
      jacobianMixedAux_Good ((MvPolynomial.C).comp (MvPowerSeries.C (σ := Fin k) (R := C))) r := by
  classical
  have := hC.isDomain
  have : IsDiscreteValuationRing C := hC.isDiscreteValuationRing
  have : CharZero C := jacobianMixedAux_charZero hC
  have hmax : maximalIdeal C = Ideal.span {(p : C)} := by
    ext c
    exact hC.mem_nonunits_iff c
  have : IsAdicComplete (maximalIdeal C) C := hmax ▸ hC.isAdicComplete
  have hfield : ∀ (k m : ℕ) (r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin k) C)))
      [r.IsPrime], (∀ t, MvPolynomial.C t ∈ r → t = 0) →
      jacobianMixedAux_Good ((MvPolynomial.C).comp (MvPowerSeries.C (σ := Fin k) (R := C))) r := by
    intro k m r _ h0
    have : IsDomain (MvPowerSeries (Fin k) C) := NoZeroDivisors.to_isDomain _
    have : CharZero (MvPowerSeries (Fin k) C) := ⟨fun a b hab => Nat.cast_injective
      (MvPowerSeries.C_injective (σ := Fin k) (R := C) (by rw [map_natCast, map_natCast]; exact hab))⟩
    obtain ⟨h, g, e, hg, hspan, hdet⟩ := jacobianMixedAux_field r h0
    exact ⟨h, g, fun i => (MvPolynomial.pderiv (e i)).toLinearMap.toAddMonoidHom,
      fun i a b => by simp [Derivation.leibniz, smul_eq_mul], fun i c => by simp, hg, hspan,
      by simpa using hdet⟩
  induction k with
  | zero =>
    intro m r _ hr
    by_cases h0 : ∀ t, MvPolynomial.C t ∈ r → t = 0
    · exact hfield 0 m r h0
    · push Not at h0
      obtain ⟨t, ht, ht0⟩ := h0
      obtain ⟨f, hf, hf0⟩ := jacobianMixedAux_strip hC r hr t ht ht0
      exfalso
      have hα : ∀ α : Fin 0 →₀ ℕ, α = 0 := fun α => by ext i; exact Fin.elim0 i
      have hres : residue C (MvPowerSeries.constantCoeff f) ≠ 0 := by
        intro h1
        apply hf0
        ext α
        rw [hα α, MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h1,
          map_zero]
      have hu : IsUnit f := by
        rw [MvPowerSeries.isUnit_iff_constantCoeff]
        exact (residue_ne_zero_iff_isUnit _).1 hres
      exact (‹r.IsPrime›).ne_top (Ideal.eq_top_of_isUnit_mem _ hf (hu.map _))
  | succ k ih =>
    intro m r _ hr
    by_cases h0 : ∀ t, MvPolynomial.C t ∈ r → t = 0
    · exact hfield (k + 1) m r h0
    · push Not at h0
      obtain ⟨t, ht, ht0⟩ := h0
      obtain ⟨f, hf, hf0⟩ := jacobianMixedAux_strip hC r hr t ht ht0
      have := regularMixed_isAdicComplete (V := C) k
      obtain ⟨e, W, hfac, hWh⟩ := regularMixed_exists_algEquiv_distinguished (V := C) (n := k) f hf0
      let E : MvPolynomial (Fin m) (MvPowerSeries (Fin (k + 1)) C) ≃+*
          MvPolynomial (Fin m) (PowerSeries (MvPowerSeries (Fin k) C)) :=
        MvPolynomial.mapEquiv (Fin m) e.toRingEquiv
      have hE : ∀ x, E (MvPolynomial.C x) = MvPolynomial.C (e x) := fun x => by
        simp [E, MvPolynomial.mapEquiv_apply]
      have hEc : ∀ c : C, E ((MvPolynomial.C.comp (MvPowerSeries.C (σ := Fin (k + 1)) (R := C))) c) =
          (MvPolynomial.C.comp ((PowerSeries.C).comp (MvPowerSeries.C (σ := Fin k) (R := C)))) c := by
        intro c
        rw [RingHom.comp_apply, hE, RingHom.comp_apply, RingHom.comp_apply]
        congr 1
        have := e.commutes c
        have h2 : e (MvPowerSeries.C c) = MvPowerSeries.C (MvPowerSeries.C c) := by
          simpa [MvPowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply] using this
        exact h2
      have hp'' : (p : MvPolynomial (Fin (m + 1)) (MvPowerSeries (Fin k) C)) ∉
          (r.comap E.symm.toRingHom).comap jacobianMixedAux_phi := by
        rw [Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast]
        exact hr
      have hgood := ih (m + 1) _ hp''
      have hG : MvPolynomial.C (e f) ∈ r.comap E.symm.toRingHom := by
        rw [Ideal.mem_comap]
        have : E.symm (MvPolynomial.C (e f)) = MvPolynomial.C f := by
          rw [RingEquiv.symm_apply_eq, hE]
        show E.symm (MvPolynomial.C (e f)) ∈ r
        rw [this]
        exact hf
      have hstep := jacobianMixedAux_step (r.comap E.symm.toRingHom) (e f) hG W hfac hWh hgood
      have htrans := jacobianMixedAux_good_comap _ _ E hEc _ hstep
      refine jacobianMixedAux_good_of_eq _ ?_ htrans
      ext x
      simp

end Main

section Final

variable {p : ℕ} [Fact p.Prime] {C : Type u} [CommRing C]

theorem jacobianMixedAux_exists (hC : IsCohenRing p C) (n m : ℕ)
    (r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))) [r.IsPrime]
    (hr : (p : MvPolynomial (Fin m) (MvPowerSeries (Fin n) C)) ∉ r) :
    ∃ (h : ℕ) (g : Fin h → MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))
      (d : Fin h → Derivation ℤ (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))
        (MvPolynomial (Fin m) (MvPowerSeries (Fin n) C))),
      r.height = h ∧ (∀ j, g j ∈ r) ∧
      r.map (algebraMap _ (Localization.AtPrime r)) =
        Ideal.span (Set.range fun j => algebraMap _ (Localization.AtPrime r) (g j)) ∧
      (Matrix.of fun i j => d i (g j)).det ∉ r := by
  classical
  let := hC.isLocalRing
  obtain ⟨h, g, d, hl, -, hg, hspan, hdet⟩ := jacobianMixedAux_main hC n m r hr
  have : IsRegularRing (MvPowerSeries (Fin n) C) := regularMixed_isRegularRing hC n
  have : IsRegularLocalRing (Localization.AtPrime r) := inferInstance
  refine ⟨h, g, fun i => Derivation.mk' (d i).toIntLinearMap fun a b => by
    simp only [smul_eq_mul]
    exact hl i a b, ?_, hg, hspan, hdet⟩
  set R := Localization.AtPrime r
  set x : Fin h → R := fun j => algebraMap _ R (g j) with hxdef
  have hx : ∀ j, x j ∈ maximalIdeal R := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R r (g j)).2 (hg j)
  have hind : ∀ a : Fin h → R, ∑ j, a j * x j ∈ maximalIdeal R ^ 2 → ∀ j, a j ∈ maximalIdeal R :=
    fun a ha => regularQuotient_independent_of_derivation r g hg d hl hdet a ha
  obtain ⟨-, hdim⟩ := regularQuotient_of_independent x hx hind
  have hI : Ideal.span (Set.range x) = maximalIdeal R := by
    rw [← hspan, Localization.AtPrime.map_eq_maximalIdeal]
  have hfield : ringKrullDim (R ⧸ Ideal.span (Set.range x)) = 0 := by
    rw [hI]
    let := Ideal.Quotient.field (maximalIdeal R)
    exact ringKrullDim_eq_zero_of_field _
  rw [hfield, zero_add, Fintype.card_fin, IsLocalization.AtPrime.ringKrullDim_eq_height r R] at hdim
  exact_mod_cast hdim.symm

end Final

end LargeCharacteristic.Mixed

end
