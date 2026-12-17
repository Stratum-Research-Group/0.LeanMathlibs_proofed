import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Mixed.RegularMixed

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section PolyCompletionSeries

variable {S : Type*} [CommRing S]

private def polyCompletionJ (I : Ideal S) (k n : ℕ) : Ideal (MvPowerSeries (Fin k) S) where
  carrier := {f | ∀ b, MvPowerSeries.coeff b f ∈ I ^ (n - b.degree)}
  add_mem' := fun {f g} hf hg b => by rw [map_add]; exact add_mem (hf b) (hg b)
  zero_mem' := fun b => by rw [map_zero]; exact zero_mem _
  smul_mem' := fun c f hf b => by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => ?_
    have hd : p.1.degree + p.2.degree = b.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (hf p.2))

private theorem polyCompletionJ_mul (I : Ideal S) (k m n : ℕ) :
    polyCompletionJ I k m * polyCompletionJ I k n ≤ polyCompletionJ I k (m + n) := by
  classical
  rw [Ideal.mul_le]
  intro f hf g hg b
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  have hd : p.1.degree + p.2.degree = b.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  have h1 := Ideal.mul_mem_mul (hf p.1) (hg p.2)
  rw [← pow_add] at h1
  exact Ideal.pow_le_pow_right (by omega) h1

private theorem polyCompletion_mem_maximalIdeal_iff [IsLocalRing S] {k : ℕ} (f : MvPowerSeries (Fin k) S) :
    f ∈ maximalIdeal (MvPowerSeries (Fin k) S) ↔ MvPowerSeries.constantCoeff f ∈ maximalIdeal S := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, ← mem_nonunits_iff,
    ← mem_maximalIdeal]

private theorem polyCompletion_maximalIdeal_pow_le [IsLocalRing S] (k n : ℕ) :
    maximalIdeal (MvPowerSeries (Fin k) S) ^ n ≤ polyCompletionJ (maximalIdeal S) k n := by
  induction n with
  | zero => intro f _ b; simp
  | succ n ih =>
    rw [pow_succ]
    have hJ1 : maximalIdeal (MvPowerSeries (Fin k) S) ≤ polyCompletionJ (maximalIdeal S) k 1 := by
      intro f hf b
      by_cases hb : b = 0
      · subst hb
        rw [map_zero, Nat.sub_zero, pow_one, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact (polyCompletion_mem_maximalIdeal_iff f).mp hf
      · have h1 : 1 - b.degree = 0 := by
          have := mt (Finsupp.degree_eq_zero_iff b).mp hb
          omega
        rw [h1, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
    exact le_trans (Ideal.mul_mono ih hJ1) (polyCompletionJ_mul _ k n 1)

private def polyCompletionPeel {k : ℕ} (i : Fin k) (f : MvPowerSeries (Fin k) S) : MvPowerSeries (Fin k) S :=
  fun d => if ∀ j < i, d j = 0 then MvPowerSeries.coeff (d + Finsupp.single i 1) f else 0

private theorem polyCompletionPeel_coeff {k : ℕ} (i : Fin k) (f : MvPowerSeries (Fin k) S)
    (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (polyCompletionPeel i f) =
      if ∀ j < i, d j = 0 then MvPowerSeries.coeff (d + Finsupp.single i 1) f else 0 := rfl

private theorem polyCompletion_eq_C_add_sum {k : ℕ} (f : MvPowerSeries (Fin k) S) :
    f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
      ∑ i, MvPowerSeries.X i * polyCompletionPeel i f := by
  classical
  ext d
  rw [map_add, map_sum, MvPowerSeries.coeff_C]
  simp_rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul, polyCompletionPeel_coeff]
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      Finset.sum_eq_zero fun i _ => if_neg (by simp), add_zero]
  · rw [if_neg hd, zero_add]
    have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
    set i₀ := d.support.min' hne with hi₀
    have hi₀d : d i₀ ≠ 0 := Finsupp.mem_support_iff.mp (d.support.min'_mem hne)
    have hlt : ∀ j < i₀, d j = 0 := fun j hj => by
      by_contra h
      exact absurd (d.support.min'_le j (Finsupp.mem_support_iff.mpr h)) (not_le.mpr hj)
    rw [Finset.sum_eq_single i₀]
    · have hle : Finsupp.single i₀ 1 ≤ d := by
        rw [Finsupp.single_le_iff]; omega
      rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
      intro j hj
      rw [Finsupp.tsub_apply, hlt j hj, zero_tsub]
    · intro i _ hi
      split_ifs with h1 h2
      · exfalso
        have hdi : d i ≠ 0 := by
          rw [Finsupp.single_le_iff] at h1; omega
        have hlt' : i₀ < i :=
          lt_of_le_of_ne (d.support.min'_le i (Finsupp.mem_support_iff.mpr hdi)) (Ne.symm hi)
        have := h2 i₀ hlt'
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hi] at this
        exact hi₀d (by simpa using this)
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ i₀) h

private theorem polyCompletionJ_le_pow [IsLocalRing S] (k n : ℕ) :
    polyCompletionJ (maximalIdeal S) k n ≤ maximalIdeal (MvPowerSeries (Fin k) S) ^ n := by
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    have hmap : Ideal.map (MvPowerSeries.C (σ := Fin k)) (maximalIdeal S) ≤
        maximalIdeal (MvPowerSeries (Fin k) S) := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, polyCompletion_mem_maximalIdeal_iff, MvPowerSeries.constantCoeff_C]
      exact hc
    have hC : MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈
        maximalIdeal (MvPowerSeries (Fin k) S) ^ (n + 1) := by
      have h0 : MvPowerSeries.coeff 0 f ∈ maximalIdeal S ^ (n + 1 - (0 : Fin k →₀ ℕ).degree) := hf 0
      rw [map_zero, Nat.sub_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
      refine Ideal.pow_right_mono hmap _ ?_
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ h0
    rw [polyCompletion_eq_C_add_sum f]
    refine add_mem hC (Ideal.sum_mem _ fun i _ => ?_)
    rw [pow_succ']
    refine Ideal.mul_mem_mul ?_ (ih ?_)
    · rw [polyCompletion_mem_maximalIdeal_iff, MvPowerSeries.constantCoeff_X]
      exact zero_mem _
    · intro d
      rw [polyCompletionPeel_coeff]
      split_ifs
      · have h2 : MvPowerSeries.coeff (d + Finsupp.single i 1) f ∈
            maximalIdeal S ^ (n + 1 - (d + Finsupp.single i 1).degree) := hf _
        rwa [map_add, Finsupp.degree_single, show n + 1 - (d.degree + 1) = n - d.degree by omega] at h2
      · exact zero_mem _

end PolyCompletionSeries

section PolyCompletionMain

private def polyCompletionLow (k n : ℕ) : Finset (Fin k →₀ ℕ) :=
  Finset.univ.image fun v : Fin k → Fin n => Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)

private theorem polyCompletion_mem_low {k n : ℕ} (b : Fin k →₀ ℕ) (hb : b.degree < n) :
    b ∈ polyCompletionLow k n := by
  refine Finset.mem_image.mpr ⟨fun i => ⟨b i, lt_of_le_of_lt (Finsupp.le_degree i b) hb⟩,
    Finset.mem_univ _, ?_⟩
  ext i
  simp

private theorem polyCompletion_loc_mem_pow {R : Type*} [CommRing R] (q : Ideal R) [q.IsPrime] (j : ℕ)
    (c : R) (h : algebraMap R (Localization.AtPrime q) c ∈ maximalIdeal (Localization.AtPrime q) ^ j) :
    ∃ t ∉ q, t * c ∈ q ^ j := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at h
  obtain ⟨⟨x, s⟩, hxs⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).mp h
  rw [← map_mul] at hxs
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists q.primeCompl (Localization.AtPrime q)).mp hxs
  refine ⟨u * s, q.primeCompl.mul_mem u.2 s.2, ?_⟩
  have e : (↑u * ↑s) * c = ↑u * (x : R) := by rw [← hu]; ring
  rw [e]
  exact Ideal.mul_mem_left _ _ x.2

private theorem polyCompletion_monomial_mem {A : Type*} [CommRing A] {k : ℕ} (𝔭 : Ideal A) (n : ℕ)
    (b : Fin k →₀ ℕ) {c : A} (hc : c ∈ 𝔭 ^ (n - b.degree)) :
    MvPolynomial.monomial b c ∈ (Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin k) A) 𝔭 ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin k → MvPolynomial (Fin k) A))) ^ n := by
  set P := Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin k) A) 𝔭 ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin k → MvPolynomial (Fin k) A)) with hP
  have h1 : MvPolynomial.C c ∈ P ^ (n - b.degree) := by
    refine Ideal.pow_right_mono le_sup_left _ ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hc
  have h2 : (b.prod fun i e => (MvPolynomial.X i : MvPolynomial (Fin k) A) ^ e) ∈ P ^ b.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self i))) _
  rw [MvPolynomial.monomial_eq]
  refine Ideal.pow_le_pow_right (show n ≤ n - b.degree + b.degree by omega) ?_
  rw [pow_add]
  exact Ideal.mul_mem_mul h1 h2

theorem genericLogInv1PolyCompletion_exists {A : Type u} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    {a : ℕ} {C : Type u} [CommRing C] [IsLocalRing C] (ψ : Localization.AtPrime 𝔭 →+* C)
    (hψ : LocalInvariant.IsLocalCompletion ψ)
    [(Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime]
    [IsLocalRing (MvPowerSeries (Fin a) C)] :
    ∃ θ : Localization.AtPrime (Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) →+* MvPowerSeries (Fin a) C,
      LocalInvariant.IsLocalCompletion θ ∧
      ∀ f : MvPolynomial (Fin a) A, θ (algebraMap _ _ f) =
        (MvPolynomial.map (ψ.comp (algebraMap A (Localization.AtPrime 𝔭))) f : MvPolynomial (Fin a) C) := by
  classical
  set P := Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) 𝔭 ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A)) with hPdef
  let φ : A →+* C := ψ.comp (algebraMap A (Localization.AtPrime 𝔭))
  let θ₀ : MvPolynomial (Fin a) A →+* MvPowerSeries (Fin a) C :=
    (MvPolynomial.coeToMvPowerSeries.ringHom).comp (MvPolynomial.map φ)
  have hθ₀ : ∀ f, θ₀ f = ((MvPolynomial.map φ f : MvPolynomial (Fin a) C) : MvPowerSeries (Fin a) C) :=
    fun f => rfl
  have hcoeff : ∀ b f, MvPowerSeries.coeff b (θ₀ f) = φ (MvPolynomial.coeff b f) := fun b f => by
    rw [hθ₀, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  have hcc : ∀ f : MvPolynomial (Fin a) A, MvPolynomial.constantCoeff f = MvPolynomial.coeff 0 f :=
    MvPolynomial.constantCoeff_eq
  have hle : P ≤ Ideal.comap MvPolynomial.constantCoeff 𝔭 := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, Ideal.mem_comap, MvPolynomial.constantCoeff_C]
      exact hc
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, MvPolynomial.constantCoeff_X]
      exact zero_mem _
  have hPcc : ∀ f ∈ P, MvPolynomial.constantCoeff f ∈ 𝔭 := fun f hf => hle hf
  have hPof : ∀ f : MvPolynomial (Fin a) A, MvPolynomial.constantCoeff f ∈ 𝔭 → f ∈ P := by
    intro f hf
    have e : f = MvPolynomial.C (MvPolynomial.constantCoeff f) +
        (f - MvPolynomial.C (MvPolynomial.constantCoeff f)) := by ring
    rw [e]
    refine add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)) (Ideal.mem_sup_right ?_)
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl,
        ← hcc, sub_self] at hm
      exact hm rfl
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    exact ⟨i, Set.mem_univ _, by simpa using hi⟩
  have hlamunit : ∀ c : A, c ∉ 𝔭 → IsUnit (algebraMap A (Localization.AtPrime 𝔭) c) := fun c hc =>
    IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨c, hc⟩ : 𝔭.primeCompl)
  have hunit : ∀ s : P.primeCompl, IsUnit (θ₀ s) := fun s => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff,
      ← hcc]
    exact (hlamunit _ fun h => s.2 (hPof _ h)).map ψ
  let θ : Localization.AtPrime P →+* MvPowerSeries (Fin a) C := IsLocalization.lift (M := P.primeCompl) hunit
  have hθ : ∀ f, θ (algebraMap (MvPolynomial (Fin a) A) (Localization.AtPrime P) f) = θ₀ f := fun f => IsLocalization.lift_eq _ _
  have hcomp : θ.comp (algebraMap (MvPolynomial (Fin a) A) (Localization.AtPrime P)) = θ₀ := IsLocalization.lift_comp _
  have hψpow : ∀ j (x : Localization.AtPrime 𝔭), ψ x ∈ maximalIdeal C ^ j ↔
      x ∈ maximalIdeal (Localization.AtPrime 𝔭) ^ j := fun j x => by
    rw [← Ideal.mem_comap, hψ.comap_pow]
  have hθ₀P : P.map θ₀ ≤ maximalIdeal (MvPowerSeries (Fin a) C) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, polyCompletion_mem_maximalIdeal_iff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hcoeff]
    have hm : algebraMap A (Localization.AtPrime 𝔭) (MvPolynomial.coeff 0 f) ∈
        maximalIdeal (Localization.AtPrime 𝔭) ^ 1 := by
      rw [pow_one, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (by rw [← hcc]; exact hPcc f hf)
    have h := (hψpow 1 _).mpr hm
    rw [pow_one] at h
    exact h
  have hθmax : (maximalIdeal (Localization.AtPrime P)).map θ ≤ maximalIdeal (MvPowerSeries (Fin a) C) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp]
    exact hθ₀P
  have hcomap : ∀ n, (maximalIdeal (MvPowerSeries (Fin a) C) ^ n).comap θ =
      maximalIdeal (Localization.AtPrime P) ^ n := by
    intro n
    ext z
    rw [Ideal.mem_comap]
    constructor
    · intro hz
      obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
      have e1 : θ₀ f = θ₀ s * θ (IsLocalization.mk' (Localization.AtPrime P) f s) :=
        (IsLocalization.lift_mk'_spec _ _ _ _).mp rfl
      have hf : θ₀ f ∈ maximalIdeal (MvPowerSeries (Fin a) C) ^ n := by
        rw [e1]; exact Ideal.mul_mem_left _ _ hz
      have hcf : ∀ b, ∃ t ∉ 𝔭, t * MvPolynomial.coeff b f ∈ 𝔭 ^ (n - b.degree) := fun b => by
        have h1 : MvPowerSeries.coeff b (θ₀ f) ∈ maximalIdeal C ^ (n - b.degree) :=
          polyCompletion_maximalIdeal_pow_le a n hf b
        rw [hcoeff] at h1
        exact polyCompletion_loc_mem_pow 𝔭 _ _ ((hψpow _ _).mp h1)
      choose t ht htc using hcf
      let T : A := ∏ b ∈ f.support, t b
      have hT : T ∉ 𝔭 := by
        intro hT
        obtain ⟨b, -, hb⟩ := Ideal.IsPrime.prod_mem_iff.mp hT
        exact ht b hb
      have hCT : MvPolynomial.C T ∈ P.primeCompl := fun h => hT (by simpa using hPcc _ h)
      have hTf : MvPolynomial.C T * f ∈ P ^ n := by
        rw [MvPolynomial.as_sum f, Finset.mul_sum]
        refine Ideal.sum_mem _ fun b hb => ?_
        rw [MvPolynomial.C_mul_monomial]
        have hd : T * MvPolynomial.coeff b f ∈ 𝔭 ^ (n - b.degree) := by
          rw [show T = t b * ∏ b' ∈ f.support.erase b, t b' from (Finset.mul_prod_erase _ _ hb).symm,
            mul_comm (t b), mul_assoc]
          exact Ideal.mul_mem_left _ _ (htc b)
        exact polyCompletion_monomial_mem 𝔭 n b hd
      have h2 : algebraMap (MvPolynomial (Fin a) A) (Localization.AtPrime P) (MvPolynomial.C T * f) ∈
          maximalIdeal (Localization.AtPrime P) ^ n := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hTf
      have e2 : algebraMap (MvPolynomial (Fin a) A) (Localization.AtPrime P) (MvPolynomial.C T * f) =
          algebraMap (MvPolynomial (Fin a) A) (Localization.AtPrime P) (MvPolynomial.C T) *
            (algebraMap (MvPolynomial (Fin a) A) (Localization.AtPrime P) (s : MvPolynomial (Fin a) A) *
              IsLocalization.mk' (Localization.AtPrime P) f s) := by
        rw [map_mul, IsLocalization.mk'_spec']
      rw [e2] at h2
      exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (Localization.AtPrime P) s)).mp
        ((Ideal.unit_mul_mem_iff_mem _
          (IsLocalization.map_units (Localization.AtPrime P) (⟨_, hCT⟩ : P.primeCompl))).mp h2)
    · intro hz
      have h := Ideal.mem_map_of_mem θ hz
      rw [Ideal.map_pow] at h
      exact Ideal.pow_right_mono hθmax n h
  have hsurj : ∀ n, Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal (MvPowerSeries (Fin a) C) ^ n)).comp θ) := by
    intro n w
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hc : ∀ b, ∃ c : Localization.AtPrime 𝔭, ψ c - MvPowerSeries.coeff b g ∈ maximalIdeal C ^ n :=
      fun b => by
        obtain ⟨c, hc⟩ := hψ.surjective_mod_pow n (Ideal.Quotient.mk _ (MvPowerSeries.coeff b g))
        exact ⟨c, Ideal.Quotient.eq.mp hc⟩
    choose c hc using hc
    have hxs : ∀ b, ∃ q : A × 𝔭.primeCompl,
        IsLocalization.mk' (Localization.AtPrime 𝔭) q.1 q.2 = c b := fun b =>
      IsLocalization.mk'_surjective 𝔭.primeCompl (c b)
    choose xs hxs using hxs
    have hCs : ∀ b, MvPolynomial.C ((xs b).2 : A) ∈ P.primeCompl := fun b h =>
      (xs b).2.2 (by simpa using hPcc _ h)
    let z : Localization.AtPrime P := ∑ b ∈ polyCompletionLow a n,
      IsLocalization.mk' _ (MvPolynomial.monomial b (xs b).1) (⟨_, hCs b⟩ : P.primeCompl)
    have hterm : ∀ b, θ (IsLocalization.mk' (Localization.AtPrime P) (MvPolynomial.monomial b (xs b).1)
        (⟨_, hCs b⟩ : P.primeCompl)) = MvPowerSeries.monomial b (ψ (c b)) := fun b => by
      rw [IsLocalization.lift_mk'_spec]
      ext d
      simp only [hθ₀, MvPolynomial.map_monomial, MvPolynomial.map_C, MvPolynomial.coe_monomial,
        MvPolynomial.coe_C, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
      split_ifs
      · rw [← hxs b]
        show ψ (algebraMap A (Localization.AtPrime 𝔭) (xs b).1) =
          ψ (algebraMap A (Localization.AtPrime 𝔭) ((xs b).2 : A)) *
            ψ (IsLocalization.mk' (Localization.AtPrime 𝔭) (xs b).1 (xs b).2)
        rw [← map_mul, IsLocalization.mk'_spec']
      · rw [mul_zero]
    refine ⟨z, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq]
    refine polyCompletionJ_le_pow a n ?_
    intro b
    simp only [z, map_sum, hterm, map_sub, MvPowerSeries.coeff_monomial]
    rw [Finset.sum_ite_eq]
    by_cases hb : b.degree < n
    · rw [if_pos (polyCompletion_mem_low b hb)]
      exact Ideal.pow_le_pow_right (Nat.sub_le _ _) (hc b)
    · rw [show n - b.degree = 0 by omega, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  have : IsAdicComplete (maximalIdeal C) C := hψ.isAdicComplete
  exact ⟨θ, ⟨regularMixed_isAdicComplete a, hcomap, hsurj⟩, fun f => (hθ f).trans (hθ₀ f)⟩

end PolyCompletionMain

end LargeCharacteristic.Mixed

end
