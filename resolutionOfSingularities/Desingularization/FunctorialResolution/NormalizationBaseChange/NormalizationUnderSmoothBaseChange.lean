import Mathlib
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.SmoothOverNormal.NormalityOfSmoothAlgebras
import Desingularization.StatementDefinitionsSupplement
open TensorProduct IsLocalRing

namespace Desingularization.FunctorialResolution.NormalizationBaseChange

universe u

theorem isIntegrallyClosed_of_localization_cover {R : Type*} [CommRing R] {ι : Type*} (M : ι → Submonoid R) (L : ι → Type*)
    [∀ i, CommRing (L i)] [∀ i, Algebra R (L i)] (hL : ∀ i, IsLocalization (M i) (L i))
    (hic : ∀ i, IsIntegrallyClosed (L i)) (hcov : ∀ m : Ideal R, m.IsMaximal → ∃ i, ∀ x ∈ M i, x ∉ m) :
    IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  have hloc : ∀ i, ∃ s ∈ M i, ∃ y : R,
      algebraMap R (FractionRing R) s * x = algebraMap R (FractionRing R) y := by
    intro i
    have := hL i
    obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
    have hle : nonZeroDivisors R ≤ (nonZeroDivisors (L i)).comap (algebraMap R (L i)) :=
      Submonoid.map_le_iff_le_comap.mp (IsLocalization.map_nonZeroDivisors_le (M i) (L i))
    let φ : FractionRing R →+* FractionRing (L i) :=
      IsLocalization.map (FractionRing (L i)) (algebraMap R (L i)) hle
    have hxi : IsIntegral (L i) (φ (IsLocalization.mk' (FractionRing R) a d)) :=
      IsIntegral.map_of_comp_eq (algebraMap R (L i)) φ
        (by ext r; exact (IsLocalization.map_eq (S := FractionRing R) (Q := FractionRing (L i)) hle r).symm) hx
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing (L i))).mp (hic i) hxi
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (M i) y
    rw [IsLocalization.map_mk', IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hy
    have hy2 := IsFractionRing.injective (L i) (FractionRing (L i)) hy
    have h3 : algebraMap R (L i) (b * d) = algebraMap R (L i) (a * t) := by
      rw [map_mul, map_mul, ← hy2, ← IsLocalization.mk'_spec (L i) b t]
      ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M i) (L i)).mp h3
    refine ⟨c * t, mul_mem c.2 t.2, c * b, ?_⟩
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
    exact congrArg _ (by linear_combination -hc)
  let I : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R (FractionRing R) x)
    (LinearMap.range (Algebra.linearMap R (FractionRing R)))
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨i, hi⟩ := hcov m hm
    obtain ⟨s, hs, y, hy⟩ := hloc i
    apply hi s hs
    apply hIm
    show _ ∈ LinearMap.range _
    exact ⟨y, by simp [LinearMap.toSpanSingleton_apply, Algebra.smul_def, hy]⟩
  have h1 : (1 : R) ∈ I := hI ▸ Submodule.mem_top
  obtain ⟨y, hy⟩ := h1
  exact ⟨y, by simpa using hy⟩

theorem mem_minimalPrimes_of_le_zeroDivisors {A : Type*} [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (P : Ideal A) [P.IsPrime] (hP : ∀ x ∈ P, x ∉ nonZeroDivisors A) : P ∈ minimalPrimes A := by
  have hsub : (P : Set A) ⊆ ⋃ q ∈ minimalPrimes A, (q : Set A) := by
    intro x hx
    have hx' : ∃ y, y * x = 0 ∧ y ≠ 0 := by
      by_contra h
      push Not at h
      exact hP x hx (mem_nonZeroDivisors_iff_right.mpr fun y hy => by_contra fun hy0 => hy0 (h y hy))
    obtain ⟨y, hyx, hy0⟩ := hx'
    have : ∃ q ∈ minimalPrimes A, y ∉ q := by
      by_contra h
      push Not at h
      apply hy0
      apply IsReduced.eq_zero
      rw [nilpotent_iff_mem_prime]
      intro J hJ
      obtain ⟨q, hq, hqJ⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := J) bot_le
      exact hqJ (h q hq)
    obtain ⟨q, hq, hyq⟩ := this
    have hqp : q.IsPrime := hq.1.1
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    refine ⟨q, hq, ?_⟩
    have : y * x ∈ q := by rw [hyx]; exact q.zero_mem
    exact (hqp.mem_or_mem this).resolve_left hyq
  obtain ⟨q, hq, hPq⟩ := (Ideal.subset_union_prime_finite (minimalPrimes.finite_of_isNoetherianRing A)
    (f := id) ⊥ ⊥ (fun i hi _ _ => hi.1.1)).mp hsub
  have : q ≤ P := hq.2 ⟨‹P.IsPrime›, bot_le⟩ hPq
  rw [le_antisymm hPq this]
  exact hq

theorem mem_minimalPrimes_fractionRing (A : Type*) [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (p : Ideal (FractionRing A)) [p.IsPrime] : p ∈ minimalPrimes (FractionRing A) := by
  have : IsNoetherianRing (FractionRing A) :=
    IsLocalization.isNoetherianRing (nonZeroDivisors A) _ inferInstance
  have : IsReduced (FractionRing A) :=
    isReduced_localizationPreserves (nonZeroDivisors A) (FractionRing A) inferInstance
  have hunit : ∀ x : FractionRing A, x ∈ nonZeroDivisors (FractionRing A) → IsUnit x := by
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) x
    have hs : IsUnit (algebraMap A (FractionRing A) s) := IsLocalization.map_units _ s
    have hax : algebraMap A (FractionRing A) a ∈ nonZeroDivisors (FractionRing A) := by
      rw [← IsLocalization.mk'_spec (FractionRing A) a s]
      exact mul_mem hx hs.mem_nonZeroDivisors
    have ha : a ∈ nonZeroDivisors A :=
      comap_nonZeroDivisors_le_of_injective (IsFractionRing.injective A (FractionRing A)) hax
    have hau : IsUnit (algebraMap A (FractionRing A) a) :=
      IsLocalization.map_units _ (⟨a, ha⟩ : nonZeroDivisors A)
    exact isUnit_of_mul_isUnit_left (y := algebraMap A (FractionRing A) s)
      (by rw [IsLocalization.mk'_spec]; exact hau)
  apply mem_minimalPrimes_of_le_zeroDivisors
  intro x hx hnzd
  exact ‹p.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem p hx (hunit x hnzd))

theorem isField_localization_fractionRing (A : Type*) [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (p : Ideal (FractionRing A)) [p.IsPrime] : IsField (Localization.AtPrime p) := by
  have : IsReduced (FractionRing A) :=
    isReduced_localizationPreserves (nonZeroDivisors A) (FractionRing A) inferInstance
  have := IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes p
    (mem_minimalPrimes_fractionRing A p) (Localization.AtPrime p)
  have : IsReduced (Localization.AtPrime p) :=
    isReduced_localizationPreserves p.primeCompl _ inferInstance
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]
  intro x hx
  rw [Ideal.mem_bot]
  apply IsReduced.eq_zero
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  have h1 : (⟨J, hJ⟩ : PrimeSpectrum (Localization.AtPrime p)) = ⟨maximalIdeal _, inferInstance⟩ :=
    Subsingleton.elim _ _
  have hJ' : J = maximalIdeal _ := congrArg PrimeSpectrum.asIdeal h1
  rw [hJ']
  exact hx

theorem exists_mul_self_mul_eq_fractionRing (A : Type*) [CommRing A] [IsNoetherianRing A] [IsReduced A]
    (z : FractionRing A) : ∃ w, z * z * w = z := by
  have : IsNoetherianRing (FractionRing A) :=
    IsLocalization.isNoetherianRing (nonZeroDivisors A) _ inferInstance
  have : IsReduced (FractionRing A) :=
    isReduced_localizationPreserves (nonZeroDivisors A) (FractionRing A) inferInstance
  have : Ring.KrullDimLE 0 (FractionRing A) := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI.ne_top
    have := hm.isPrime
    have hmin := mem_minimalPrimes_fractionRing A m
    rw [le_antisymm hIm (hmin.2 ⟨hI, bot_le⟩ hIm)]
    exact hm
  have : IsArtinianRing (FractionRing A) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd z (1 : FractionRing A)
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
  have h0 : z ^ n * (1 - z * y) = 0 := by linear_combination -hy
  have hnil : IsNilpotent (z * (1 - z * y)) :=
    ⟨n + 1, by rw [mul_pow, pow_succ, pow_succ]; linear_combination (z * (1 - z * y) ^ n) * h0⟩
  have h1 := IsReduced.eq_zero _ hnil
  exact ⟨y, by linear_combination -h1⟩

theorem isIntegral_of_mul_self_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {e : S}
    (he : e * e = e) : IsIntegral R e :=
  ⟨Polynomial.X ^ 2 - Polynomial.X,
    Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by norm_num)), by
    simp [sq, he]⟩

theorem isIntegrallyClosed_of_forall_isMaximal {R : Type*} [CommRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal], IsIntegrallyClosed (Localization.AtPrime m)) :
    IsIntegrallyClosed R :=
  isIntegrallyClosed_of_localization_cover (ι := {m : Ideal R // m.IsMaximal})
    (fun m => @Ideal.primeCompl R _ m.1 m.2.isPrime)
    (fun m => Localization (@Ideal.primeCompl R _ m.1 m.2.isPrime))
    (fun _ => inferInstance) (fun m => @h m.1 m.2)
    (fun m hm => ⟨⟨m, hm⟩, fun _ hx => hx⟩)

theorem isIntegrallyClosed_of_smooth_over_fractionRing (A T : Type u) [CommRing A] [IsNoetherianRing A] [IsReduced A]
    [CommRing T] [Algebra (FractionRing A) T] [Algebra.Smooth (FractionRing A) T] :
    IsIntegrallyClosed T := by
  have hK : ∀ (p : Ideal (FractionRing A)) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
    intro p _
    let := (isField_localization_fractionRing A p).toField
    exact ⟨inferInstance, inferInstance⟩
  exact isIntegrallyClosed_of_forall_isMaximal fun m _ =>
    (SmoothOverNormal.isNormal_localization_of_smooth hK m).2

theorem isIntegrallyClosed_of_integralClosure_range {B S T : Type*} [CommRing B] [CommRing S] [CommRing T] [Algebra B S] [Algebra B T]
    [IsIntegrallyClosed T] (ι : S →ₐ[B] T) (hinj : Function.Injective ι)
    (hcl : ∀ t : T, IsIntegral B t → t ∈ ι.range) (hrange : ∀ s : S, IsIntegral B (ι s))
    (hnzd : nonZeroDivisors S ≤ (nonZeroDivisors T).comap (ι : S →+* T)) : IsIntegrallyClosed S := by
  rw [isIntegrallyClosed_iff (FractionRing S)]
  intro x hx
  let φ : FractionRing S →+* FractionRing T :=
    IsLocalization.map (FractionRing T) (ι : S →+* T) hnzd
  have hφ : ∀ s : S, φ (algebraMap S _ s) = algebraMap T (FractionRing T) (ι s) :=
    fun s => IsLocalization.map_eq _ _
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) z
    rw [IsLocalization.map_mk'] at hz
    obtain ⟨m, hm⟩ := (IsLocalization.mk'_eq_zero_iff _ _).mp hz
    have h0 : ι a = 0 := (mem_nonZeroDivisors_iff_left.mp m.2) _ hm
    have ha : a = 0 := hinj (by rw [h0, map_zero])
    show IsLocalization.mk' (FractionRing S) a d = 0
    rw [ha, IsLocalization.mk'_zero]
  have hxT : IsIntegral T (φ x) :=
    IsIntegral.map_of_comp_eq (ι : S →+* T) φ (by ext s; exact (hφ s).symm) hx
  obtain ⟨t, ht⟩ := (isIntegrallyClosed_iff (FractionRing T)).mp ‹_› hxT
  have : Algebra.IsIntegral B S := ⟨fun s => (isIntegral_algHom_iff ι hinj).mp (hrange s)⟩
  have hxB : IsIntegral B x := isIntegral_trans (A := S) x hx
  let φ' : FractionRing S →ₐ[B] FractionRing T :=
    { φ with
      commutes' := fun b => by
        change φ _ = _
        rw [IsScalarTower.algebraMap_apply B S (FractionRing S), hφ, ι.commutes,
          ← IsScalarTower.algebraMap_apply B T (FractionRing T)] }
  have htB : IsIntegral B t := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom B T (FractionRing T))
      (IsFractionRing.injective T (FractionRing T))]
    change IsIntegral B (algebraMap T (FractionRing T) t)
    rw [ht]
    exact hxB.map φ'
  obtain ⟨s, hs⟩ := hcl t htB
  refine ⟨s, hφinj ?_⟩
  rw [hφ]
  rw [show (ι s : T) = t from hs, ht]

theorem isNormal_of_isLocalization_atPrime_integralClosure (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsReduced A] (P : Ideal (integralClosure A (FractionRing A))) [P.IsPrime] (L : Type*) [CommRing L]
    [Algebra (integralClosure A (FractionRing A)) L] [IsLocalization.AtPrime L P] :
    IsDomain L ∧ IsIntegrallyClosed L := by
  have : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L P
  have hvN := exists_mul_self_mul_eq_fractionRing A
  have hidem : ∀ e : (FractionRing A), e * e = e → e ∈ (integralClosure A (FractionRing A)) := fun e he => isIntegral_of_mul_self_eq he
  have h01 : ∀ e : (integralClosure A (FractionRing A)), e * e = e → algebraMap (integralClosure A (FractionRing A)) L e = 0 ∨ algebraMap (integralClosure A (FractionRing A)) L e = 1 := fun e he =>
    SmoothOverNormal.idempotent_eq_zero_or_one_of_isLocalRing
      (c := algebraMap (integralClosure A (FractionRing A)) L e) (by rw [← map_mul, he])
  have key : ∀ x : (integralClosure A (FractionRing A)), ∃ e : (integralClosure A (FractionRing A)), e * e = e ∧ x * e = x ∧ ∃ w : (FractionRing A), (e : (FractionRing A)) = x * w := by
    intro x
    obtain ⟨w, hw⟩ := hvN x
    refine ⟨⟨x * w, hidem _ (by linear_combination w * hw)⟩, Subtype.ext ?_, Subtype.ext ?_, w, rfl⟩
    · show (x : (FractionRing A)) * w * ((x : (FractionRing A)) * w) = (x : (FractionRing A)) * w
      linear_combination w * hw
    · show (x : (FractionRing A)) * ((x : (FractionRing A)) * w) = x
      linear_combination hw
  have hdom : IsDomain L := by
    have : NoZeroDivisors L := by
      constructor
      intro u v huv
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl u
      obtain ⟨⟨y, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl v
      rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at huv
      obtain ⟨c, hc⟩ := huv
      simp only [IsLocalization.mk'_eq_zero_iff]
      obtain ⟨e, hee, hxe, w, hw⟩ := key (c * x)
      rcases h01 e hee with h0 | h1
      · rw [← map_zero (algebraMap (integralClosure A (FractionRing A)) L), IsLocalization.eq_iff_exists P.primeCompl] at h0
        obtain ⟨c', hc'⟩ := h0
        rw [mul_zero] at hc'
        left
        refine ⟨c' * c, ?_⟩
        rw [Submonoid.coe_mul]
        linear_combination (-(c' : (integralClosure A (FractionRing A)))) * hxe + ((c : (integralClosure A (FractionRing A))) * x) * hc'
      · rw [← map_one (algebraMap (integralClosure A (FractionRing A)) L), IsLocalization.eq_iff_exists P.primeCompl] at h1
        obtain ⟨c', hc'⟩ := h1
        right
        refine ⟨c', ?_⟩
        have hcK : ((c : (integralClosure A (FractionRing A))) : (FractionRing A)) * ((x : (FractionRing A)) * y) = 0 := by
          have := congrArg Subtype.val hc
          simpa using this
        have hey : e * y = 0 := Subtype.ext (by
          show (e : (FractionRing A)) * y = 0
          rw [hw]
          push_cast
          linear_combination w * hcK)
        linear_combination (-y) * hc' + (c' : (integralClosure A (FractionRing A))) * hey
    exact NoZeroDivisors.to_isDomain L
  refine ⟨hdom, ?_⟩
  let f : (integralClosure A (FractionRing A)) →+* (FractionRing L) := algebraMap (integralClosure A (FractionRing A)) (FractionRing L)
  have hf : ∀ y : (integralClosure A (FractionRing A)), f y = algebraMap L (FractionRing L) (algebraMap (integralClosure A (FractionRing A)) L y) := fun y =>
    IsScalarTower.algebraMap_apply (integralClosure A (FractionRing A)) L (FractionRing L) y
  have hfs : ∀ s : (integralClosure A (FractionRing A)), s ∈ P.primeCompl → f s ≠ 0 := by
    intro s hs h
    rw [hf] at h
    have h2 := IsFractionRing.injective L (FractionRing L) (h.trans (map_zero _).symm)
    exact (IsLocalization.map_units L (⟨s, hs⟩ : P.primeCompl)).ne_zero h2
  have hfd : ∀ d : nonZeroDivisors A, f (algebraMap A (integralClosure A (FractionRing A)) d) ≠ 0 := by
    intro d h
    rw [hf] at h
    have h2 := IsFractionRing.injective L (FractionRing L) (h.trans (map_zero _).symm)
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl L _).mp h2
    have hcK : ((c : (integralClosure A (FractionRing A))) : (FractionRing A)) * algebraMap A (FractionRing A) d = 0 := by
      have := congrArg Subtype.val hc
      simpa using this
    rw [(IsLocalization.map_units (FractionRing A) d).mul_left_eq_zero] at hcK
    have hc0 : (c : (integralClosure A (FractionRing A))) = 0 := Subtype.ext hcK
    exact c.2 (hc0 ▸ P.zero_mem)
  let ψ : (FractionRing A) →+* (FractionRing L) := IsLocalization.lift (M := nonZeroDivisors A) (g := f.comp (algebraMap A (integralClosure A (FractionRing A))))
    (fun d => isUnit_iff_ne_zero.mpr (hfd d))
  have hψA : ∀ a : A, ψ (algebraMap A (FractionRing A) a) = f (algebraMap A (integralClosure A (FractionRing A)) a) := fun a =>
    IsLocalization.lift_eq _ a
  have hψ : ∀ y : (integralClosure A (FractionRing A)), ψ y = f y := by
    intro y
    obtain ⟨⟨a, d⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (y : (FractionRing A))
    have h1 : (y : (FractionRing A)) * algebraMap A (FractionRing A) d = algebraMap A (FractionRing A) a := by
      rw [← hy, IsLocalization.mk'_spec]
    have h1' : y * algebraMap A (integralClosure A (FractionRing A)) d = algebraMap A (integralClosure A (FractionRing A)) a := Subtype.ext (by simpa using h1)
    have h2 : ψ y * f (algebraMap A (integralClosure A (FractionRing A)) d) = f (algebraMap A (integralClosure A (FractionRing A)) a) := by
      have := congrArg ψ h1
      rwa [map_mul, hψA, hψA] at this
    have h3 : f y * f (algebraMap A (integralClosure A (FractionRing A)) d) = f (algebraMap A (integralClosure A (FractionRing A)) a) := by
      rw [← map_mul, h1']
    exact mul_right_cancel₀ (hfd d) (h2.trans h3.symm)
  have hinv : ∀ k : (FractionRing A), ψ k ≠ 0 → ∃ k' : (FractionRing A), ψ k' = (ψ k)⁻¹ := by
    intro k hk
    obtain ⟨w, hw⟩ := hvN k
    refine ⟨w, ?_⟩
    have h1 : ψ k * ψ k * ψ w = ψ k := by rw [← map_mul, ← map_mul, hw]
    have h2 : ψ k * ψ w = 1 := mul_left_cancel₀ hk (by rw [← mul_assoc, h1, mul_one])
    exact eq_inv_of_mul_eq_one_right h2
  have hL : ∀ l : L, ∃ k : (FractionRing A), ψ k = algebraMap L (FractionRing L) l := by
    intro l
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl l
    have hs0 : ψ (s : (integralClosure A (FractionRing A))) ≠ 0 := by rw [hψ]; exact hfs s s.2
    obtain ⟨k', hk'⟩ := hinv _ hs0
    refine ⟨(y : (FractionRing A)) * k', ?_⟩
    have hm : algebraMap L (FractionRing L) (IsLocalization.mk' L y s) * f s = f y := by
      rw [hf s, hf y, ← map_mul, IsLocalization.mk'_spec]
    rw [map_mul, hk', hψ, hψ, ← hm]
    field_simp [hfs s s.2]
  have hsurj : ∀ z : (FractionRing L), ∃ k : (FractionRing A), ψ k = z := by
    intro z
    obtain ⟨⟨l1, l2⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors L) z
    obtain ⟨k1, hk1⟩ := hL l1
    obtain ⟨k2, hk2⟩ := hL l2
    have h20 : ψ k2 ≠ 0 := by
      rw [hk2]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors l2.2
    obtain ⟨k2', hk2'⟩ := hinv _ h20
    refine ⟨k1 * k2', ?_⟩
    rw [map_mul, hk1, hk2', hk2]
    show _ = IsLocalization.mk' (FractionRing L) l1 l2
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv]
  rw [isIntegrallyClosed_iff (FractionRing L)]
  intro x hx
  obtain ⟨⟨s, hs⟩, hsx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P.primeCompl x hx
  obtain ⟨k, hk⟩ := hsurj x
  have hψt : ψ ((s : (FractionRing A)) * k) = f s * x := by rw [map_mul, hψ, hk]
  obtain ⟨q, hqm, hq⟩ := hsx
  have hcomp : ψ.comp (algebraMap (integralClosure A (FractionRing A)) (FractionRing A)) = f := by
    ext y
    exact hψ y
  have hψg : ψ (Polynomial.aeval ((s : (FractionRing A)) * k) q) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, hψt]
    rw [Submonoid.smul_def, Algebra.smul_def] at hq
    exact hq
  set g : (FractionRing A) := Polynomial.aeval ((s : (FractionRing A)) * k) q
  obtain ⟨w, hw⟩ := hvN g
  set ε : (FractionRing A) := 1 - g * w
  have hε : IsIdempotentElem ε := by
    show (1 - g * w) * (1 - g * w) = 1 - g * w
    linear_combination w * hw
  have hεg : ε * g = 0 := by
    show (1 - g * w) * g = 0
    linear_combination -hw
  have hψε : ψ ε = 1 := by
    show ψ (1 - g * w) = 1
    rw [map_sub, map_one, map_mul, hψg, zero_mul, sub_zero]
  have hεq : ∀ p : Polynomial (integralClosure A (FractionRing A)), ε * Polynomial.aeval (ε * ((s : (FractionRing A)) * k)) p =
      ε * Polynomial.aeval ((s : (FractionRing A)) * k) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, mul_pow]
      have := hε.pow_succ_eq n
      linear_combination (algebraMap (integralClosure A (FractionRing A)) (FractionRing A) a * ((s : (FractionRing A)) * k) ^ n) * this
  have hint : IsIntegral (integralClosure A (FractionRing A)) (ε * ((s : (FractionRing A)) * k)) := by
    refine ⟨Polynomial.X * q, Polynomial.monic_X.mul hqm, ?_⟩
    rw [← Polynomial.aeval_def, map_mul, Polynomial.aeval_X]
    calc ε * ((s : (FractionRing A)) * k) * Polynomial.aeval (ε * ((s : (FractionRing A)) * k)) q
        = ((s : (FractionRing A)) * k) * (ε * Polynomial.aeval (ε * ((s : (FractionRing A)) * k)) q) := by ring
      _ = ((s : (FractionRing A)) * k) * (ε * g) := by rw [hεq]
      _ = 0 := by rw [hεg, mul_zero]
  have htA : ε * ((s : (FractionRing A)) * k) ∈ (integralClosure A (FractionRing A)) := isIntegral_trans (A := (integralClosure A (FractionRing A))) _ hint
  have hfr : f ⟨_, htA⟩ = f s * x := by
    rw [← hψ]
    show ψ (ε * ((s : (FractionRing A)) * k)) = _
    rw [map_mul, hψε, one_mul, hψt]
  refine ⟨IsLocalization.mk' L (⟨_, htA⟩ : (integralClosure A (FractionRing A))) (⟨s, hs⟩ : P.primeCompl), ?_⟩
  have hm : algebraMap L (FractionRing L) (IsLocalization.mk' L (⟨_, htA⟩ : (integralClosure A (FractionRing A))) (⟨s, hs⟩ : P.primeCompl)) * f s =
      f ⟨_, htA⟩ := by
    rw [hf s, hf ⟨_, htA⟩, ← map_mul, IsLocalization.mk'_spec]
  apply mul_right_cancel₀ (hfs s hs)
  rw [hm, hfr, mul_comm]

theorem normalization_smooth_base_change : Desingularization.FunctorialResolution.Ingredients.NormalizationSmoothBaseChange := by
  intro A B _ _ _ _ _ _
  have : Algebra.Smooth (integralClosure A (FractionRing A))
      (integralClosure A (FractionRing A) ⊗[A] B) :=
    Algebra.Smooth.baseChange A B (integralClosure A (FractionRing A))
  have : IsIntegrallyClosed (integralClosure A (FractionRing A) ⊗[A] B) :=
    isIntegrallyClosed_of_forall_isMaximal fun m _ =>
      (SmoothOverNormal.isNormal_localization_of_smooth
        (fun P _ => isNormal_of_isLocalization_atPrime_integralClosure A P (Localization.AtPrime P)) m).2
  exact IsIntegrallyClosed.of_equiv (R := integralClosure A (FractionRing A) ⊗[A] B)
    (Algebra.TensorProduct.comm A (integralClosure A (FractionRing A)) B).toRingEquiv

end Desingularization.FunctorialResolution.NormalizationBaseChange
