import Desingularization.FunctorialResolution.ChainConstruction.NormalizedChartIso
import Desingularization.FunctorialResolution.ChainConstruction.LocalDescentRegularity
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSpans
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem mem_chartSubalgebra {mc : ℕ} (cc : Fin mc → A) (b : A) {a : A} (ha : a ∈ Ideal.span (Set.range cc)) :
    algebraMap A K a * Ring.inverse (algebraMap A K b) ∈ centerChart (K := K) cc b := by
  show _ ∈ (integralClosure _ K)
  have hD : algebraMap A K a * Ring.inverse (algebraMap A K b) ∈
      Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K b)) '' Set.range (algebraMap A K ∘ cc)) := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin (Or.inr ⟨algebraMap A K (cc i), ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)) hx
  rw [mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := ↥(Algebra.adjoin A (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K b)) '' Set.range (algebraMap A K ∘ cc)))) (A := K) (x := ⟨_, hD⟩)

theorem exists_pow_mul_mem_span (R : Subalgebra A K) {x : K} (hx : x ∈ R) (hu : IsUnit x) (G : Set K) {y : K}
    (hy : y ∈ Submodule.span (adjoinInverse R x) G) : ∃ n : ℕ, x ^ n * y ∈ Submodule.span R G := by
  unfold adjoinInverse at hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact ⟨0, by simpa using Submodule.subset_span hy⟩
  | zero => exact ⟨0, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨n₁, hn₁⟩ := h₁
    obtain ⟨n₂, hn₂⟩ := h₂
    refine ⟨n₁ + n₂, ?_⟩
    have e : x ^ (n₁ + n₂) * (y₁ + y₂) = x ^ n₂ * (x ^ n₁ * y₁) + x ^ n₁ * (x ^ n₂ * y₂) := by ring
    rw [e]
    refine add_mem ?_ ?_
    · have := Submodule.smul_mem _ (⟨x ^ n₂, pow_mem hx n₂⟩ : R) hn₁
      simpa [Subalgebra.smul_def] using this
    · have := Submodule.smul_mem _ (⟨x ^ n₁, pow_mem hx n₁⟩ : R) hn₂
      simpa [Subalgebra.smul_def] using this
  | smul s y _ h =>
    obtain ⟨n, hn⟩ := h
    obtain ⟨b, hb, m, hbm⟩ := SubalgebraLocalization.exists_eq_mul_inverse_pow R hx hu s.2
    refine ⟨m + n, ?_⟩
    have hinv := SubalgebraLocalization.pow_mul_inverse_pow (t := x) hu m
    have e : x ^ (m + n) * (s • y) = b * (x ^ n * y) := by
      rw [Subalgebra.smul_def, hbm]
      calc x ^ (m + n) * (b * Ring.inverse x ^ m * y) = b * (x ^ m * Ring.inverse x ^ m) * (x ^ n * y) := by ring
        _ = b * (x ^ n * y) := by rw [hinv, mul_one]
    rw [e]
    have := Submodule.smul_mem _ (⟨b, hb⟩ : R) hn
    simpa [Subalgebra.smul_def] using this

theorem adjoin_div_rescale (L : Subalgebra A K) (G : Set K) {j u : K} (hu : IsUnit u) (huL : u ∈ L)
    (hinvL : Ring.inverse u ∈ L) :
    Algebra.adjoin A ((L : Set K) ∪ (fun n => n * Ring.inverse j) '' G) =
      Algebra.adjoin A ((L : Set K) ∪ (fun n => n * Ring.inverse (u * j)) '' G) := by
  have hinv : ∀ n : K, n * Ring.inverse (u * j) = n * Ring.inverse j * Ring.inverse u := by
    intro n
    rw [Ring.mul_inverse_rev' (Commute.all u j), mul_assoc]
  have hcan : Ring.inverse u * u = 1 := Ring.inverse_mul_cancel u hu
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_)
    rintro _ ⟨n, hn, rfl⟩
    show n * Ring.inverse j ∈ _
    have e : n * Ring.inverse j = n * Ring.inverse (u * j) * u := by
      rw [hinv, mul_assoc, hcan, mul_one]
    rw [e]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩)) (Algebra.subset_adjoin (Or.inl huL))
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_)
    rintro _ ⟨n, hn, rfl⟩
    show n * Ring.inverse (u * j) ∈ _
    rw [hinv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩)) (Algebra.subset_adjoin (Or.inl hinvL))

theorem exists_prime_localization_equiv (R : Subalgebra A K) {t : K} (ht : t ∈ R) (hu : IsUnit t)
    (Pp : Ideal (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t}))) [hPp : Pp.IsPrime] :
    ∃ (𝔓 : Ideal R) (_ : 𝔓.IsPrime),
      (∀ z : R, (⟨z, SubalgebraLocalization.le_adjoin_inverse R z.2⟩ : Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) ∈ Pp → z ∈ 𝔓) ∧
      Nonempty (Localization.AtPrime 𝔓 ≃+* Localization.AtPrime Pp) := by
  letI : Algebra R (Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})) :=
    (Subalgebra.inclusion (SubalgebraLocalization.le_adjoin_inverse R)).toAlgebra
  haveI hloc := SubalgebraLocalization.isLocalization_adjoin_inverse R ht hu
  haveI := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers (⟨t, ht⟩ : R))
    (Localization.AtPrime Pp) Pp
  refine ⟨Pp.comap (algebraMap R _), inferInstance, fun z hz => hz, ?_⟩
  exact ⟨(IsLocalization.algEquiv (Pp.comap (algebraMap R _)).primeCompl
    (Localization.AtPrime (Pp.comap (algebraMap R _))) (Localization.AtPrime Pp)).toRingEquiv⟩

theorem atPrime_ringEquiv {R R' : Type u} [CommRing R] [CommRing R'] (e : R ≃+* R') (P' : Ideal R') [P'.IsPrime] :
    Nonempty (Localization.AtPrime (P'.comap e) ≃+* Localization.AtPrime P') := by
  refine ⟨IsLocalization.ringEquivOfRingEquiv (M := (P'.comap e).primeCompl) (T := P'.primeCompl)
    (Localization.AtPrime (P'.comap e)) (Localization.AtPrime P') e ?_⟩
  ext y
  simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
    SetLike.mem_coe, Ideal.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨e.symm y, by simpa using hy, by simp⟩

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

private theorem exists_chart_equiv_of_integrallyClosed (Xg : Subalgebra A K)
    (hXg : ∀ z : K, IsIntegral Xg z → z ∈ Xg) (J0 : Set K) (hJ0 : J0 ⊆ Xg)
    (hJ0s : (Submodule.span Xg J0 : Set K) ⊆ J0) {N0 : Type u} [CommRing N0] (φ : N0 ≃+* Xg)
    (y₀ : N0) (j' : K) (hy₀ : ((φ y₀ : Xg) : K) = j') (hj'u : IsUnit j') :
    ∃ Ψ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart
        (Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0}) y₀ ≃+*
        _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A)
          (Xg : Set K) J0 j',
      ∀ z : N0, ((Ψ (algebraMap N0 _ z) : _) : K) = ((φ z : Xg) : K) := by
  classical
  subst hy₀
  let f : N0 →+* K := (algebraMap Xg K).comp (φ : N0 →+* Xg)
  let lam : Localization.Away y₀ →+* K := IsLocalization.Away.lift y₀ (g := f) hj'u
  have hlam : ∀ z, lam (algebraMap N0 _ z) = ((φ z : Xg) : K) := fun z =>
    IsLocalization.Away.lift_eq y₀ hj'u z
  have hlaminv : lam (IsLocalization.Away.invSelf y₀) = Ring.inverse ((φ y₀ : Xg) : K) := by
    have h1 := congrArg lam (IsLocalization.Away.mul_invSelf (S := Localization.Away y₀) y₀)
    rw [map_mul, hlam, map_one] at h1
    calc lam (IsLocalization.Away.invSelf y₀)
        = (Ring.inverse ((φ y₀ : Xg) : K) * ((φ y₀ : Xg) : K)) * lam (IsLocalization.Away.invSelf y₀) := by
          rw [Ring.inverse_mul_cancel _ hj'u, one_mul]
      _ = Ring.inverse ((φ y₀ : Xg) : K) := by rw [mul_assoc, h1, mul_one]
  have hlaminj : Function.Injective lam := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (Submonoid.powers y₀) a
    have h2 := congrArg lam hrs
    rw [map_mul, ha, zero_mul, hlam] at h2
    have hr : r = 0 := φ.injective (Subtype.ext (by simpa using h2.symm))
    have hu := IsLocalization.map_units (Localization.Away y₀) s
    rw [hr, map_zero] at hrs
    exact hu.mul_left_eq_zero.1 hrs
  have hIJ : ∀ a ∈ Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0}, ((φ a : Xg) : K) ∈ J0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => simpa using hJ0s (Submodule.zero_mem (Submodule.span Xg J0))
    | add y₁ y₂ _ _ h₁ h₂ =>
      rw [map_add, Subalgebra.coe_add]
      exact hJ0s (add_mem (Submodule.subset_span h₁) (Submodule.subset_span h₂))
    | smul r y _ h =>
      rw [smul_eq_mul, map_mul, Subalgebra.coe_mul]
      have := Submodule.smul_mem (Submodule.span Xg J0) (φ r) (Submodule.subset_span h)
      rw [Subalgebra.smul_def] at this
      exact hJ0s this
  let B' : Subalgebra A K :=
    Algebra.adjoin A ((Xg : Set K) ∪ (fun n => n * Ring.inverse ((φ y₀ : Xg) : K)) '' J0)
  let D := blowupChart (Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0}) y₀
  have himg : ∀ d : D, lam (d : Localization.Away y₀) ∈ B' := by
    rintro ⟨d, hd⟩
    have hd' : d ∈ Algebra.adjoin N0 {x | ∃ a ∈ Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0},
        x = algebraMap N0 (Localization.Away y₀) a * IsLocalization.Away.invSelf y₀} := hd
    show lam d ∈ B'
    clear hd
    induction hd' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [map_mul, hlam, hlaminv]
      exact Algebra.subset_adjoin (Or.inr ⟨_, hIJ a ha, rfl⟩)
    | algebraMap r =>
      rw [hlam]
      exact Algebra.subset_adjoin (Or.inl (φ r).2)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hsurjD : ∀ z ∈ B', ∃ d : D, lam (d : Localization.Away y₀) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with hz | ⟨n, hn, rfl⟩
      · refine ⟨algebraMap N0 D (φ.symm ⟨z, hz⟩), ?_⟩
        show lam (algebraMap N0 _ (φ.symm ⟨z, hz⟩)) = z
        rw [hlam, RingEquiv.apply_symm_apply]
      · have ha : φ.symm ⟨n, hJ0 hn⟩ ∈ Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0} :=
          Ideal.subset_span (by simpa using hn)
        refine ⟨⟨algebraMap N0 _ (φ.symm ⟨n, hJ0 hn⟩) * IsLocalization.Away.invSelf y₀,
          Algebra.subset_adjoin ⟨_, ha, rfl⟩⟩, ?_⟩
        show lam (algebraMap N0 _ (φ.symm ⟨n, hJ0 hn⟩) * IsLocalization.Away.invSelf y₀) = _
        rw [map_mul, hlam, hlaminv, RingEquiv.apply_symm_apply]
    | algebraMap r =>
      have hr : algebraMap A K r ∈ Xg := Xg.algebraMap_mem r
      refine ⟨algebraMap N0 D (φ.symm ⟨_, hr⟩), ?_⟩
      show lam (algebraMap N0 _ (φ.symm ⟨_, hr⟩)) = _
      rw [hlam, RingEquiv.apply_symm_apply]
    | add x y _ _ hx hy =>
      obtain ⟨d₁, hd₁⟩ := hx
      obtain ⟨d₂, hd₂⟩ := hy
      exact ⟨d₁ + d₂, by rw [Subalgebra.coe_add, map_add, hd₁, hd₂]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨d₁, hd₁⟩ := hx
      obtain ⟨d₂, hd₂⟩ := hy
      exact ⟨d₁ * d₂, by rw [Subalgebra.coe_mul, map_mul, hd₁, hd₂]⟩
  let θ : D →+* B' := (lam.comp (algebraMap D (Localization.Away y₀))).codRestrict B' (fun d => himg d)
  have hθ : ∀ d, ((θ d : B') : K) = lam (d : Localization.Away y₀) := fun d => rfl
  have hθbij : Function.Bijective θ := by
    refine ⟨fun a b h => Subtype.ext (hlaminj ?_), fun b => ?_⟩
    · have := congrArg (fun w : B' => (w : K)) h
      simpa only [hθ] using this
    · obtain ⟨d, hd⟩ := hsurjD b b.2
      exact ⟨d, Subtype.ext (by rw [hθ, hd])⟩
  let θe : D ≃+* B' := RingEquiv.ofBijective θ hθbij
  have hfwd : ∀ w : Localization.Away y₀, IsIntegral D w → IsIntegral B' (lam w) := fun w hw =>
    IsIntegral.map_of_comp_eq θ lam (RingHom.ext fun d => rfl) hw
  have hcomp : (lam.comp (algebraMap D (Localization.Away y₀))).comp (θe.symm : B' →+* D) = algebraMap B' K := by
    ext b
    show lam ((θe.symm b : D) : Localization.Away y₀) = (b : K)
    rw [← hθ]
    exact congrArg Subtype.val (θe.apply_symm_apply b)
  have hbwd : ∀ w : Localization.Away y₀, IsIntegral B' (lam w) → IsIntegral D w := by
    intro w hw
    obtain ⟨p, hpm, hp⟩ := hw
    refine ⟨p.map (θe.symm : B' →+* D), hpm.map _, hlaminj ?_⟩
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero, hcomp]
    exact hp
  have hj'Xg : ((φ y₀ : Xg) : K) ∈ Xg := (φ y₀).2
  have hXgcl : (integralClosure Xg K).restrictScalars A = Xg := by
    ext z
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact ⟨hXg z, fun h => isIntegral_algebraMap (R := Xg) (A := K) (x := ⟨z, h⟩)⟩
  have hLcl := SubalgebraLocalization.adjoin_inverse_integralClosure Xg hj'Xg hj'u
  rw [hXgcl] at hLcl
  have hBL : B' ≤ Algebra.adjoin A ((Xg : Set K) ∪ {Ring.inverse ((φ y₀ : Xg) : K)}) := by
    refine Algebra.adjoin_le (Set.union_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) ?_)
    rintro _ ⟨n, hn, rfl⟩
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hJ0 hn))) (Algebra.subset_adjoin (Or.inr rfl))
  have hCL : ∀ z : K, IsIntegral B' z →
      z ∈ Algebra.adjoin A ((Xg : Set K) ∪ {Ring.inverse ((φ y₀ : Xg) : K)}) := by
    intro z hz
    have h' := IsIntegral.map_of_comp_eq (Subalgebra.inclusion hBL).toRingHom (RingHom.id K)
      (RingHom.ext fun b => rfl) hz
    rw [hLcl, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact h'
  have hNBmem : ∀ w : Localization.Away y₀, w ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupChart
      (Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0}) y₀ ↔ IsIntegral D w := fun w => Iff.rfl
  have hCmem : ∀ z : K, z ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra
      (A := A) (Xg : Set K) J0 ((φ y₀ : Xg) : K) ↔ IsIntegral B' z := fun z => Iff.rfl
  let Ψ₀ : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart
      (Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0}) y₀ →+*
      _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A)
        (Xg : Set K) J0 ((φ y₀ : Xg) : K) :=
    (lam.comp (algebraMap _ (Localization.Away y₀))).codRestrict _
      (fun w => (hCmem _).2 (hfwd _ ((hNBmem _).1 w.2)))
  have hΨ₀bij : Function.Bijective Ψ₀ := by
    refine ⟨fun a b h => Subtype.ext (hlaminj (congrArg Subtype.val h)), fun z => ?_⟩
    obtain ⟨b, hb, n, hbn⟩ :=
      SubalgebraLocalization.exists_eq_mul_inverse_pow Xg hj'Xg hj'u (hCL _ ((hCmem _).1 z.2))
    have hw : lam (algebraMap N0 _ (φ.symm ⟨b, hb⟩) * IsLocalization.Away.invSelf y₀ ^ n) = z := by
      rw [map_mul, map_pow, hlam, hlaminv, RingEquiv.apply_symm_apply, hbn]
    refine ⟨⟨_, (hNBmem _).2 (hbwd _ (by rw [hw]; exact (hCmem _).1 z.2))⟩, Subtype.ext ?_⟩
    exact hw
  exact ⟨RingEquiv.ofBijective Ψ₀ hΨ₀bij, fun z => hlam z⟩

theorem isRegularLocalRing_of_normalized_chart_data (IS : Ideal A) (Xg : Subalgebra A K) (hXg : ∀ z : K, IsIntegral Xg z → z ∈ Xg) (J0 : Set K)
    (hJ0 : J0 ⊆ Xg) (hJ0s : (Submodule.span Xg J0 : Set K) ⊆ J0) {N0 : Type u} [CommRing N0] (φ : N0 ≃+* Xg)
    (t₀ : N0) (tK : K) (hφt : ((φ t₀ : Xg) : K) = tK)
    (hA : NormalizedBlowupRegularOver (Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0}) t₀)
    (htIS : ∀ M : Subalgebra A K, Xg ≤ M → ∀ 𝔓 : Ideal M, IS.map (algebraMap A M) ≤ 𝔓 → ∃ h : tK ∈ M, ⟨tK, h⟩ ∈ 𝔓)
    (x : K) (hx : x ∈ Xg) (hxnz : x ∈ nonZeroDivisors K) (j : K) (hj : j ∈ Submodule.span (adjoinInverse Xg x) J0)
    (hjnz : j ∈ nonZeroDivisors K) (Pp : Ideal (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (adjoinInverse Xg x : Set K) J0 j)) [hPp : Pp.IsPrime]
    (hIS : IS.map (algebraMap A _) ≤ Pp) : IsRegularLocalRing (Localization.AtPrime Pp) := by
  have hxu : IsUnit x := SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hxnz
  have hju : IsUnit j := SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hjnz
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_span Xg hx hxu J0 hj
  have hj'J0 : x ^ n * j ∈ J0 := hJ0s hn
  have hj'Xg : x ^ n * j ∈ Xg := hJ0 hj'J0
  have hj'u : IsUnit (x ^ n * j) := (hxu.pow n).mul hju
  have hXgC : Xg ≤ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra
      (A := A) (Xg : Set K) J0 (x ^ n * j) :=
    le_normalizedBlowupSubalgebra Xg J0 (x ^ n * j)
  have hLdef : adjoinInverse Xg x = Algebra.adjoin A ((Xg : Set K) ∪ {Ring.inverse x}) := rfl
  have hxL : x ∈ adjoinInverse Xg x := by
    rw [hLdef]; exact SubalgebraLocalization.le_adjoin_inverse Xg hx
  have hinvL : Ring.inverse (x ^ n) ∈ adjoinInverse Xg x := by
    rw [← Ring.inverse_pow, hLdef]
    exact pow_mem (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _)) :
      Ring.inverse x ∈ Algebra.adjoin A ((Xg : Set K) ∪ {Ring.inverse x})) n
  have heq : _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A)
      (adjoinInverse Xg x : Set K) J0 j =
      Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra
        (A := A) (Xg : Set K) J0 (x ^ n * j) : Set K) ∪ {Ring.inverse x}) := by
    have key : ∀ S₁ S₂ : Subalgebra A K, S₁ = S₂ →
        (integralClosure S₁ K).restrictScalars A = (integralClosure S₂ K).restrictScalars A := by
      rintro _ _ rfl; rfl
    have h1 := adjoin_div_rescale (adjoinInverse Xg x) J0 (j := j) (hxu.pow n) (pow_mem hxL n) hinvL
    rw [hLdef] at h1
    unfold _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra
    rw [hLdef]
    exact (key _ _ h1).trans (SubalgebraLocalization.adjoin_inverse_normalizedBlowup Xg J0 (x ^ n * j) hx hxu).symm
  refine regular_transport_of_eq heq IS ?_ Pp hIS
  intro Pp' hPp' hIS'
  have hxC := hXgC hx
  obtain ⟨𝔓, h𝔓, hsub, ⟨e⟩⟩ := exists_prime_localization_equiv _ hxC hxu Pp'
  obtain ⟨htM, htP⟩ := htIS _ (hXgC.trans (SubalgebraLocalization.le_adjoin_inverse _)) Pp' hIS'
  have htC : tK ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra
      (A := A) (Xg : Set K) J0 (x ^ n * j) := hXgC (by rw [← hφt]; exact (φ t₀).2)
  have ht𝔓 : (⟨tK, htC⟩ : _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra
      (A := A) (Xg : Set K) J0 (x ^ n * j)) ∈ 𝔓 := hsub _ htP
  haveI := h𝔓
  obtain ⟨Ψ, hΨ⟩ := exists_chart_equiv_of_integrallyClosed Xg hXg J0 hJ0 hJ0s φ
    (φ.symm ⟨x ^ n * j, hj'Xg⟩) (x ^ n * j) (by simp) hj'u
  have hy₀I : φ.symm ⟨x ^ n * j, hj'Xg⟩ ∈ Ideal.span {y : N0 | ((φ y : Xg) : K) ∈ J0} :=
    Ideal.subset_span (by simpa using hj'J0)
  have ht₀ : Ψ (algebraMap N0 _ t₀) ∈ 𝔓 := by
    have : Ψ (algebraMap N0 _ t₀) = ⟨tK, htC⟩ := Subtype.ext (by rw [hΨ, hφt])
    rw [this]; exact ht𝔓
  have hreg := hA _ hy₀I ⟨𝔓.comap Ψ, inferInstance⟩ ht₀
  obtain ⟨e2⟩ := atPrime_ringEquiv Ψ 𝔓
  haveI : IsRegularLocalRing (Localization.AtPrime (𝔓.comap Ψ)) := hreg
  haveI : IsRegularLocalRing (Localization.AtPrime 𝔓) := IsRegularLocalRing.of_ringEquiv e2
  exact IsRegularLocalRing.of_ringEquiv e

end

theorem regular_chart_of_iso_of_descent (hI : NormalizedChartIsoFractions.{u}) (hD : RegularChartAtParameter.{u}) : RegularNormalizedChart.{u} := by
  unfold RegularNormalizedChart
  intro k _ _ _ p _ _ A K _ _ _ _ _ hfin hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRees hDim
    hArcs hJet mc cc hspan hccnz c c' hc hc' hc𝔠 hc'IS hnz ρ hemb g hg hgnz x hx hxnz j hj hjnz Pp _ hIS
  obtain ⟨φ, hφ⟩ := hI k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet
    mc cc hspan hccnz c c' hc hc' hc𝔠 hc'IS hnz ρ hemb g hg hgnz
  have hcc'u : IsUnit (algebraMap A K (c * c')) := IsLocalization.map_units K (⟨c * c', hnz⟩ : nonZeroDivisors A)
  rw [map_mul] at hcc'u
  have hcu : IsUnit (algebraMap A K c) := isUnit_of_mul_isUnit_left hcc'u
  have hc'u : IsUnit (algebraMap A K c') := isUnit_of_mul_isUnit_right hcc'u
  have hle : 𝔠 * IS ≤ 𝔠 := Ideal.mul_le.2 fun r hr s _ => 𝔠.mul_mem_right s hr
  have hratio : ∀ a : A, algebraMap A K (a * c') * Ring.inverse (algebraMap A K (c * c')) =
      algebraMap A K a * Ring.inverse (algebraMap A K c) := by
    intro a
    rw [map_mul, map_mul, Ring.mul_inverse_rev' (Commute.all _ _)]
    calc algebraMap A K a * algebraMap A K c' * (Ring.inverse (algebraMap A K c') * Ring.inverse (algebraMap A K c))
        = algebraMap A K a * Ring.inverse (algebraMap A K c) *
          (algebraMap A K c' * Ring.inverse (algebraMap A K c')) := by ring
      _ = algebraMap A K a * Ring.inverse (algebraMap A K c) := by rw [Ring.mul_inverse_cancel _ hc'u, mul_one]
  have hXgmem : ∀ a ∈ 𝔠, algebraMap A K a * Ring.inverse (algebraMap A K c) ∈
      normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
    intro a ha
    rw [← hratio]
    exact le_normalizedBlowupSubalgebra (centerChart (K := K) cc (c * c')) _ _
      (mem_chartSubalgebra cc (c * c') (by rw [hspan]; exact Ideal.mul_mem_mul ha hc'IS))
  have htXg := hXgmem c' (hle hc'IS)
  have hXg : ∀ z : K, IsIntegral (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) z →
      z ∈ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
    intro z hz
    unfold normalizedChartSubalgebra _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra at hz ⊢
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_trans (A := integralClosure _ K) z hz
  have htIS : ∀ M : Subalgebra A K, normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g ≤ M →
      ∀ 𝔓 : Ideal M, IS.map (algebraMap A M) ≤ 𝔓 →
        ∃ h : algebraMap A K c' * Ring.inverse (algebraMap A K c) ∈ M,
          (⟨_, h⟩ : M) ∈ 𝔓 := by
    intro M hM 𝔓 h𝔓
    have key : ∀ z ∈ 𝔠 * IS, ∃ h : algebraMap A K z * Ring.inverse (algebraMap A K c) ∈ M, (⟨_, h⟩ : M) ∈ 𝔓 := by
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        have h1 : algebraMap A K a * Ring.inverse (algebraMap A K c) ∈ M := hM (hXgmem a ha)
        have e1 : algebraMap A K (a * b) * Ring.inverse (algebraMap A K c) =
            algebraMap A K b * (algebraMap A K a * Ring.inverse (algebraMap A K c)) := by
          rw [map_mul]; ring
        have hprod : algebraMap A K (a * b) * Ring.inverse (algebraMap A K c) ∈ M := by
          rw [e1]; exact Subalgebra.mul_mem _ (M.algebraMap_mem b) h1
        refine ⟨hprod, ?_⟩
        have : (⟨_, hprod⟩ : M) = algebraMap A M b * ⟨_, h1⟩ := Subtype.ext e1
        rw [this]
        exact 𝔓.mul_mem_right _ (h𝔓 (Ideal.mem_map_of_mem _ hb))
      · rintro x y ⟨h₁, p₁⟩ ⟨h₂, p₂⟩
        have hsum : algebraMap A K (x + y) * Ring.inverse (algebraMap A K c) ∈ M := by
          rw [map_add, add_mul]; exact add_mem h₁ h₂
        refine ⟨hsum, ?_⟩
        have : (⟨_, hsum⟩ : M) = ⟨_, h₁⟩ + ⟨_, h₂⟩ := Subtype.ext (show algebraMap A K (x + y) * Ring.inverse (algebraMap A K c) =
          algebraMap A K x * Ring.inverse (algebraMap A K c) + algebraMap A K y * Ring.inverse (algebraMap A K c) by
            rw [map_add, add_mul])
        rw [this]
        exact add_mem p₁ p₂
    exact key c' hc'IS
  have hA := hD k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hRees hDim hArcs hJet
    mc cc hspan hccnz c c' hc hc' hc𝔠 hc'IS hnz ρ hemb g hg hgnz (φ.symm ⟨_, htXg⟩)
    (by rw [← hφ, RingEquiv.apply_symm_apply])
  simp only [← hφ] at hA
  exact isRegularLocalRing_of_normalized_chart_data IS _ hXg (valuationBoundedSet S Ach J d _)
    (fun z hz => ((mem_valuationBoundedSet_iff S Ach J d _ z).1 hz).1)
    (span_valuationBoundedSet_subset S Ach J d _ _ subset_rfl) φ (φ.symm ⟨_, htXg⟩) _
    (by rw [RingEquiv.apply_symm_apply]) hA htIS x hx hxnz j hj hjnz Pp hIS

end

end Desingularization.FunctorialResolution.ChainConstruction
