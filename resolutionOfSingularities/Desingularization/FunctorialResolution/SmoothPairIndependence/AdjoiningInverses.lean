import Mathlib
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution Polynomial TensorProduct
open scoped nonZeroDivisors

noncomputable section

section

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]

theorem isIntegral_of_subset {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R L] [Algebra R' L]
    (S : Subalgebra R L) (T : Subalgebra R' L) (h : ∀ x ∈ S, x ∈ T) {y : L} (hy : IsIntegral S y) :
    IsIntegral T y := by
  let f : S →+* T :=
    { toFun := fun x => ⟨x, h x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact hy.map_of_comp_eq f (RingHom.id L) (RingHom.ext fun _ => rfl)

theorem adjoin_le_normalizedBlowup (X G : Set L) (g : L) :
    Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G) ≤ integralClosureOfBlowupAlgebra X G g := by
  intro x hx
  unfold integralClosureOfBlowupAlgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) (x := ⟨x, hx⟩)

theorem exists_pow_mul_mem_of_mem_adjoin_inv (C : Subalgebra A L) {u w : L} (hu : u ∈ C) (huw : u * w = 1) :
    ∀ y ∈ Algebra.adjoin A ((C : Set L) ∪ {w}), ∃ N : ℕ, u ^ N * y ∈ C := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, by simpa [huw] using C.one_mem⟩
  | algebraMap r => exact ⟨0, by simpa using C.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have e : u ^ (m + n) * (x + y) = u ^ n * (u ^ m * x) + u ^ m * (u ^ n * y) := by ring
    rw [e]
    exact C.add_mem (C.mul_mem (C.pow_mem hu n) hm) (C.mul_mem (C.pow_mem hu m) hn)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have e : u ^ (m + n) * (x * y) = (u ^ m * x) * (u ^ n * y) := by ring
    rw [e]
    exact C.mul_mem hm hn

theorem mem_adjoin_inv_iff (C : Subalgebra A L) {u w : L} (hu : u ∈ C) (huw : u * w = 1) (y : L) :
    y ∈ Algebra.adjoin A ((C : Set L) ∪ {w}) ↔ ∃ c ∈ C, ∃ n : ℕ, y = c * w ^ n := by
  constructor
  · intro hy
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_adjoin_inv C hu huw y hy
    refine ⟨_, hN, N, ?_⟩
    calc y = y * (u * w) ^ N := by rw [huw, one_pow, mul_one]
      _ = u ^ N * y * w ^ N := by ring
  · rintro ⟨c, hc, n, rfl⟩
    have hw : w ∈ Algebra.adjoin A ((C : Set L) ∪ {w}) := Algebra.subset_adjoin (Or.inr rfl)
    have hc' : c ∈ Algebra.adjoin A ((C : Set L) ∪ {w}) := Algebra.subset_adjoin (Or.inl hc)
    exact mul_mem hc' (pow_mem hw n)

theorem mem_adjoin_inv_of_isIntegral (C : Subalgebra A L) {u w : L} (hC : ∀ y, IsIntegral C y → y ∈ C) (hu : u ∈ C)
    (huw : u * w = 1) (y : L) (hy : IsIntegral (Algebra.adjoin A ((C : Set L) ∪ {w})) y) :
    y ∈ Algebra.adjoin A ((C : Set L) ∪ {w}) := by
  set D := Algebra.adjoin A ((C : Set L) ∪ {w}) with hD
  have hCD : C ≤ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hwD : w ∈ D := Algebra.subset_adjoin (Or.inr rfl)
  letI : Algebra C D := (Subalgebra.inclusion hCD).toRingHom.toAlgebra
  haveI : IsScalarTower C D L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization (Submonoid.powers (⟨u, hu⟩ : C)) D := by
    refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      have h1 : IsUnit (algebraMap C D ⟨u, hu⟩) :=
        ⟨⟨_, ⟨w, hwD⟩, Subtype.ext huw, Subtype.ext (by rw [mul_comm]; exact huw)⟩, rfl⟩
      simpa only [map_pow] using h1.pow k
    · rintro ⟨z, hz⟩
      obtain ⟨c, hc, n, rfl⟩ := (mem_adjoin_inv_iff C hu huw z).1 hz
      refine ⟨(⟨c, hc⟩, ⟨⟨u, hu⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show c * w ^ n * u ^ n = c
      rw [mul_assoc, ← mul_pow, mul_comm w u, huw, one_pow, mul_one]
    · intro x y h
      have hxy : x = y := Subtype.ext (congrArg (fun z : D => (z : L)) h)
      exact ⟨1, by rw [hxy]⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨u, hu⟩ : C)) y hy
  have hk' : IsIntegral C (u ^ k * y) := by
    convert hk using 1
  have hmem : u ^ k * y ∈ C := hC _ hk'
  refine (mem_adjoin_inv_iff C hu huw y).2 ⟨_, hmem, k, ?_⟩
  calc y = y * (u * w) ^ k := by rw [huw, one_pow, mul_one]
    _ = u ^ k * y * w ^ k := by ring

end

section

theorem tensor_exists_clear_denominator {A B L : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing L] [Algebra A L]
    [IsLocalization (nonZeroDivisors A) L] (t : B ⊗[A] L) :
    ∃ s ∈ nonZeroDivisors A, ∃ b : B, ((1 : B) ⊗ₜ[A] algebraMap A L s) * t = b ⊗ₜ[A] (1 : L) := by
  have key : ∀ (c : A) (b : B), ((1 : B) ⊗ₜ[A] algebraMap A L c) * (b ⊗ₜ[A] (1 : L)) =
      (c • b) ⊗ₜ[A] (1 : L) := by
    intro c b
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, one_mem _, 0, by simp⟩
  | tmul b l =>
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) l
    refine ⟨(s : A), s.2, a • b, ?_⟩
    simp only at hs
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm, hs, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    obtain ⟨s, hs, b, hb⟩ := hx
    obtain ⟨s', hs', b', hb'⟩ := hy
    refine ⟨s * s', mul_mem hs hs', s' • b + s • b', ?_⟩
    have e : (1 : B) ⊗ₜ[A] algebraMap A L (s * s') =
        ((1 : B) ⊗ₜ[A] algebraMap A L s') * ((1 : B) ⊗ₜ[A] algebraMap A L s) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul, mul_comm (algebraMap A L s)]
    have e2 : ((1 : B) ⊗ₜ[A] algebraMap A L (s * s')) * (x + y) =
        ((1 : B) ⊗ₜ[A] algebraMap A L s') * ((1 : B) ⊗ₜ[A] algebraMap A L s * x) +
          ((1 : B) ⊗ₜ[A] algebraMap A L s) * ((1 : B) ⊗ₜ[A] algebraMap A L s' * y) := by
      rw [e]; ring
    rw [e2, hb, hb', key, key, TensorProduct.add_tmul]

theorem injective_tensor_localization {A B L KB : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing L]
    [Algebra A L] [IsLocalization (nonZeroDivisors A) L] [CommRing KB] (f : B →+* KB) (hf : Function.Injective f)
    (ψ : B ⊗[A] L →+* KB) (hψ : ∀ b, ψ (b ⊗ₜ[A] (1 : L)) = f b) : Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨s, hs, b, hb⟩ := tensor_exists_clear_denominator (B := B) (L := L) t
  have h1 : f b = 0 := by rw [← hψ, ← hb, map_mul, ht, mul_zero]
  have hb0 : b = 0 := hf (by rw [h1, map_zero])
  have hu : IsUnit ((1 : B) ⊗ₜ[A] algebraMap A L s) :=
    (IsLocalization.map_units L (⟨s, hs⟩ : nonZeroDivisors A)).map
      (Algebra.TensorProduct.includeRight : L →ₐ[A] B ⊗[A] L)
  rw [hb0, TensorProduct.zero_tmul] at hb
  exact hu.mul_right_eq_zero.1 hb

theorem isUnit_of_mem_nonZeroDivisors_of_isLocalization {B KB : Type*} [CommRing B] [CommRing KB] [Algebra B KB]
    [IsLocalization (nonZeroDivisors B) KB] {x : KB} (hx : x ∈ nonZeroDivisors KB) : IsUnit x := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors B) x
  simp only at hs
  have hsu : IsUnit (algebraMap B KB s) := IsLocalization.map_units KB s
  have ha : a ∈ nonZeroDivisors B := by
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    have h1 : algebraMap B KB z * x * algebraMap B KB s = 0 := by
      rw [mul_assoc, hs, ← map_mul, hz, map_zero]
    have h2 : algebraMap B KB z * x = 0 := (hsu.mul_left_eq_zero).1 h1
    have h3 : algebraMap B KB z = 0 := (mem_nonZeroDivisors_iff_right.1 hx) _ h2
    exact IsLocalization.injective KB le_rfl (by rw [h3, map_zero])
  have hau : IsUnit (algebraMap B KB a) := IsLocalization.map_units KB ⟨a, ha⟩
  rw [← hs] at hau
  exact (IsUnit.mul_iff.1 hau).1

theorem isLocalization_nonZeroDivisors_subalgebra {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] (R : Subalgebra A K) : IsLocalization (nonZeroDivisors R) K := by
  have hmem : ∀ a : A, algebraMap A K a ∈ R := fun a => R.algebraMap_mem a
  have hunit : ∀ s ∈ nonZeroDivisors A, IsUnit (algebraMap A K s) :=
    fun s hs => IsLocalization.map_units K (⟨s, hs⟩ : nonZeroDivisors A)
  refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    apply isUnit_of_mem_nonZeroDivisors_of_isLocalization (B := A)
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) z
    simp only at hs
    have h1 : (⟨algebraMap A K a, hmem a⟩ : R) * r = 0 := by
      apply Subtype.ext
      show algebraMap A K a * (r : K) = 0
      rw [← hs, mul_right_comm]
      have : z * (r : K) = 0 := hz
      rw [this, zero_mul]
    have h2 := (mem_nonZeroDivisors_iff_right.1 hr) _ h1
    have h3 : algebraMap A K a = 0 := congrArg Subtype.val h2
    rw [h3] at hs
    exact ((hunit s s.2).mul_left_eq_zero).1 hs
  · intro z
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) z
    simp only at hs
    have hsR : (⟨algebraMap A K s, hmem s⟩ : R) ∈ nonZeroDivisors R := by
      rw [mem_nonZeroDivisors_iff_right]
      intro r hr
      apply Subtype.ext
      have : (r : K) * algebraMap A K s = 0 := congrArg Subtype.val hr
      exact ((hunit s s.2).mul_left_eq_zero).1 this
    exact ⟨(⟨algebraMap A K a, hmem a⟩, ⟨_, hsR⟩), hs⟩
  · intro x y h
    exact ⟨1, by rw [show x = y from Subtype.ext h]⟩

end

section

theorem mem_of_isIntegral_of_embedding {B KB C : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    [IsLocalization (nonZeroDivisors B) KB] [CommRing C] [IsIntegrallyClosed C] (ι : B →+* C) (Θ : C →+* KB)
    (hΘ : Function.Injective Θ) (hcomp : ∀ b, Θ (ι b) = algebraMap B KB b) (R : Subalgebra B KB)
    (hR : ∀ x, x ∈ R ↔ ∃ c, Θ c = x) (y : KB) (hy : IsIntegral R y) : y ∈ R := by
  letI : Algebra C KB := Θ.toAlgebra
  have hΘa : ∀ c, algebraMap C KB c = Θ c := fun _ => rfl
  have hunitB : ∀ s ∈ nonZeroDivisors B, IsUnit (algebraMap B KB s) :=
    fun s hs => IsLocalization.map_units KB (⟨s, hs⟩ : nonZeroDivisors B)
  haveI : IsFractionRing C KB := by
    refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      apply isUnit_of_mem_nonZeroDivisors_of_isLocalization (B := B)
      rw [mem_nonZeroDivisors_iff_right]
      intro z hz
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors B) z
      simp only at hs
      have hz' : z * Θ c = 0 := hz
      have h1 : Θ (ι a * c) = 0 := by
        rw [map_mul, hcomp, ← hs, mul_right_comm, hz', zero_mul]
      have h2 : ι a * c = 0 := hΘ (by rw [h1, map_zero])
      have h3 : ι a = 0 := (mem_nonZeroDivisors_iff_right.1 hc) _ h2
      have h4 : algebraMap B KB a = 0 := by rw [← hcomp, h3, map_zero]
      rw [h4] at hs
      exact ((hunitB s s.2).mul_left_eq_zero).1 hs
    · intro z
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors B) z
      simp only at hs
      have hsC : ι s ∈ nonZeroDivisors C := by
        rw [mem_nonZeroDivisors_iff_right]
        intro x hx
        have h1 : Θ x * algebraMap B KB s = 0 := by rw [← hcomp, ← map_mul, hx, map_zero]
        have h2 : Θ x = 0 := ((hunitB s s.2).mul_left_eq_zero).1 h1
        exact hΘ (by rw [h2, map_zero])
      refine ⟨(ι a, ⟨ι s, hsC⟩), ?_⟩
      show z * Θ (ι s) = Θ (ι a)
      rw [hcomp, hcomp, hs]
    · intro x y h
      exact ⟨1, by rw [show x = y from hΘ h]⟩
  let Θ' : C →+* R :=
    { toFun := fun c => ⟨Θ c, (hR _).2 ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one Θ)
      map_mul' := fun a b => Subtype.ext (map_mul Θ a b)
      map_zero' := Subtype.ext (map_zero Θ)
      map_add' := fun a b => Subtype.ext (map_add Θ a b) }
  have hbij : Function.Bijective Θ' := by
    refine ⟨fun a b h => hΘ (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := (hR x).1 hx
    exact ⟨c, rfl⟩
  let e := RingEquiv.ofBijective Θ' hbij
  have he : ∀ r : R, Θ (e.symm r) = r := by
    intro r
    have : Θ' (e.symm r) = r := e.apply_symm_apply r
    exact congrArg Subtype.val this
  have hyC : IsIntegral C y := by
    have := hy.map_of_comp_eq e.symm.toRingHom (RingHom.id KB)
      (RingHom.ext fun r => he r)
    simpa using this
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff KB).1 inferInstance hyC
  exact (hR y).2 ⟨c, hc⟩

theorem isIntegral_map_of_subalgebra {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] (φ : K →+* KB) (A₀ : Subalgebra A K) (T : Subalgebra B KB) (h : ∀ a ∈ A₀, φ a ∈ T) {x : K}
    (hx : IsIntegral A₀ x) : IsIntegral T (φ x) := by
  let f : A₀ →+* T :=
    { toFun := fun a => ⟨φ a, h a a.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : K) (b : K))
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : K) (b : K)) }
  exact hx.map_of_comp_eq f φ (RingHom.ext fun _ => rfl)

end

private theorem tensorMap_right_eq_lTensor {R S T L : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] [CommRing L] [Algebra R L] (f : T →ₐ[R] L) (t : S ⊗[R] T) :
    Algebra.TensorProduct.map (AlgHom.id R S) f t = LinearMap.lTensor S f.toLinearMap t := by
  rfl

private theorem tensorMap_left_eq_rTensor {R S T L : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] [CommRing L] [Algebra R L] (f : T →ₐ[R] L) (t : T ⊗[R] S) :
    Algebra.TensorProduct.map f (AlgHom.id R S) t = LinearMap.rTensor S f.toLinearMap t := by
  rfl

private theorem tensorMap_right_injective_of_flat {R S T L : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] [CommRing L] [Algebra R L] [Module.Flat R S] (f : T →ₐ[R] L) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R S) f) := by
  have e : ⇑(Algebra.TensorProduct.map (AlgHom.id R S) f) = ⇑(LinearMap.lTensor S f.toLinearMap) :=
    funext (tensorMap_right_eq_lTensor f)
  rw [e]
  exact Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf

private theorem tensorMap_left_injective_of_flat {R S T L : Type u} [CommRing R] [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] [CommRing L] [Algebra R L] [Module.Flat R S] (f : T →ₐ[R] L) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id R S)) := by
  have e : ⇑(Algebra.TensorProduct.map f (AlgHom.id R S)) = ⇑(LinearMap.rTensor S f.toLinearMap) :=
    funext (tensorMap_left_eq_rTensor f)
  rw [e]
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf

private theorem mem_adjoin_map_integralClosure_of_isIntegral {A K B KB R₀ : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] [IsLocalization (nonZeroDivisors A) K]
    [IsLocalization (nonZeroDivisors B) KB] [Algebra.Smooth A B] [CommRing R₀] [Algebra A R₀] [Algebra R₀ K]
    [IsScalarTower A R₀ K] [IsNoetherianRing R₀] [IsReduced R₀] [IsLocalization (nonZeroDivisors R₀) K] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (y : KB)
    (hy : IsIntegral (Algebra.adjoin B (φ '' ((integralClosure R₀ K).restrictScalars A : Set K))) y) :
    y ∈ Algebra.adjoin B (φ '' ((integralClosure R₀ K).restrictScalars A : Set K)) := by
  have hNorm := NormalizationBaseChange.normalization_smooth_base_change.{u}
  unfold Ingredients.NormalizationSmoothBaseChange at hNorm
  haveI hIC := hNorm R₀ (R₀ ⊗[A] B)
  let Ñ := integralClosure R₀ (FractionRing R₀)
  let e : FractionRing R₀ ≃ₐ[R₀] K := IsLocalization.algEquiv (nonZeroDivisors R₀) (FractionRing R₀) K
  let j0 : Ñ →ₐ[R₀] K := (e : FractionRing R₀ →ₐ[R₀] K).comp Ñ.val
  let j : Ñ →ₐ[A] K := j0.restrictScalars A
  have hjv : ∀ n : Ñ, j n = e (n : FractionRing R₀) := fun _ => rfl
  have hj : Function.Injective j := fun a b h => Subtype.val_injective (e.injective h)
  letI : Algebra A KB := ((algebraMap B KB).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B KB := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let bA : B →ₐ[A] KB := IsScalarTower.toAlgHom A B KB
  let φA : K →ₐ[A] KB :=
    { toRingHom := φ
      commutes' := fun a => congrArg (fun F : A →+* KB => F a) hφ }
  let ψ : B ⊗[A] K →ₐ[A] KB := Algebra.TensorProduct.lift bA φA (fun _ _ => Commute.all _ _)
  have hψt : ∀ b k, ψ (b ⊗ₜ k) = algebraMap B KB b * φ k := by
    intro b k
    simp [ψ, bA, φA]
  have hψinj : Function.Injective ψ :=
    injective_tensor_localization (L := K) (algebraMap B KB) (IsLocalization.injective KB le_rfl)
      (ψ : B ⊗[A] K →+* KB) (fun b => by rw [RingHom.coe_coe, hψt, map_one, mul_one])
  let mapj : B ⊗[A] Ñ →ₐ[A] B ⊗[A] K := Algebra.TensorProduct.map (AlgHom.id A B) j
  have hmapj : Function.Injective mapj := tensorMap_right_injective_of_flat j hj
  let Θt : B ⊗[A] Ñ →+* KB := (ψ.comp mapj).toRingHom
  have hΘt : ∀ (b : B) (n : Ñ), Θt (b ⊗ₜ n) = algebraMap B KB b * φ (j n) := by
    intro b n
    show ψ (mapj (b ⊗ₜ n)) = _
    rw [Algebra.TensorProduct.map_tmul, hψt]
    rfl
  have hΘtinj : Function.Injective Θt := fun a b h => hmapj (hψinj h)
  let κ : (R₀ ⊗[A] B) ⊗[R₀] Ñ ≃+* B ⊗[A] Ñ :=
    ((Algebra.TensorProduct.comm R₀ (R₀ ⊗[A] B) Ñ).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange A R₀ R₀ Ñ B).toRingEquiv).trans
      (Algebra.TensorProduct.comm A Ñ B).toRingEquiv
  let Θ' : (R₀ ⊗[A] B) ⊗[R₀] Ñ →+* KB := Θt.comp κ.toRingHom
  have hΘ' : Function.Injective Θ' := fun a b h => κ.injective (hΘtinj h)
  let ι : B →+* (R₀ ⊗[A] B) ⊗[R₀] Ñ := κ.symm.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom
  have hcomp : ∀ b, Θ' (ι b) = algebraMap B KB b := by
    intro b
    show Θt (κ (κ.symm (b ⊗ₜ 1))) = _
    rw [RingEquiv.apply_symm_apply, hΘt, map_one, map_one, mul_one]
  have hR : ∀ x, x ∈ Algebra.adjoin B (φ '' ((integralClosure R₀ K).restrictScalars A : Set K)) ↔
      ∃ c, Θ' c = x := by
    intro x
    constructor
    · intro hx
      suffices h : ∃ c', Θt c' = x by
        obtain ⟨c', rfl⟩ := h
        refine ⟨κ.symm c', ?_⟩
        show Θt (κ (κ.symm c')) = Θt c'
        rw [RingEquiv.apply_symm_apply]
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        have hk' : IsIntegral R₀ k :=
          (mem_integralClosure_iff _ _).1 ((Subalgebra.mem_restrictScalars _).1 hk)
        refine ⟨(1 : B) ⊗ₜ (⟨e.symm k, (mem_integralClosure_iff _ _).2 (hk'.map e.symm)⟩ : Ñ), ?_⟩
        rw [hΘt, map_one, one_mul, hjv]
        exact congrArg φ (e.apply_symm_apply k)
      | algebraMap b => exact ⟨b ⊗ₜ 1, by rw [hΘt, map_one, map_one, mul_one]⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add _ _ _⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a * b, map_mul _ _ _⟩
    · rintro ⟨c, rfl⟩
      show Θt (κ c) ∈ _
      generalize κ c = c'
      induction c' using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul b n =>
        rw [hΘt]
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) (Algebra.subset_adjoin ⟨j n, ?_, rfl⟩)
        rw [hjv]
        exact (Subalgebra.mem_restrictScalars _).2 ((mem_integralClosure_iff _ _).2
          (((mem_integralClosure_iff _ _).1 n.2).map e))
      | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  exact mem_of_isIntegral_of_embedding (C := (R₀ ⊗[A] B) ⊗[R₀] Ñ) ι Θ' hΘ' hcomp _ hR y hy

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] [IsLocalization (nonZeroDivisors A) K] [IsLocalization (nonZeroDivisors B) KB]

theorem mem_adjoin_map_of_isIntegral [IsReduced A] [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (A₀ : Subalgebra A K)
    (hN : IsNoetherianRing A₀) (y : KB)
    (hy : IsIntegral (Algebra.adjoin B (φ '' ((integralClosure A₀ K).restrictScalars A : Set K))) y) :
    y ∈ Algebra.adjoin B (φ '' ((integralClosure A₀ K).restrictScalars A : Set K)) := by
  haveI := hN
  haveI : IsReduced K := isReduced_localizationPreserves (nonZeroDivisors A) K inferInstance
  haveI : IsReduced A₀ := isReduced_of_injective (algebraMap A₀ K) Subtype.val_injective
  haveI := isLocalization_nonZeroDivisors_subalgebra A₀
  exact mem_adjoin_map_integralClosure_of_isIntegral (R₀ := A₀) φ hφ y hy

theorem adjoin_normalizedBlowup_baseChange [IsReduced A] [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (X G : Set K) (g : K)
    (hN : IsNoetherianRing (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))) :
    Algebra.adjoin B (φ '' (integralClosureOfBlowupAlgebra (A := A) X G g : Set K)) =
      (integralClosure (Algebra.adjoin B (φ '' (X ∪ (fun n => n * Ring.inverse g) '' G))) KB).restrictScalars B ∧
    ∀ y : KB, IsIntegral (Algebra.adjoin B (φ '' (integralClosureOfBlowupAlgebra (A := A) X G g : Set K))) y →
      y ∈ Algebra.adjoin B (φ '' (integralClosureOfBlowupAlgebra (A := A) X G g : Set K)) := by
  set gens : Set K := X ∪ (fun n => n * Ring.inverse g) '' G with hgens
  set A₀ := Algebra.adjoin A gens with hA₀
  have hmem := mem_adjoin_map_of_isIntegral φ hφ A₀ hN
  have hφa : ∀ a : A, φ (algebraMap A K a) = algebraMap B KB (algebraMap A B a) :=
    fun a => congrArg (fun F : A →+* KB => F a) hφ
  set D := Algebra.adjoin B (φ '' gens) with hD
  have hA₀D : ∀ a ∈ A₀, φ a ∈ D := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r => rw [hφa]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  have hgI : gens ⊆ (integralClosureOfBlowupAlgebra (A := A) X G g : Set K) :=
    fun x hx => adjoin_le_normalizedBlowup X G g (Algebra.subset_adjoin hx)
  refine ⟨le_antisymm ?_ ?_, hmem⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : IsIntegral A₀ x := (mem_integralClosure_iff _ _).1 hx
    exact (Subalgebra.mem_restrictScalars _).2 ((mem_integralClosure_iff _ _).2
      (isIntegral_map_of_subalgebra φ A₀ D hA₀D hx'))
  · intro z hz
    have hz' : IsIntegral D z := (mem_integralClosure_iff _ _).1 ((Subalgebra.mem_restrictScalars _).1 hz)
    have hDE : ∀ x ∈ D, x ∈ Algebra.adjoin B (φ '' (integralClosureOfBlowupAlgebra (A := A) X G g : Set K)) :=
      fun x hx => Algebra.adjoin_mono (Set.image_mono hgI) hx
    exact hmem z (isIntegral_of_subset D _ hDE hz')

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] [IsLocalization (nonZeroDivisors A) K] [IsLocalization (nonZeroDivisors B) KB]

theorem isNoetherianRing_adjoin_range_union [IsNoetherianRing A] (T : Set K) (hT : T.Finite) :
    IsNoetherianRing (Algebra.adjoin A (Set.range (algebraMap A K) ∪ T)) := by
  have e : Algebra.adjoin A (Set.range (algebraMap A K) ∪ T) = Algebra.adjoin A T := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (⟨a, rfl⟩ | hx)
      · exact Subalgebra.algebraMap_mem _ a
      · exact Algebra.subset_adjoin hx
    · exact Algebra.adjoin_mono Set.subset_union_right
  rw [e]
  exact isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨T, hT, rfl⟩)

theorem isNoetherianRing_adjoin_union (S : Subalgebra A K) (hS : IsNoetherianRing S) (T : Set K) (hT : T.Finite) :
    IsNoetherianRing (Algebra.adjoin A ((S : Set K) ∪ T)) := by
  haveI := hS
  have e : Algebra.adjoin A ((S : Set K) ∪ T) = (Algebra.adjoin S T).restrictScalars A := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact (Subalgebra.mem_restrictScalars _).2 (Subalgebra.algebraMap_mem _ (⟨x, hx⟩ : S))
      · exact (Subalgebra.mem_restrictScalars _).2 (Algebra.subset_adjoin hx)
    · intro x hx
      rw [Subalgebra.mem_restrictScalars] at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
      | algebraMap r => exact Algebra.subset_adjoin (Or.inl r.2)
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  rw [e]
  exact isNoetherianRing_of_fg (R := S) (Subalgebra.fg_def.2 ⟨T, hT, rfl⟩)

theorem adjoin_chain_baseChange [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (C : ChartChain A K) (i : Fin C.numFirstCharts) :
    Algebra.adjoin B (φ '' (C.firstChart i : Set K)) =
      (integralClosure (Algebra.adjoin B (φ '' (Set.range (algebraMap A K) ∪
        (fun n => n * Ring.inverse (algebraMap A K (C.firstGenerator i))) '' Set.range (algebraMap A K ∘ C.firstGenerator)))) KB).restrictScalars B ∧
    ∀ y : KB, IsIntegral (Algebra.adjoin B (φ '' (C.firstChart i : Set K))) y → y ∈ Algebra.adjoin B (φ '' (C.firstChart i : Set K)) := by
  have hfin : ((fun n => n * Ring.inverse (algebraMap A K (C.firstGenerator i))) ''
      Set.range (algebraMap A K ∘ C.firstGenerator)).Finite :=
    (Set.finite_range _).image _
  exact adjoin_normalizedBlowup_baseChange φ hφ _ _ _
    (isNoetherianRing_adjoin_range_union _ hfin)

theorem adjoin_secondChain_baseChange [IsReduced A] [Algebra.Smooth A B] (φ : K →+* KB)
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (C : ChartChain A K) (i : Fin C.numFirstCharts)
    (l : Fin (C.numSecondCharts i)) (hN : IsNoetherianRing (C.firstChart i)) :
    Algebra.adjoin B (φ '' (C.secondChart i l : Set K)) =
      (integralClosure (Algebra.adjoin B (φ '' ((C.firstChart i : Set K) ∪
        (fun n => n * Ring.inverse (C.secondGenerator i l)) '' Set.range (C.secondGenerator i)))) KB).restrictScalars B ∧
    ∀ y : KB, IsIntegral (Algebra.adjoin B (φ '' (C.secondChart i l : Set K))) y →
      y ∈ Algebra.adjoin B (φ '' (C.secondChart i l : Set K)) := by
  have hfin : ((fun n => n * Ring.inverse (C.secondGenerator i l)) ''
      Set.range (C.secondGenerator i)).Finite :=
    (Set.finite_range _).image _
  exact adjoin_normalizedBlowup_baseChange φ hφ _ _ _
    (isNoetherianRing_adjoin_union _ hN _ hfin)

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
