import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.IntegralClosureIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IntegralDependenceOverIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.SmoothTensorIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.FlatTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.SmoothAndEtaleAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.BaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.TotalFractionRing.MinimalPrimesAndArtinian
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.SmoothLocalization
universe u

open Polynomial TensorProduct
open scoped nonZeroDivisors

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections.comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {g : B →+* C}
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections f) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (g.comp f) := by
  intro I₀ K s d
  have h1 := hf I₀ K s d
  have h2 := hg (I₀.map f) (K.map f) s d
  rw [Ideal.map_map, Ideal.map_map] at h2
  rw [h2, h1]
  congr 1
  show Ideal.map g (Ideal.span _) = _
  rw [Ideal.map_span, ← Set.image_comp]
  rfl

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_smooth [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (algebraMap A B) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_flat (fun _ hy => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.exists_nonZeroDivisor_mul_eq_of_isIntegral _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegrallyClosedSmoothAlgebras.integralClosure_smooth_tensor_isIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.fractionRingMap A B) hy)
    (fun J => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.integralClosureIdealSmoothBaseChange A B J)

end

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.span_idealIntegralClosure_of_isLocalization (M : Submonoid A) [IsLocalization M B] (J : Ideal A) :
    (Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure J) : Set B) = {x | x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure (J.map (algebraMap A B))} := by
  ext y
  constructor
  · intro hy
    have hle : Ideal.span (algebraMap A B '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure J) ≤
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.integralClosureIdeal (J.map (algebraMap A B)) := by
      rw [Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.algebraMap_mem_integralClosureSet_map J hx
    exact hle hy
  · intro hy
    obtain ⟨n, c, hc, h⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff _ _).2 hy
    have hc' : ∀ i, ∃ x : ↥(J ^ i) × M, c i * algebraMap A B x.2 = algebraMap A B x.1 := fun i => by
      have := hc i
      rw [← Ideal.map_pow] at this
      exact (IsLocalization.mem_map_algebraMap_iff M B).1 this
    choose p hp using hc'
    obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.mk'_surjective M y
    simp only at hbu
    set T : A := ∏ i ∈ Finset.range (n + 2), ((p i).2 : A)
    have hTM : T ∈ M := Submonoid.prod_mem _ fun i _ => (p i).2.2
    have hdvd : ∀ i, i ≤ n + 1 → ∃ r : A, T = (p i).2 * r := fun i hi =>
      Finset.dvd_prod_of_mem (fun i => ((p i).2 : A)) (Finset.mem_range.2 (by omega))
    choose! r hr using hdvd
    set d : A := T * u
    set α : ℕ → A := fun i => (T * u) ^ (i - 1) * u * (((p i).1 : A) * r i)
    have hα : ∀ i, α i ∈ J ^ i := fun i => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (p i).1.2)
    have hαc : ∀ i, 1 ≤ i → i ≤ n + 1 → algebraMap A B d ^ i * c i = algebraMap A B (α i) := by
      intro i h1 h2
      have e1 : algebraMap A B T * c i = algebraMap A B ((p i).1 * r i) := by
        rw [hr i h2, map_mul, map_mul, ← hp i]; ring
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      calc algebraMap A B d ^ (k + 1) * c (k + 1) =
          algebraMap A B ((T * u) ^ k * u) * (algebraMap A B T * c (k + 1)) := by
            simp only [d, map_mul, map_pow]; ring
        _ = algebraMap A B (α (k + 1)) := by
            rw [e1, ← map_mul]; rfl
    have hyd : algebraMap A B d * y = algebraMap A B (T * b) := by
      rw [← hbu, map_mul, map_mul, mul_assoc, IsLocalization.mk'_spec']
    have hE : algebraMap A B ((T * b) ^ (n + 1) +
        ∑ i ∈ Finset.range (n + 1), α (i + 1) * (T * b) ^ (n - i)) = 0 := by
      have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.scaled_equation_eq (algebraMap A B d) y n c
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
      rw [h, mul_zero] at hs
      rw [← hs, map_add, map_pow, map_sum, hyd]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [map_mul, map_pow, hαc (i + 1) (by omega) (by omega)]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M B _).1 hE
    have hint : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralDependenceOverIdeals.IsIntegralOverIdealInAlgebra (K := A) J ((m : A) * (T * b)) := by
      refine ⟨n, fun i => (m : A) ^ i * α i, fun i => Ideal.mul_mem_left _ _ (hα i), ?_⟩
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.scaled_equation_eq (m : A) (T * b) n α
      rw [hs, pow_succ, mul_assoc, hm, mul_zero]
    have hicl : (m : A) * (T * b) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure J := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReesIntegralDependence.ReesAlgebraIntegrality.isIntegralOverIdealInAlgebra_self_iff _ _).1 hint
    have hmTu : (m : A) * (T * u) ∈ M := mul_mem m.2 (mul_mem hTM u.2)
    have hyeq : y = IsLocalization.mk' B (1 : A) ⟨_, hmTu⟩ * algebraMap A B ((m : A) * (T * b)) := by
      rw [mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.eq_mk'_iff_mul_eq, ← hbu]
      show IsLocalization.mk' B b u * algebraMap A B ((m : A) * (T * u)) =
        algebraMap A B ((m : A) * (T * b))
      have hs := IsLocalization.mk'_spec B b u
      rw [map_mul, map_mul, map_mul, map_mul, ← hs]; ring
    rw [SetLike.mem_coe, hyeq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hicl, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.exists_nonZeroDivisor_dvd_of_isLocalization [IsNoetherianRing A] [IsReduced A] (M : Submonoid A) [IsLocalization M B] (t₀ : A)
    (ht : algebraMap A B t₀ ∈ B⁰) : ∃ δ ∈ A⁰, ∃ b : B, algebraMap A B t₀ * b = algebraMap A B δ := by
  obtain ⟨hart, hred⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.TotalFractionRing.isArtinianRing_and_isReduced_fractionRing A
  set K := FractionRing A
  set τ := algebraMap A K t₀
  obtain ⟨n₀, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd (M := K) τ 1
  obtain ⟨n, hn1, hy'⟩ : ∃ n, 1 ≤ n ∧ τ ^ (n + 1) * y = τ ^ n := by
    have hy0 : τ ^ (n₀ + 1) * y = τ ^ n₀ := by simpa [smul_eq_mul] using hy
    refine ⟨n₀ + 1, by omega, ?_⟩
    calc τ ^ (n₀ + 1 + 1) * y = τ * (τ ^ (n₀ + 1) * y) := by ring
      _ = τ ^ (n₀ + 1) := by rw [hy0]; ring
  have hk : ∀ k, τ ^ n = τ ^ (n + k) * y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, show n + (k + 1) = (n + k) + 1 by omega]
      calc τ ^ (n + k) * y ^ k = (τ ^ n * τ ^ k) * y ^ k := by rw [pow_add]
        _ = ((τ ^ (n + 1) * y) * τ ^ k) * y ^ k := by rw [hy']
        _ = τ ^ (n + k + 1) * y ^ (k + 1) := by ring
  set e := τ ^ n * y ^ n
  have he : e * e = e := by
    have := hk n
    simp only [e]
    calc τ ^ n * y ^ n * (τ ^ n * y ^ n) = (τ ^ (n + n) * y ^ n) * y ^ n := by ring
      _ = τ ^ n * y ^ n := by rw [← this]
  have hτe : τ ^ n * (1 - e) = 0 := by
    have := hk n
    simp only [e]
    calc τ ^ n * (1 - τ ^ n * y ^ n) = τ ^ n - τ ^ (n + n) * y ^ n := by ring
      _ = 0 := by rw [← this, sub_self]
  have hnil : IsNilpotent (τ * (1 - e)) := by
    refine ⟨n, ?_⟩
    have h1 : (1 - e) ^ n = 1 - e := by
      have hid : IsIdempotentElem (1 - e) := (IsIdempotentElem.one_sub he)
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm]
      exact hid.pow_succ_eq m
    rw [mul_pow, h1, hτe]
  have hunit : IsUnit (τ + (1 - e)) := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 : (τ + (1 - e)) * (τ ^ m * y ^ n * e + (1 - e)) = 1 + τ * (1 - e) := by
      simp only [e] at he ⊢
      rw [hm] at he ⊢
      linear_combination (2 - τ ^ m * y ^ (m + 1)) * he
    exact isUnit_of_mul_isUnit_left (h2 ▸ hnil.isUnit_one_add)
  obtain ⟨⟨ρ, σ⟩, hρσ⟩ := IsLocalization.mk'_surjective A⁰ y
  simp only at hρσ
  have hσ : algebraMap A K σ * y = algebraMap A K ρ := by rw [← hρσ, IsLocalization.mk'_spec']
  set δ : A := (σ : A) ^ n * t₀ + ((σ : A) ^ n - t₀ ^ n * ρ ^ n)
  have hδK : algebraMap A K δ = algebraMap A K ((σ : A) ^ n) * (τ + (1 - e)) := by
    simp only [δ, e, map_add, map_sub, map_mul, map_pow, ← hσ]
    ring
  have hδ : δ ∈ A⁰ := by
    have hu : IsUnit (algebraMap A K δ) := by
      rw [hδK, map_pow]
      exact ((IsLocalization.map_units K σ).pow n).mul hunit
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    apply IsLocalization.injective K (le_refl A⁰)
    rw [map_zero]
    have := congrArg (algebraMap A K) hz
    rw [map_mul, map_zero] at this
    exact (hu.mul_left_eq_zero).1 this
  have hzero : t₀ ^ n * ((σ : A) ^ n - t₀ ^ n * ρ ^ n) = 0 := by
    apply IsLocalization.injective K (le_refl A⁰)
    rw [map_zero]
    have h3 : algebraMap A K (t₀ ^ n * ((σ : A) ^ n - t₀ ^ n * ρ ^ n)) =
        algebraMap A K ((σ : A) ^ n) * (τ ^ n * (1 - e)) := by
      simp only [e, map_mul, map_sub, map_pow, ← hσ]
      ring
    rw [h3, hτe, mul_zero]
  refine ⟨δ, hδ, algebraMap A B ((σ : A) ^ n), ?_⟩
  have h4 : algebraMap A B ((σ : A) ^ n - t₀ ^ n * ρ ^ n) = 0 := by
    have h5 := congrArg (algebraMap A B) hzero
    rw [map_mul, map_zero, map_pow] at h5
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem ht n)).1 (by rw [mul_comm]; exact h5)
  simp only [δ, map_add, h4, add_zero, map_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_isLocalization [IsNoetherianRing A] [IsReduced A] (M : Submonoid A) [IsLocalization M B] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (algebraMap A B) := by
  have : Module.Flat A B := IsLocalization.flat B M
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_flat (fun y _ => ?_) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.span_idealIntegralClosure_of_isLocalization M)
  obtain ⟨⟨b', t⟩, hy⟩ := IsLocalization.mk'_surjective B⁰ y
  simp only at hy
  subst hy
  obtain ⟨⟨t₀, m⟩, htm⟩ := IsLocalization.mk'_surjective M (t : B)
  simp only at htm
  have ht0 : algebraMap A B t₀ = (t : B) * algebraMap A B m := by
    rw [← htm, IsLocalization.mk'_spec]
  have ht0' : algebraMap A B t₀ ∈ B⁰ := by
    rw [ht0]
    exact mul_mem t.2 (IsUnit.mem_nonZeroDivisors (IsLocalization.map_units B m))
  obtain ⟨δ, hδ, c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.exists_nonZeroDivisor_dvd_of_isLocalization M t₀ ht0'
  refine ⟨δ, hδ, algebraMap A B m * c * b', ?_⟩
  have key : algebraMap B (FractionRing B) (t : B) * IsLocalization.mk' (FractionRing B) b' t =
      algebraMap B (FractionRing B) b' := IsLocalization.mk'_spec' _ _ _
  rw [← hc, ht0]
  calc algebraMap B (FractionRing B) ((t : B) * algebraMap A B m * c) *
        IsLocalization.mk' (FractionRing B) b' t
      = algebraMap B (FractionRing B) (algebraMap A B m * c) *
          (algebraMap B (FractionRing B) (t : B) * IsLocalization.mk' (FractionRing B) b' t) := by
        simp only [map_mul]; ring
    _ = _ := by rw [key, ← map_mul]

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∃ (C : Type u) (_ : CommRing C) (g : A →+* C) (h : C →+* B) (M : Submonoid C),
    g.Smooth ∧ (letI := h.toAlgebra; IsLocalization M B) ∧ h.comp g = f

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.SmoothLocalization
