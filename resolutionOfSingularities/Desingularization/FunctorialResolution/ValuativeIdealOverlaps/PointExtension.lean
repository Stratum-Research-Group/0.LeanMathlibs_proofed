import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealOverlaps

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.ChainConstruction

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma generator_mul_generator_aux (Q : BigradedData A K) {ν μ : ℕ × ℕ} {a b : K}
    (ha : a ∈ Q.piece ν) (hb : b ∈ Q.piece μ) :
    Q.generator ha * Q.generator hb = Q.generator (Q.mul_mem_piece ν μ a b ha hb) := by
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]

private lemma generator_congr_aux (Q : BigradedData A K) {ν ν' : ℕ × ℕ} {a a' : K}
    (ha : a ∈ Q.piece ν) (ha' : a' ∈ Q.piece ν') (e : a = a') (e' : ν = ν') :
    Q.generator ha = Q.generator ha' := by
  subst e
  subst e'
  rfl

private lemma exists_eval_generator_pow_aux {Λ : Type u} [CommRing Λ] {Q : BigradedData A K}
    (P : Q.FibrePoint Λ) {μ : ℕ × ℕ} {y : K} (hy : y ∈ Q.piece μ) :
    ∀ n : ℕ, ∃ h : y ^ n ∈ Q.piece (n • μ), P.eval (Q.generator h) = P.eval (Q.generator hy) ^ n
  | 0 => by
    have h0 : y ^ 0 ∈ Q.piece (0 • μ) := by simpa using Q.one_mem_piece
    refine ⟨h0, ?_⟩
    have h1 : Q.generator h0 = 1 := by
      apply Subtype.ext
      simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.one_def]
    rw [h1, map_one, pow_zero]
  | n + 1 => by
    obtain ⟨h, e⟩ := exists_eval_generator_pow_aux P hy n
    have hmul := Q.mul_mem_piece _ _ _ _ h hy
    have hn : y ^ (n + 1) ∈ Q.piece ((n + 1) • μ) := by
      rw [pow_succ, succ_nsmul]
      exact hmul
    refine ⟨hn, ?_⟩
    calc P.eval (Q.generator hn) = P.eval (Q.generator hmul) :=
          congrArg P.eval (generator_congr_aux Q _ _ (pow_succ y n) (succ_nsmul μ n))
      _ = P.eval (Q.generator h) * P.eval (Q.generator hy) := by
          rw [← map_mul, generator_mul_generator_aux]
      _ = P.eval (Q.generator hy) ^ (n + 1) := by rw [e, ← pow_succ]

lemma localization_isLocalization {Y : Subalgebra A K} {t : K} (ht : t ∈ Y) (htu : IsUnit t) :
    letI : Algebra Y (adjoinInverse Y t) := (Subalgebra.inclusion (le_localization Y t)).toAlgebra
    IsLocalization (Submonoid.powers (⟨t, ht⟩ : Y)) (adjoinInverse Y t) := by
  letI : Algebra Y (adjoinInverse Y t) := (Subalgebra.inclusion (le_localization Y t)).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    have hinv : IsUnit (algebraMap Y (adjoinInverse Y t) ⟨t, ht⟩) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨Ring.inverse t, inverse_mem_localization Y t⟩, ?_⟩
      apply Subtype.ext
      change t * Ring.inverse t = 1
      exact Ring.mul_inverse_cancel t htu
    show IsUnit (algebraMap Y (adjoinInverse Y t) ((⟨t, ht⟩ : Y) ^ n))
    rw [map_pow]
    exact hinv.pow n
  · intro z
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_localization ht htu z.2
    refine ⟨(⟨t ^ N * (z : K), hN⟩, ⟨(⟨t, ht⟩ : Y) ^ N, N, rfl⟩), ?_⟩
    apply Subtype.ext
    change (z : K) * t ^ N = t ^ N * (z : K)
    ring
  · intro a b hab
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val hab
    change (a : K) = (b : K) at h'
    rw [Subtype.ext h']

theorem exists_point_extension_to_localization {Q : BigradedData A K} {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) {X : Subalgebra A K} (P₀ : X →+* HahnRing κ)
    (hO : PointLiesOver P P₀) {x : K} (hx : x ∈ X) (hxu : IsUnit x) (hPx : IsUnit (P₀ ⟨x, hx⟩)) :
    ∃ P₁ : adjoinInverse X x →+* HahnRing κ, (∀ z : X, P₁ ⟨(z : K), mem_localization_of_mem z.2⟩ = P₀ z) ∧ PointLiesOver P P₁ := by
  letI : Algebra X (adjoinInverse X x) := (Subalgebra.inclusion (le_localization X x)).toAlgebra
  haveI : IsLocalization (Submonoid.powers (⟨x, hx⟩ : X)) (adjoinInverse X x) :=
    localization_isLocalization hx hxu
  have hunits : ∀ y : Submonoid.powers (⟨x, hx⟩ : X), IsUnit (P₀ y) := by
    rintro ⟨y, n, rfl⟩
    show IsUnit (P₀ ((⟨x, hx⟩ : X) ^ n))
    rw [map_pow]
    exact hPx.pow n
  obtain ⟨P₁, hext⟩ : ∃ P₁ : adjoinInverse X x →+* HahnRing κ,
      ∀ z : X, P₁ ⟨(z : K), mem_localization_of_mem z.2⟩ = P₀ z :=
    ⟨IsLocalization.lift (M := Submonoid.powers (⟨x, hx⟩ : X)) (S := adjoinInverse X x) hunits,
      fun z => IsLocalization.lift_eq (M := Submonoid.powers (⟨x, hx⟩ : X)) (S := adjoinInverse X x) hunits z⟩
  refine ⟨P₁, hext, ?_⟩
  have hkey : ∀ (f : adjoinInverse X x) (N : ℕ) (hN : x ^ N * (f : K) ∈ X),
      P₀ ⟨x, hx⟩ ^ N * P₁ f = P₀ ⟨x ^ N * (f : K), hN⟩ := by
    intro f N hN
    rw [← hext ⟨x ^ N * (f : K), hN⟩, ← hext ⟨x, hx⟩, ← map_pow, ← map_mul]
    exact congrArg P₁ (Subtype.ext (by simp))
  unfold PointLiesOver at hO ⊢
  obtain ⟨hO1, hO2⟩ := hO
  obtain ⟨μ, ya, yb, hya, hyb, hxy, hyne⟩ := hO2 ⟨x, hx⟩
  have hPya : P.eval (Q.generator hya) = P₀ ⟨x, hx⟩ * P.eval (Q.generator hyb) :=
    hO1 ⟨x, hx⟩ μ ya yb hya hyb hxy hyne
  change x * yb = ya at hxy
  have hPx0 : P₀ ⟨x, hx⟩ ≠ 0 := hPx.ne_zero
  refine ⟨?_, ?_⟩
  · intro f ν xa xb ha hb hf hne
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_localization hx hxu f.2
    obtain ⟨hyaN, eyaN⟩ := exists_eval_generator_pow_aux P hya N
    obtain ⟨hybN, eybN⟩ := exists_eval_generator_pow_aux P hyb N
    have h1 := hO1 ⟨x ^ N * (f : K), hN⟩ (ν + N • μ) (xa * ya ^ N) (xb * yb ^ N)
      (Q.mul_mem_piece _ _ _ _ ha hyaN) (Q.mul_mem_piece _ _ _ _ hb hybN)
      (by
        show x ^ N * (f : K) * (xb * yb ^ N) = xa * ya ^ N
        rw [← hf, ← hxy]
        ring)
      (by
        rw [← generator_mul_generator_aux Q hb hybN, map_mul, eybN]
        exact mul_ne_zero hne (pow_ne_zero _ hyne))
    rw [← generator_mul_generator_aux Q ha hyaN, ← generator_mul_generator_aux Q hb hybN, map_mul, map_mul, eyaN, eybN,
      hPya, ← hkey f N hN] at h1
    have hc : (P₀ ⟨x, hx⟩ * P.eval (Q.generator hyb)) ^ N ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero hPx0 hyne)
    apply mul_right_cancel₀ hc
    rw [h1]
    ring
  · intro f
    obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_localization hx hxu f.2
    obtain ⟨ν, za, zb, hza, hzb, hz, hzne⟩ := hO2 ⟨x ^ N * (f : K), hN⟩
    change x ^ N * (f : K) * zb = za at hz
    obtain ⟨hyaN, eyaN⟩ := exists_eval_generator_pow_aux P hya N
    obtain ⟨hybN, eybN⟩ := exists_eval_generator_pow_aux P hyb N
    refine ⟨ν + N • μ, za * yb ^ N, zb * ya ^ N, Q.mul_mem_piece _ _ _ _ hza hybN,
      Q.mul_mem_piece _ _ _ _ hzb hyaN, ?_, ?_⟩
    · rw [← hz, ← hxy]
      ring
    · rw [← generator_mul_generator_aux Q hzb hyaN, map_mul, eyaN, hPya]
      exact mul_ne_zero hzne (pow_ne_zero _ (mul_ne_zero hPx0 hyne))

end

end Desingularization.FunctorialResolution.ValuativeIdealOverlaps
