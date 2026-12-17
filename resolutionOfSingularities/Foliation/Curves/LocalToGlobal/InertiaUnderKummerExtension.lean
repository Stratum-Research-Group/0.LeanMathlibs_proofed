import Foliation.Curves.LocalToGlobal.HenselInertiaFacts
import Foliation.Algebra.EssentiallyEtaleDefs

namespace Foliation.Curves.LocalToGlobal

open Algebra Polynomial

universe u

variable {P F N : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Field F] [Field N]
  [Algebra P F] [IsFractionRing P F] [Algebra F N] [Algebra P N] [IsScalarTower P F N]

section inertia

variable (NN : Ideal (integralClosure P N))

def IsInertiaOfExtension (σ : N ≃ₐ[F] N) : Prop :=
  ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN

def IsInertiaOfSubextension (F1 : IntermediateField F N) (τ : F1 ≃ₐ[F] F1) : Prop :=
  ∀ x y : integralClosure P N, (x : N) ∈ F1 → (y : N) ∈ F1 →
    (∀ hx : (x : N) ∈ F1, (y : N) = ((τ ⟨(x : N), hx⟩ : F1) : N)) → y - x ∈ NN

end inertia

theorem galois_apply_algebraMap_base (σ : N ≃ₐ[F] N) (p : P) : σ (algebraMap P N p) = algebraMap P N p := by
  rw [IsScalarTower.algebraMap_apply P F N, AlgEquiv.commutes]

theorem isIntegral_of_pow_eq_algebraMap {m : ℕ} (hm : 1 ≤ m) {w : N} {υ : P} (hw : w ^ m = algebraMap P N υ) :
    IsIntegral P w :=
  ⟨X ^ m - C υ, monic_X_pow_sub_C υ (by omega), by simp [hw]⟩

theorem inertia_root_of_unity_eq_one {NN : Ideal (integralClosure P N)} [NN.IsPrime] {σ : N ≃ₐ[F] N}
    (hσ : IsInertiaOfExtension NN σ) {m : ℕ} (hm1 : 1 ≤ m) (hminv : IsIntegral P ((m : N)⁻¹)) (hm0 : (m : N) ≠ 0)
    {h : N} (hh : IsIntegral P h) (hh' : IsIntegral P h⁻¹) (hh0 : h ≠ 0)
    {ζ : N} (hζ : ζ ^ m = 1) (hσh : σ h = ζ * h) : ζ = 1 := by
  by_contra hne
  have hζi : IsIntegral P ζ := isIntegral_of_pow_eq_algebraMap hm1 (υ := 1) (by rw [hζ, _root_.map_one])
  have hgeom : ∑ k ∈ Finset.range m, ζ ^ k = 0 := by
    have e := geom_sum_mul ζ m
    rw [hζ, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hne)
  set c : N := ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range k, ζ ^ l with hc
  have hci : IsIntegral P c :=
    IsIntegral.sum _ fun k _ => IsIntegral.sum _ fun l _ => hζi.pow _
  have hc1 : (1 - ζ) * c = m := by
    rw [hc, Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hgeom, sub_zero]
    simp
  let B := integralClosure P N
  let hB : B := ⟨h, hh⟩
  let sB : B := ⟨σ h, by rw [hσh]; exact hζi.mul hh⟩
  let uB : B := ⟨-(c * h⁻¹ * (m : N)⁻¹), ((hci.mul hh').mul hminv).neg⟩
  have hmem : sB - hB ∈ NN := hσ hB sB rfl
  have h1 : (sB - hB) * uB = 1 := by
    apply Subtype.ext
    show (σ h - h) * (-(c * h⁻¹ * (m : N)⁻¹)) = 1
    rw [hσh]
    have e : (ζ * h - h) * -(c * h⁻¹ * (m : N)⁻¹) = ((1 - ζ) * c) * (h * h⁻¹) * (m : N)⁻¹ := by
      ring
    rw [e, hc1, mul_inv_cancel₀ hh0, mul_one, mul_inv_cancel₀ hm0]
  have : (1 : B) ∈ NN := h1 ▸ NN.mul_mem_right uB hmem
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 this)

variable {NN : Ideal (integralClosure P N)} [NN.IsPrime] {r m : ℕ}

theorem inertia_fixes_unit_root {σ : N ≃ₐ[F] N} (hσ : IsInertiaOfExtension NN σ) (hm1 : 1 ≤ m)
    (hminv : IsIntegral P ((m : N)⁻¹)) (hm0 : (m : N) ≠ 0) {w : N} {υ : P} (hυ : IsUnit υ)
    (hw : w ^ m = algebraMap P N υ) : σ w = w := by
  obtain ⟨υu, rfl⟩ := hυ
  have hinj : Function.Injective (algebraMap P N) := by
    rw [IsScalarTower.algebraMap_eq P F N]
    exact (algebraMap F N).injective.comp (IsFractionRing.injective P F)
  have hυ0 : algebraMap P N (υu : P) ≠ 0 := by
    rw [Ne, _root_.map_eq_zero_iff _ hinj]; exact υu.ne_zero
  have hw0 : w ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hw; exact hυ0 hw.symm
  have hwi : IsIntegral P w := isIntegral_of_pow_eq_algebraMap hm1 hw
  have hinv : (algebraMap P N (υu : P))⁻¹ = algebraMap P N ((υu⁻¹ : Pˣ) : P) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hυ0, ← _root_.map_mul, Units.inv_mul, _root_.map_one]
  have hwi' : IsIntegral P w⁻¹ := isIntegral_of_pow_eq_algebraMap hm1 (υ := ((υu⁻¹ : Pˣ) : P)) (by
    rw [inv_pow, hw, hinv])
  set ζ := σ w / w
  have hζ : ζ ^ m = 1 := by
    rw [div_pow, ← _root_.map_pow, hw, galois_apply_algebraMap_base, div_self hυ0]
  have hσw : σ w = ζ * w := by rw [div_mul_cancel₀ _ hw0]
  have := inertia_root_of_unity_eq_one hσ hm1 hminv hm0 hwi hwi' hw0 hζ hσw
  rw [hσw, this, one_mul]

theorem inertia_ratio_mul_unit_root {σ : N ≃ₐ[F] N} (hσ : IsInertiaOfExtension NN σ) (hm1 : 1 ≤ m)
    (hminv : IsIntegral P ((m : N)⁻¹)) (hm0 : (m : N) ≠ 0) {w nn : N} {υ : P} (hυ : IsUnit υ)
    (hw : w ^ m = algebraMap P N υ) (hw0 : w ≠ 0) :
    σ (nn * w) / (nn * w) = σ nn / nn := by
  rw [_root_.map_mul, inertia_fixes_unit_root hσ hm1 hminv hm0 hυ hw]
  rw [mul_div_mul_right _ _ hw0]

theorem algEquiv_eq_of_eqOn_adjoin_eq_top {S : Set N} (hS : IntermediateField.adjoin F S = ⊤) {σ σ' : N ≃ₐ[F] N}
    (h : ∀ x ∈ S, σ x = σ' x) : σ = σ' := by
  apply AlgEquiv.ext; intro x
  have hx : x ∈ IntermediateField.adjoin F S := hS ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => rw [AlgEquiv.commutes, AlgEquiv.commutes]
  | add x y _ _ h1 h2 => rw [_root_.map_add, _root_.map_add, h1, h2]
  | inv x _ h1 => rw [map_inv₀, map_inv₀, h1]
  | mul x y _ _ h1 h2 => rw [_root_.map_mul, _root_.map_mul, h1, h2]

variable [FiniteDimensional F N] [IsGalois F N] (F1 : IntermediateField F N) [Normal F F1]

theorem restrictNormal_isInertiaOfSubextension {σ : N ≃ₐ[F] N} (hσ : IsInertiaOfExtension NN σ) :
    IsInertiaOfSubextension NN F1 (σ.restrictNormal F1) := by
  intro x y hx _ hxy
  refine hσ x y ?_
  rw [hxy hx]
  exact AlgEquiv.restrictNormal_commutes σ F1 ⟨(x : N), hx⟩

theorem restrictNormal_injective_on_inertia (hm1 : 1 ≤ m) (hminv : IsIntegral P ((m : N)⁻¹)) (hm0 : (m : N) ≠ 0)
    (w : Fin r → N) (υ : Fin r → P) (hυ : ∀ i, IsUnit (υ i)) (hw : ∀ i, w i ^ m = algebraMap P N (υ i))
    (hgen : IntermediateField.adjoin F ((F1 : Set N) ∪ Set.range w) = ⊤)
    {σ σ' : N ≃ₐ[F] N} (hσ : IsInertiaOfExtension NN σ) (hσ' : IsInertiaOfExtension NN σ')
    (hres : σ.restrictNormal F1 = σ'.restrictNormal F1) : σ = σ' := by
  refine algEquiv_eq_of_eqOn_adjoin_eq_top hgen fun x hx => ?_
  rcases hx with hx | ⟨i, rfl⟩
  · have h1 : ((σ.restrictNormal F1 ⟨x, hx⟩ : F1) : N) = σ x :=
      AlgEquiv.restrictNormal_commutes σ F1 ⟨x, hx⟩
    have h2 : ((σ'.restrictNormal F1 ⟨x, hx⟩ : F1) : N) = σ' x :=
      AlgEquiv.restrictNormal_commutes σ' F1 ⟨x, hx⟩
    rw [← h1, ← h2, hres]
  · rw [inertia_fixes_unit_root hσ hm1 hminv hm0 (hυ i) (hw i), inertia_fixes_unit_root hσ' hm1 hminv hm0 (hυ i) (hw i)]

theorem restrictNormal_surjective_on_inertia (hS : InertiaRestrictionSurjective.{u}) {τ : F1 ≃ₐ[F] F1}
    (hτ : IsInertiaOfSubextension NN F1 τ) : ∃ σ : N ≃ₐ[F] N, IsInertiaOfExtension NN σ ∧ σ.restrictNormal F1 = τ := by
  obtain ⟨σ, h1, h2⟩ := hS P F N F1 NN τ hτ
  exact ⟨σ, h2, h1⟩

theorem prod_inertia_character_eq_one_of_monomial_mem (hS : InertiaRestrictionSurjective.{u}) (hm1 : 1 ≤ m) (hminv : IsIntegral P ((m : N)⁻¹))
    (hm0 : (m : N) ≠ 0) (n w : Fin r → N) (hn : ∀ i, n i ∈ F1) (hn0 : ∀ i, n i ≠ 0)
    (υ : Fin r → P) (hυ : ∀ i, IsUnit (υ i)) (hw : ∀ i, w i ^ m = algebraMap P N (υ i))
    (hw0 : ∀ i, w i ≠ 0) (a : Fin r → ℤ)
    (hK : ∃ k : F, ∏ i, (n i * w i) ^ a i = algebraMap F N k)
    (τ : F1 ≃ₐ[F] F1) (hτ : IsInertiaOfSubextension NN F1 τ) :
    ∏ i, (((τ ⟨n i, hn i⟩ : F1) : N) / n i) ^ a i = 1 := by
  obtain ⟨σ, hσ, hres⟩ := restrictNormal_surjective_on_inertia F1 hS hτ
  obtain ⟨k, hk⟩ := hK
  have hfix : σ (∏ i, (n i * w i) ^ a i) = ∏ i, (n i * w i) ^ a i := by
    rw [hk, AlgEquiv.commutes]
  have hne : ∏ i, (n i * w i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (mul_ne_zero (hn0 i) (hw0 i))
  have hq : ∏ i, (σ (n i * w i) / (n i * w i)) ^ a i = 1 := by
    calc ∏ i, (σ (n i * w i) / (n i * w i)) ^ a i
        = (∏ i, σ (n i * w i) ^ a i) / ∏ i, (n i * w i) ^ a i := by
          simp only [div_zpow, Finset.prod_div_distrib]
      _ = σ (∏ i, (n i * w i) ^ a i) / ∏ i, (n i * w i) ^ a i := by
          rw [_root_.map_prod]; simp only [map_zpow₀]
      _ = 1 := by rw [hfix, div_self hne]
  rw [← hq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [inertia_ratio_mul_unit_root hσ hm1 hminv hm0 (hυ i) (hw i) (hw0 i), ← hres]
  rw [show ((σ.restrictNormal F1 ⟨n i, hn i⟩ : F1) : N) = σ (n i) from
    AlgEquiv.restrictNormal_commutes σ F1 ⟨n i, hn i⟩]

end Foliation.Curves.LocalToGlobal
