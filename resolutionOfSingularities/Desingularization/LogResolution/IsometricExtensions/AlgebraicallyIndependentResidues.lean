import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.IsometricExtensions.ResidueRootLift
open MvPolynomial

namespace Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type*} [NormedField P] [IsUltrametricDist P]

def normLeOneSubring {K : Type*} [Field K] (φ : K →+* P) : Subring K where
  carrier := {a | ‖φ a‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *; exact norm_mul_le_one ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *; exact norm_add_le_one ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

noncomputable def toValuationSubring {K : Type*} [Field K] (φ : K →+* P) :
    normLeOneSubring φ →+* (NormedField.valuation (K := P)).valuationSubring :=
  (φ.comp (normLeOneSubring φ).subtype).codRestrict _ fun a => mem_valuationSubring_iff.2 a.2

lemma norm_eval₂_eq_one_of_coeff_eq_one {K : Type*} [Field K] (φ : K →+* P) {ι : Type*} (t : ι → P)
    (ht : ∀ i, ‖t i‖ ≤ 1) (hind : AlgebraicIndependent (residueFieldOfImage φ) (fun i => residue (t i)))
    (g : MvPolynomial ι (normLeOneSubring φ)) (I : ι →₀ ℕ) (hI : coeff I g = 1) :
    ‖eval₂ (φ.comp (normLeOneSubring φ).subtype) t g‖ = 1 := by
  let O := (NormedField.valuation (K := P)).valuationSubring
  let tO : ι → O := fun i => ⟨t i, mem_valuationSubring_iff.2 (ht i)⟩
  let e : O := eval₂ (toValuationSubring φ) tO g
  have he : (e : P) = eval₂ (φ.comp (normLeOneSubring φ).subtype) t g := by
    have := MvPolynomial.eval₂_comp_left (O.subtype) (toValuationSubring φ) tO g
    exact this
  let ρ : normLeOneSubring φ →+* residueFieldOfImage φ :=
    ((IsLocalRing.residue O).comp (toValuationSubring φ)).codRestrict (residueFieldOfImage φ) fun a =>
      ⟨a, a.2, by rw [residue_def a.2]; rfl⟩
  have hr : IsLocalRing.residue O e ≠ 0 := by
    have h1 := MvPolynomial.eval₂_comp_left (IsLocalRing.residue O) (toValuationSubring φ) tO g
    have h2 : (IsLocalRing.residue O).comp (toValuationSubring φ) = (residueFieldOfImage φ).subtype.comp ρ := by
      ext a; rfl
    have h3 : (IsLocalRing.residue O ∘ tO) = fun i => residue (t i) := by
      funext i; simp only [Function.comp_apply, tO]; rw [residue_def (ht i)]
    change IsLocalRing.residue O (eval₂ (toValuationSubring φ) tO g) ≠ 0
    rw [h1, h2, h3, ← eval₂_map]
    intro h0
    have := hind.eq_zero_of_aeval_eq_zero (map ρ g) h0
    have hc := congrArg (coeff I) this
    rw [coeff_map, hI, map_one, MvPolynomial.coeff_zero_apply] at hc
    exact one_ne_zero hc
  rw [← he]
  have hle := mem_valuationSubring_iff.1 e.2
  refine le_antisymm hle (not_lt.1 fun hlt => hr ?_)
  exact (residue_valuationSubring_eq_zero_iff e).2 hlt

lemma exists_norm_eval₂_eq_max_norm_coeff {K : Type*} [Field K] (φ : K →+* P) {ι : Type*} (t : ι → P)
    (ht : ∀ i, ‖t i‖ ≤ 1) (hind : AlgebraicIndependent (residueFieldOfImage φ) (fun i => residue (t i)))
    (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ I, ‖eval₂ φ t f‖ = ‖φ (coeff I f)‖ ∧ ∀ J, ‖φ (coeff J f)‖ ≤ ‖φ (coeff I f)‖ := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image f.support (fun J => ‖φ (coeff J f)‖)
    (Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty]))
  have hmax' : ∀ J, ‖φ (coeff J f)‖ ≤ ‖φ (coeff I f)‖ := fun J => by
    by_cases hJ : J ∈ f.support
    · exact hmax J hJ
    · rw [notMem_support_iff.1 hJ, map_zero, norm_zero]; exact norm_nonneg _
  refine ⟨I, ?_, hmax'⟩
  set c := coeff I f
  have hc : c ≠ 0 := mem_support_iff.1 hI
  have hpos : 0 < ‖φ c‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hc)
  let h := C c⁻¹ * f
  have hb : ∀ J, ‖φ (coeff J h)‖ ≤ 1 := fun J => by
    rw [coeff_C_mul, map_mul, norm_mul, map_inv₀, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax' J) hpos.le
  let g : MvPolynomial ι (normLeOneSubring φ) := ∑ J ∈ h.support, monomial J (⟨coeff J h, hb J⟩ : normLeOneSubring φ)
  have hmap : map (normLeOneSubring φ).subtype g = h := by
    simp only [g, map_sum, map_monomial]
    conv_rhs => rw [h.as_sum]
    rfl
  have hgI : coeff I g = 1 := Subtype.ext (by
    have := congrArg (coeff I) hmap
    rw [coeff_map] at this
    change ((coeff I g : normLeOneSubring φ) : K) = 1
    rw [← Subring.coe_subtype, this]
    simp only [h, coeff_C_mul]
    exact inv_mul_cancel₀ hc)
  have h1 := norm_eval₂_eq_one_of_coeff_eq_one φ t ht hind g I hgI
  rw [← eval₂_map, hmap] at h1
  have h2 : eval₂ φ t h = φ c⁻¹ * eval₂ φ t f := by
    simp only [h, eval₂_mul, eval₂_C]
  rw [h2, norm_mul, map_inv₀, norm_inv] at h1
  field_simp at h1
  linarith

lemma norm_eval₂_eq_of_algebraicIndependent_residue {K : Type*} [Field K] (φ₁ φ₂ : K →+* P) (h : ∀ a, ‖φ₁ a‖ = ‖φ₂ a‖) {ι : Type*}
    (t₁ t₂ : ι → P) (ht₁ : ∀ i, ‖t₁ i‖ ≤ 1) (ht₂ : ∀ i, ‖t₂ i‖ ≤ 1)
    (h₁ : AlgebraicIndependent (residueFieldOfImage φ₁) (fun i => residue (t₁ i)))
    (h₂ : AlgebraicIndependent (residueFieldOfImage φ₂) (fun i => residue (t₂ i))) (f : MvPolynomial ι K) :
    ‖eval₂ φ₁ t₁ f‖ = ‖eval₂ φ₂ t₂ f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨I₁, e₁, m₁⟩ := exists_norm_eval₂_eq_max_norm_coeff φ₁ t₁ ht₁ h₁ f hf
  obtain ⟨I₂, e₂, m₂⟩ := exists_norm_eval₂_eq_max_norm_coeff φ₂ t₂ ht₂ h₂ f hf
  rw [e₁, e₂]
  refine le_antisymm ?_ ?_
  · rw [h]; exact m₂ I₁
  · rw [← h]; exact m₁ I₂

end Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph
