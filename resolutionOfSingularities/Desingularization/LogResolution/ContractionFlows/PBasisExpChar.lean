import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar
open Desingularization.LogResolution.ThickLocalUniformization

section
variable {p : ℕ}

theorem isPBasis_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {t : ι → R} (h : IsPBasis p t) : IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h (e.symm f)
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · have h1 := congrArg e ha
    simp only [RingEquiv.apply_symm_apply, map_sum, map_mul, map_prod, map_pow] at h1
    exact h1
  · intro b hb
    have hb' : e.symm f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (e.symm (b I)) ^ p := by
      rw [hb]
      simp only [map_sum, map_mul, map_prod, map_pow, RingEquiv.symm_apply_apply]
    have h2 := hu _ hb'
    funext I
    have h3 := congrFun h2 I
    rw [← h3, RingEquiv.apply_symm_apply]

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {t : ι → R} (h : IsPBasis p t) : IsPBasis p (fun i => t (σ i)) := by
  let φ : (ι → Fin p) ≃ (ι' → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι → Fin p, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ p
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p := hb
    rw [hsum] at hb'
    have h2 := hu (fun I => b (φ I)) hb'
    funext I'
    rw [← h2]
    simp

theorem isPBasis_congr {q : ℕ} (hpq : p = q) {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ι → R} : IsPBasis p t ↔ IsPBasis q t := by
  subst hpq; exact Iff.rfl
end

theorem ringExpChar_eq_of_ringHom {K L : Type u} [Field K] [Field L] (f : K →+* L) :
    ringExpChar K = ringExpChar L := by
  have h : ringChar L = ringChar K := by
    haveI : CharP K (ringChar K) := ringChar.charP K
    haveI : CharP L (ringChar K) := (RingHom.charP_iff_charP f (ringChar K)).1 inferInstance
    exact ringChar.eq L (ringChar K)
  simp only [ringExpChar, h]

theorem isPBasis_iff_isPBasis_ringExpChar {K : Type u} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → K) :
    Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis τ ↔ IsPBasis (ringExpChar K) τ := Iff.rfl

theorem isPBasis_ringExpChar_ringEquiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L) {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : ι → K} (h : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis τ) : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis (fun i => e (τ i)) := by
  rw [isPBasis_iff_isPBasis_ringExpChar, ← isPBasis_congr (ringExpChar_eq_of_ringHom (e : K →+* L))]
  exact isPBasis_ringEquiv e h

theorem isPBasis_ringExpChar_comp_equiv {K : Type u} [Field K] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {τ : ι → K} (h : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis τ) : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis (fun i => τ (σ i)) :=
  isPBasis_comp_equiv σ h

theorem isPBasis_intermediateField_iff_isPBasis_ringExpChar {k K : Type u} [Field k] [Field K] [Algebra k K] (M : IntermediateField k K) {ι : Type}
    [Fintype ι] [DecidableEq ι] (τ : ι → M) :
    Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis τ ↔ IsPBasis (ringExpChar K) τ := by
  rw [isPBasis_iff_isPBasis_ringExpChar, isPBasis_congr (ringExpChar_eq_of_ringHom (algebraMap M K))]

end Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar
