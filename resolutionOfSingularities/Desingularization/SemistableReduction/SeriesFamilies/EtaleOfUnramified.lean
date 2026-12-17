import Desingularization.SemistableReduction.SeriesFamilies.LocalizationAway
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CarrierOfBirationalCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (e : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin e) A) := by
  induction e with
  | zero =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ e ih =>
    have := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A e).symm.toRingEquiv

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem injective_of_eq_comp_injective {A : Subalgebra k K} {N : ℕ} (B : Subalgebra k (MvPowerSeries (Fin N) K))
    (t : MvPolynomial (Fin N) A →+* B) (φ : MvPowerSeries (Fin N) K →+* MvPowerSeries (Fin N) K)
    (hφ : Function.Injective φ) (hX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin N) K) = φ (X i))
    (hC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries (Fin N) K) = φ (C (a : K))) : Function.Injective t := by
  have e : B.val.toRingHom.comp t =
      φ.comp ((MvPolynomial.coeToMvPowerSeries.ringHom).comp (MvPolynomial.map (algebraMap A K))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hC]
    · intro i
      simp [hX]
  intro x y hxy
  have h1 : (B.val.toRingHom.comp t) x = (B.val.toRingHom.comp t) y := by simp [hxy]
  rw [e] at h1
  exact MvPolynomial.map_injective (algebraMap A K) Subtype.val_injective
    (MvPolynomial.coe_injective _ _ (hφ h1))

theorem etale_of_injective_formallyUnramified_finiteType (hU : BirationalAlgebra.LogCharts.EtaleOfFormallyUnramifiedOverNormalDomain.{u}) (A : Subalgebra k K) [IsNoetherianRing A] [IsIntegrallyClosed A]
    {N : ℕ} (B : Subalgebra k (MvPowerSeries (Fin N) K)) (t : MvPolynomial (Fin N) A →+* B)
    (hi : Function.Injective t) (hu : t.FormallyUnramified) (hf : t.FiniteType) : t.Etale := by
  let _ := t.toAlgebra
  have := isIntegrallyClosed_mvPolynomial A N
  have : IsDomain (MvPowerSeries (Fin N) K) := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType (MvPolynomial (Fin N) A) B := hf
  exact hU (MvPolynomial (Fin N) A) B hi hu

theorem exists_finset_generating_with_variables {A : Subalgebra k K} {N : ℕ} [Algebra.FiniteType k A] (τ : SeriesAlgHom k K (Fin N))
    (B : Subalgebra k (MvPowerSeries (Fin N) K)) (t : MvPolynomial (Fin N) A →+* B)
    (hX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin N) K) = X i)
    (hC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries (Fin N) K) = τ a)
    (hf : t.FiniteType) : ∃ F : Finset (MvPowerSeries (Fin N) K), (∀ x ∈ F, x ∈ B) ∧
      ∀ Q : Subalgebra k (MvPowerSeries (Fin N) K), (∀ i, X i ∈ Q) → (∀ x ∈ F, x ∈ Q) → B ≤ Q := by
  classical
  obtain ⟨SA, hSA⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  let _ := t.toAlgebra
  obtain ⟨G, hG⟩ := (hf.out : (⊤ : Subalgebra (MvPolynomial (Fin N) A) B).FG)
  refine ⟨G.image (fun b : B => (b : MvPowerSeries (Fin N) K)) ∪ SA.image (fun a : A => τ (a : K)), ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨b, _, rfl⟩ | ⟨a, _, rfl⟩
    · exact b.2
    · rw [← hC]
      exact (t _).2
  · intro Q hQX hQF
    have hA : ∀ a : A, τ a ∈ Q := by
      intro a
      have h : (⊤ : Subalgebra k A) ≤ Subalgebra.comap (τ.comp A.val) Q := by
        rw [← hSA]
        refine Algebra.adjoin_le ?_
        intro a ha
        exact hQF _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a : A => τ (a : K)) ha))
      exact h trivial
    have hP : ∀ r : MvPolynomial (Fin N) A, (t r : MvPowerSeries (Fin N) K) ∈ Q := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a =>
        rw [hC]
        exact hA a
      | add p q hp hq =>
        rw [map_add, Subalgebra.coe_add]
        exact Q.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, Subalgebra.coe_mul, hX]
        exact Q.mul_mem hp (hQX i)
    have hall : ∀ y : B, y ∈ Algebra.adjoin (MvPolynomial (Fin N) A) (G : Set B) →
        (y : MvPowerSeries (Fin N) K) ∈ Q := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        exact hQF _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem (fun b : B => (b : MvPowerSeries (Fin N) K)) hy))
      | algebraMap r => exact hP r
      | add y z _ _ hy hz =>
        rw [Subalgebra.coe_add]
        exact Q.add_mem hy hz
      | mul y z _ _ hy hz =>
        rw [Subalgebra.coe_mul]
        exact Q.mul_mem hy hz
    intro x hx
    exact hall ⟨x, hx⟩ (by rw [hG]; trivial)

theorem exists_constantCoeff_eq_one_mul_mem_of_finset (hF : DenominatorsAlongUnitSection k) {A : Subalgebra k K} {N : ℕ} [IsNoetherianRing A] (τ : SeriesAlgHom k K (Fin N))
    (B B' : Subalgebra k (MvPowerSeries (Fin N) K)) (t : MvPolynomial (Fin N) A →+* B) (hm : IsDeformation τ)
    (hk : PreservesCoeffs τ A) (hv : IsStructureMapVia τ A B t) (he : t.Etale) (hB' : ∀ x ∈ B', HasCoeffsIn (A : Set K) x)
    (hden : ∀ b ∈ B', ∃ n ∈ B, ∃ d ∈ B, d ≠ 0 ∧ d * b = n) (F : Finset (MvPowerSeries (Fin N) K))
    (hF' : ∀ x ∈ F, x ∈ B') : ∃ e ∈ B, constantCoeff e = 1 ∧ ∀ x ∈ F, e * x ∈ B := by
  have H : ∀ x : MvPowerSeries (Fin N) K, ∃ h ∈ B, constantCoeff h = 1 ∧ (x ∈ B' → h * x ∈ B) := by
    intro x
    by_cases hx : x ∈ B'
    · obtain ⟨n, hn, d, hd, hd0, hdn⟩ := hden x hx
      obtain ⟨h, hh, h1, hhx⟩ := hF τ A B t hm ‹_› hk hv he d hd n hn x hd0 (hB' x hx) hdn
      exact ⟨h, hh, h1, fun _ => hhx⟩
    · exact ⟨1, B.one_mem, map_one _, fun h => absurd h hx⟩
  choose h hh h1 hhx using H
  classical
  refine ⟨∏ x ∈ F, h x, prod_mem fun x _ => hh x, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun x _ => h1 x
  · intro x hx
    rw [← Finset.mul_prod_erase F h hx, mul_comm (h x), mul_assoc]
    exact B.mul_mem (prod_mem fun y _ => hh y) (hhx x (hF' x hx))

theorem exists_constantCoeff_eq_one_pow_mul_mem (hF : DenominatorsAlongUnitSection k) {A : Subalgebra k K} {N : ℕ} [IsNoetherianRing A] [Algebra.FiniteType k A]
    (τ τ' : SeriesAlgHom k K (Fin N)) (B B' : Subalgebra k (MvPowerSeries (Fin N) K)) (t : MvPolynomial (Fin N) A →+* B)
    (t' : MvPolynomial (Fin N) A →+* B') (hm : IsDeformation τ) (hk : PreservesCoeffs τ A) (hv : IsStructureMapVia τ A B t) (he : t.Etale)
    (hv' : IsStructureMapVia τ' A B' t') (hf' : t'.FiniteType) (hden : ∀ b ∈ B', ∃ n ∈ B, ∃ d ∈ B, d ≠ 0 ∧ d * b = n) :
    ∃ e ∈ B, constantCoeff e = 1 ∧ ∀ x ∈ B', ∃ m : ℕ, e ^ m * x ∈ B := by
  obtain ⟨F, hFB, hFQ⟩ := exists_finset_generating_with_variables τ' B' t' hv'.2.1 hv'.2.2 hf'
  obtain ⟨e, heB, he1, heF⟩ := exists_constantCoeff_eq_one_mul_mem_of_finset hF τ B B' t hm hk hv he hv'.1 hden F hFB
  refine ⟨e, heB, he1, fun x hx =>
    (hFQ (localizationAway B e heB) (fun i => le_localizationAway ?_) (fun x hx => ⟨1, by simpa using heF x hx⟩)) hx⟩
  rw [← hv.2.1 i]
  exact (t _).2
end
end Desingularization.SemistableReduction.BallFamilies.CarrierOfBirationalCharts
