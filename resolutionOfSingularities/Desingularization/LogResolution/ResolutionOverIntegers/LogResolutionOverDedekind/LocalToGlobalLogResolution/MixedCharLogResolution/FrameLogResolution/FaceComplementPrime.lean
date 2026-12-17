import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FreeFacetDual
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogChartFaceIsUnitFace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceIdeal

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  {R : Subalgebra k K} {π : IdealSheaf k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}

omit [IsNoetherianRing k] in
theorem exists_unitMonomial_eq_mul_monomial (C : LogCoordinates R (π R)) (t : Fin C.r → Fin r → ℤ) (φs : Fin C.r → ((Fin r → ℤ) →+ ℤ))
    (hCt : ∀ i, IsUnitIn R ((C.e i : K) / unitMonomial e (t i))) (hδ : ∀ i j, φs i (t j) = if i = j then 1 else 0)
    (hφsU : ∀ i, ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → φs i q = 0)
    (hdec : ∀ a ∈ Q, ∃ (c : Fin C.r → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn R (unitMonomial e f₁) ∧
      IsUnitIn R (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) (a : Fin r → ℤ) (ha : a ∈ Q) :
    ∃ (c : Fin C.r → ℕ) (u : K), IsUnitIn R u ∧ unitMonomial e a = u * monomial C.boundaryEquation c ∧ ∀ j, φs j a = c j := by
  obtain ⟨cc, f₁, f₂, hf₁Q, hf₂Q, hf₁, hf₂, hsum⟩ := hdec a ha
  have hr := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure.isUnitIn_unitMonomial_div_sum_nsmul e C.e t hCt cc
  have hCx : unitMonomial C.e (fun i => (cc i : ℤ)) = monomial C.boundaryEquation cc := MonomialDegreeIdeal.coe_prod_chartUnits_zpow C cc
  refine ⟨cc, unitMonomial e f₁ / unitMonomial e f₂ / (unitMonomial C.e (fun i => (cc i : ℤ)) / unitMonomial e (∑ i, cc i • t i)),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.isUnitIn_div hf₁ hf₂) hr, ?_, fun j => ?_⟩
  · rw [← hCx]
    have ha' : a = f₁ + ∑ i, cc i • t i - f₂ := by rw [← hsum]; abel
    have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero C.e (fun i => (cc i : ℤ))
    have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e (∑ i, cc i • t i)
    have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e f₂
    rw [ha', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_sub, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_add]; field_simp
  · have h := congrArg (φs j) hsum
    rw [map_add, map_add, hφsU j f₂ hf₂Q hf₂, hφsU j f₁ hf₁Q hf₁, map_sum] at h
    have e1 : ∑ i, φs j (cc i • t i) = (cc j : ℤ) := by
      simp only [map_nsmul, hδ]
      simp
    rw [e1] at h; linarith

theorem isPrime_span_faceComplementMonomials (hpt : IsChartPoint R) (C : LogCoordinates R (π R)) (hs : IsPositiveOrthant C) (t : Fin C.r → Fin r → ℤ)
    (φs : Fin C.r → ((Fin r → ℤ) →+ ℤ)) (hQR : ∀ a ∈ Q, unitMonomial e a ∈ R) (ht : ∀ i, t i ∈ Q)
    (hCt : ∀ i, IsUnitIn R ((C.e i : K) / unitMonomial e (t i))) (hδ : ∀ i j, φs i (t j) = if i = j then 1 else 0)
    (hφsU : ∀ i, ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → φs i q = 0)
    (hdec : ∀ a ∈ Q, ∃ (c : Fin C.r → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn R (unitMonomial e f₁) ∧
      IsUnitIn R (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) (i : Fin C.r) :
    (Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e (φs i)}).IsPrime ∧
      ∀ a ∈ Q, ∀ x : R, (x : K) = unitMonomial e a → x ∈ Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e (φs i)} →
        φs i a ≠ 0 := by
  classical
  have hx : ∀ j, C.boundaryEquation j ∈ R := MonomialDegreeIdeal.boundaryEquation_mem C hs
  have hxc : ∀ c, monomial C.boundaryEquation c ∈ R := fun c => Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (hx j) _
  let T : Set R := (fun j => (⟨C.boundaryEquation j, hx j⟩ : R)) '' {i}
  have hmemB : ∀ z : R, (z : K) ∈ boundaryStratumIdeal R C.boundaryEquation {i} ↔ z ∈ Ideal.span T := by
    intro z; rw [MonomialDegreeIdeal.boundaryStratumIdeal_eq_spanIn hx {i}]; exact MonomialDegreeIdeal.coe_mem_spanIn_iff _ z
  obtain ⟨-, hcolon, hprime⟩ := MonomialDegreeIdeal.monomialIdealIntersectColonPrime_of_isNoetherianRing k K π R C hpt hs
  obtain ⟨h1, hmul⟩ := hprime {i}
  have hJprime : (Ideal.span T).IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]; intro h; exact h1 ((hmemB 1).2 h)
    · intro z w hzw
      rcases hmul z z.2 w w.2 ((hmemB (z * w)).2 hzw) with h | h
      · exact Or.inl ((hmemB z).1 h)
      · exact Or.inr ((hmemB w).1 h)
  have hSpanEq : Ideal.span {x : R | (x : K) ∈ faceComplementMonomials Q e (φs i)} = Ideal.span T := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨a, ha, haF, hy⟩
      obtain ⟨c, u, hu, hea, hc⟩ := exists_unitMonomial_eq_mul_monomial C t φs hCt hδ hφsU hdec a ha
      have hci : c i ≠ 0 := by
        intro h0; apply haF; refine ⟨ha, ?_⟩; rw [hc i, h0]; rfl
      have hy' : y = ⟨u, hu.1⟩ * ⟨monomial C.boundaryEquation (c - Pi.single i 1), hxc _⟩ * ⟨C.boundaryEquation i, hx i⟩ := by
        apply Subtype.ext
        rw [hy, hea]
        show u * monomial C.boundaryEquation c = u * monomial C.boundaryEquation (c - Pi.single i 1) * C.boundaryEquation i
        conv_lhs => rw [eq_sub_single_add_single hci]
        rw [monomial_add, monomial_single]; ring
      rw [SetLike.mem_coe, hy']
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl, rfl⟩)
    · rw [Ideal.span_le]
      rintro y ⟨j, hj, rfl⟩
      rw [Set.mem_singleton_iff] at hj; subst hj
      have hti : unitMonomial e (t j) ∈ faceComplementMonomials Q e (φs j) := ⟨t j, ht j, fun h => by
        have h2 := h.2; rw [hδ j j, if_pos rfl] at h2; exact one_ne_zero h2, rfl⟩
      have hxe : (⟨C.boundaryEquation j, hx j⟩ : R) =
          ⟨(C.e j : K) / unitMonomial e (t j), (hCt j).1⟩ * ⟨unitMonomial e (t j), hQR _ (ht j)⟩ := by
        apply Subtype.ext
        show (C.e j : K) = (C.e j : K) / unitMonomial e (t j) * unitMonomial e (t j)
        rw [div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.unitMonomial_ne_zero e (t j))]
      show (⟨C.boundaryEquation j, hx j⟩ : R) ∈ _
      rw [hxe]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hti)
  refine ⟨hSpanEq ▸ hJprime, ?_⟩
  intro a ha x hxa hxI h0
  rw [hSpanEq] at hxI
  obtain ⟨c, u, hu, hea, hc⟩ := exists_unitMonomial_eq_mul_monomial C t φs hCt hδ hφsU hdec a ha
  have hci : c i = 0 := by have := hc i; rw [h0] at this; exact_mod_cast this.symm
  have hxcJ : (⟨monomial C.boundaryEquation c, hxc c⟩ : R) ∈ Ideal.span T := by
    have : (⟨monomial C.boundaryEquation c, hxc c⟩ : R) = ⟨u⁻¹, (isUnitIn_inv hu).1⟩ * x :=
      Subtype.ext (by
        show monomial C.boundaryEquation c = u⁻¹ * (x : K)
        rw [hxa, hea, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul])
    rw [this]; exact Ideal.mul_mem_left _ _ hxI
  have hxcB := (hmemB _).2 hxcJ
  let E : Set (Fin C.r → ℕ) := {b | ∃ j ∈ ({i} : Set (Fin C.r)), b j ≠ 0}
  have hEup : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E := fun a ⟨j, hj, haj⟩ b hab => ⟨j, hj, fun h0 => haj (Nat.le_zero.1 (h0 ▸ hab j))⟩
  have hBE : boundaryStratumIdeal R C.boundaryEquation {i} ⊆ monomialIdeal R C.boundaryEquation E := by
    unfold boundaryStratumIdeal monomialIdeal spanIn
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.subset_span ⟨Pi.single j 1, ⟨j, hj, by simp⟩, (monomial_single _ j).symm⟩
  have hEB : monomialIdeal R C.boundaryEquation E ⊆ boundaryStratumIdeal R C.boundaryEquation {i} := by
    unfold boundaryStratumIdeal monomialIdeal spanIn
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, ⟨j, hj, hbj⟩, rfl⟩
    rw [eq_sub_single_add_single hbj, monomial_add, monomial_single]
    exact mul_mem_spanIn (hxc _) (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hEc : {b | b + c ∈ E} = E := by
    ext b
    simp only [Set.mem_ofPred_eq, E, Pi.add_apply]
    constructor
    · rintro ⟨j, hj, h⟩
      refine ⟨j, hj, ?_⟩
      rw [Set.mem_singleton_iff] at hj; subst hj; omega
    · rintro ⟨j, hj, h⟩
      exact ⟨j, hj, by omega⟩
  have h1E : (1 : K) ∈ {f | f ∈ R ∧ monomial C.boundaryEquation c * f ∈ monomialIdeal R C.boundaryEquation E} :=
    ⟨R.one_mem, by rw [mul_one]; exact hBE hxcB⟩
  rw [hcolon E c hEup, hEc] at h1E
  exact h1 (hEB h1E)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartComponentsFacets
