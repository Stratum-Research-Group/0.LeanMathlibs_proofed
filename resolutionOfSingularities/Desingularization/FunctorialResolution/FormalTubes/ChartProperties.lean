import Desingularization.FunctorialResolution.FormalTubes.AmbientChartConditions
import Desingularization.FunctorialResolution.FormalTubes.NonZeroDivisors
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes

section

lemma integrallyClosedAlongParameter_of_integrallyClosed {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
    (hinj : Function.Injective (algebraMap K L))
    (hcl : ∀ x : L, IsIntegral K x → ∃ y : K, algebraMap K L y = x)
    (t : K) (ht : IsUnit (algebraMap K L t)) : IntegrallyClosedAtParameter t := by
  intro b j n c heq
  set v : L := ((ht.unit⁻¹ : Lˣ) : L) with hv
  have htv : algebraMap K L t * v = 1 := ht.mul_val_inv
  have e1 : ∀ m : ℕ, algebraMap K L t ^ m * v ^ m = 1 := fun m => by rw [← mul_pow, htv, one_pow]
  set x : L := algebraMap K L b * v ^ j with hx
  set q : K[X] := ∑ i : Fin n, C (c i) * X ^ (n - 1 - i.1) with hq
  have hqdeg : q.degree < n := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    have hlt : n - 1 - i.1 < n := by omega
    exact Nat.cast_lt.2 hlt
  have hmon : (X ^ n + q).Monic := Polynomial.monic_X_pow_add hqdeg
  have heqL : algebraMap K L t ^ (j * n) *
      (x ^ n + ∑ i : Fin n, algebraMap K L (c i) * x ^ (n - 1 - i.1)) = 0 := by
    have h0 := congrArg (algebraMap K L) heq
    rw [map_zero, map_add, map_sum, map_pow] at h0
    rw [← h0, mul_add, Finset.mul_sum]
    congr 1
    · rw [hx, mul_pow, ← pow_mul, mul_comm j n]
      linear_combination (algebraMap K L b ^ n) * e1 (n * j)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hn : j * n = j * (n - 1 - i.1) + j * (i.1 + 1) := by
        rw [← mul_add]; congr 1; omega
      rw [map_mul, map_mul, map_pow, map_pow, hn, pow_add, hx, mul_pow, ← pow_mul]
      linear_combination (algebraMap K L (c i) * algebraMap K L t ^ (j * (i.1 + 1)) *
        algebraMap K L b ^ (n - 1 - i.1)) * e1 (j * (n - 1 - i.1))
  have hPx : x ^ n + ∑ i : Fin n, algebraMap K L (c i) * x ^ (n - 1 - i.1) = 0 :=
    (ht.pow _).mul_right_eq_zero.1 heqL
  have hint : IsIntegral K x := by
    refine ⟨X ^ n + q, hmon, ?_⟩
    rw [eval₂_add, eval₂_X_pow, hq, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    exact hPx
  obtain ⟨y, hy⟩ := hcl x hint
  refine ⟨y, hinj ?_⟩
  rw [map_mul, map_pow, hy, hx]
  linear_combination (-(algebraMap K L b)) * e1 j

lemma exists_integralClosure_of_isIntegral {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] (S : Subalgebra R L) (x : L)
    (hx : IsIntegral ((integralClosure S L).restrictScalars R) x) :
    ∃ y : (integralClosure S L).restrictScalars R, algebraMap _ L y = x := by
  have hx' : IsIntegral (integralClosure S L) x := hx
  let C := integralClosure S L
  letI aSC : Algebra S C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  let aSL : Algebra S L := inferInstance
  letI : @IsScalarTower S C L aSC.toSMul aCL.toSMul aSL.toSMul :=
    @IsScalarTower.of_algebraMap_eq S C L S.toCommSemiring C.toCommSemiring inferInstance
      aSC aCL aSL (fun _ => rfl)
  letI : Algebra.IsIntegral S C := integralClosure.algebraIsIntegral
  exact ⟨⟨x, isIntegral_trans (R := S) (A := C) x hx'⟩, rfl⟩

end

section

theorem jacobianChartProperties : AmbientChartProperties.{u} := by
  intro k B _ _ _ F A _ _ E N M₄ M δ
  set u : Localization.Away (E.parameter * δ) := IsLocalization.Away.invSelf (E.parameter * δ) with hu
  have hTu : algebraMap A (Localization.Away (E.parameter * δ)) E.parameter * algebraMap A _ δ * u = 1 := by
    rw [← map_mul]; exact IsLocalization.Away.mul_invSelf _
  have e1 : ∀ m : ℕ, (algebraMap A (Localization.Away (E.parameter * δ)) E.parameter * algebraMap A _ δ * u) ^ m = 1 :=
    fun m => by rw [hTu, one_pow]
  have hT : IsUnit (algebraMap A (Localization.Away (E.parameter * δ)) E.parameter) := by
    have hu' : IsUnit (algebraMap A (Localization.Away (E.parameter * δ)) (E.parameter * δ)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul] at hu'
    exact isUnit_of_mul_isUnit_left hu'
  have key : ∀ (S : Subalgebra A (Localization.Away (E.parameter * δ))) (x : Localization.Away (E.parameter * δ)), x ∈ S →
      x ∈ integralClosure S (Localization.Away (E.parameter * δ)) :=
    fun S x hS => (integralClosure S _).algebraMap_mem ⟨x, hS⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_nonZeroDivisors_of_isUnit_coe _ _ hT
  · refine integrallyClosedAlongParameter_of_integrallyClosed Subtype.val_injective (fun x hx => ?_) _ hT
    unfold EtaleCoordinateChart.ambientChart at hx ⊢
    exact exists_integralClosure_of_isIntegral _ x hx
  · intro a ha
    set x : Localization.Away (E.parameter * δ) := algebraMap A _ (a * δ ^ M₄) * u ^ M₄ with hx
    have hxm : x ∈ E.ambientChart N M₄ M δ := by
      simp only [EtaleCoordinateChart.ambientChart, Subalgebra.mem_restrictScalars]
      exact key _ _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, ha, rfl⟩)))
    refine ⟨⟨x, hxm⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, hx, map_mul, map_pow]
    linear_combination (-(algebraMap A (Localization.Away (E.parameter * δ)) a)) * e1 M₄
  · intro a ha
    set x : Localization.Away (E.parameter * δ) := algebraMap A _ (a * E.parameter) * u with hx
    have hxm : x ∈ E.ambientChart N M₄ M δ := by
      simp only [EtaleCoordinateChart.ambientChart, Subalgebra.mem_restrictScalars]
      exact key _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨_, ha, rfl⟩)))
    refine ⟨⟨x, hxm⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hx, map_mul]
    linear_combination (-(algebraMap A (Localization.Away (E.parameter * δ)) a)) * hTu
  · intro a ha
    set x : Localization.Away (E.parameter * δ) := algebraMap A _ (a * E.parameter * δ ^ M) * u ^ (M + 1) with hx
    have hxm : x ∈ E.ambientChart N M₄ M δ := by
      simp only [EtaleCoordinateChart.ambientChart, Subalgebra.mem_restrictScalars]
      exact key _ _ (Algebra.subset_adjoin (Or.inr ⟨_, ha, rfl⟩))
    refine ⟨⟨x, hxm⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, hx, map_mul, map_pow]
    linear_combination (-(algebraMap A (Localization.Away (E.parameter * δ)) a)) * e1 (M + 1)
  · intro b
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (E.parameter * δ)) (b : Localization.Away (E.parameter * δ))
    obtain ⟨m, hm⟩ := s.2
    refine ⟨a, m, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    simp only at hm
    rw [← map_pow, hm]
    exact (mul_comm _ _).trans hs

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem fittingChartProperties : FittingChartProperties.{u} := by
  intro k B _ _ _ F A _ _ E δ
  set u : Localization.Away (F.parameter * E.restriction δ) := IsLocalization.Away.invSelf (F.parameter * E.restriction δ) with hu
  have hTu : algebraMap B (Localization.Away (F.parameter * E.restriction δ)) F.parameter * algebraMap B _ (E.restriction δ) * u = 1 := by
    rw [← map_mul]; exact IsLocalization.Away.mul_invSelf _
  have hT : IsUnit (algebraMap B (Localization.Away (F.parameter * E.restriction δ)) F.parameter) := by
    have hu' : IsUnit (algebraMap B (Localization.Away (F.parameter * E.restriction δ)) (F.parameter * E.restriction δ)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul] at hu'
    exact isUnit_of_mul_isUnit_left hu'
  have key : ∀ (S : Subalgebra B (Localization.Away (F.parameter * E.restriction δ))) (x : Localization.Away (F.parameter * E.restriction δ)),
      x ∈ S → x ∈ integralClosure S (Localization.Away (F.parameter * E.restriction δ)) :=
    fun S x hS => (integralClosure S _).algebraMap_mem ⟨x, hS⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    set x : Localization.Away (F.parameter * E.restriction δ) := algebraMap B _ (f * F.parameter) * u with hx
    have hxm : x ∈ E.fittingChart δ := by
      simp only [EtaleCoordinateChart.fittingChart, Subalgebra.mem_restrictScalars]
      exact key _ _ (Algebra.subset_adjoin ⟨_, hf, rfl⟩)
    refine ⟨⟨x, hxm⟩, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, hx, map_mul]
    linear_combination (-(algebraMap B (Localization.Away (F.parameter * E.restriction δ)) f)) * hTu
  · intro a
    obtain ⟨⟨b, s⟩, hs⟩ :=
      IsLocalization.surj (Submonoid.powers (F.parameter * E.restriction δ)) (a : Localization.Away (F.parameter * E.restriction δ))
    obtain ⟨m, hm⟩ := s.2
    refine ⟨b, m, Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
    simp only at hm
    rw [← map_pow, hm]
    exact (mul_comm _ _).trans hs
  · rw [E.restriction_parameter]
    exact mvPolynomial_C_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_isUnit_coe _ _ hT)
  · rw [E.restriction_parameter]
    refine integrallyClosedAlongParameter_of_integrallyClosed (L := MvPolynomial (Fin E.codim) (Localization.Away (F.parameter * E.restriction δ)))
      (MvPolynomial.map_injective _ Subtype.val_injective) (fun x hx => ?_) _ ?_
    · have hc : ∀ n, IsIntegral (E.fittingChart δ) (x.coeff n) := MvPolynomial.isIntegral_iff_isIntegral_coeff.1 hx
      have hr : x ∈ Set.range (MvPolynomial.map (algebraMap (E.fittingChart δ) (Localization.Away (F.parameter * E.restriction δ)))) := by
        refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z hz => ?_
        obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
        have hcn := hc n
        unfold EtaleCoordinateChart.fittingChart at hcn ⊢
        obtain ⟨y, hy⟩ := exists_integralClosure_of_isIntegral _ _ hcn
        exact ⟨y, hy⟩
      obtain ⟨y, hy⟩ := hr
      exact ⟨y, hy⟩
    · show IsUnit (MvPolynomial.map (algebraMap (E.fittingChart δ) (Localization.Away (F.parameter * E.restriction δ)))
        (MvPolynomial.C (algebraMap B (E.fittingChart δ) F.parameter)))
      rw [MvPolynomial.map_C]
      exact hT.map MvPolynomial.C

end

end Desingularization.FunctorialResolution.FormalTubes
