import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.RegularityConditions
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
import Desingularization.FunctorialResolution.FormalTubes.CompletionModPower
import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open MvPolynomial

section

lemma mem_nonZeroDivisors_of_forall_mul_eq_zero {R : Type u} [CommRing R] (r : R) (h : ∀ x, x * r = 0 → x = 0) : r ∈ nonZeroDivisors R := by
  exact mem_nonZeroDivisors_iff_right.mpr h

lemma mem_nonZeroDivisors_of_isUnit_coe {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] (S : Subalgebra R L) (s : S)
    (hs : IsUnit (s : L)) : s ∈ nonZeroDivisors S := by
  refine mem_nonZeroDivisors_of_forall_mul_eq_zero s fun x hx => ?_
  have h1 : ((x * s : S) : L) = 0 := by rw [hx]; rfl
  rw [Subalgebra.coe_mul] at h1
  apply Subtype.ext
  rw [(IsUnit.mul_left_eq_zero hs).mp h1]
  rfl

lemma mvPolynomial_C_mem_nonZeroDivisors {R : Type u} [CommRing R] {σ : Type*} (r : R) (hr : r ∈ nonZeroDivisors R) :
    (MvPolynomial.C r : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro p hp
  ext m
  have hm := congrArg (MvPolynomial.coeff m) hp
  rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply] at hm
  rw [MvPolynomial.coeff_zero_apply]
  exact (mem_nonZeroDivisors_iff_left.mp hr) _ hm

lemma algebraMap_mem_nonZeroDivisors_adicCompletion (S : Type u) [CommRing S] [IsNoetherianRing S] (t : S) (ht : t ∈ nonZeroDivisors S) :
    algebraMap S (ParameterCompletion S t) t ∈ nonZeroDivisors (ParameterCompletion S t) := by
  have reg : IsSMulRegular S t := Module.Flat.isSMulRegular_of_nonZeroDivisors ht
  have h2 : IsSMulRegular (AdicCompletion (Ideal.span {t}) S)
      (algebraMap S (AdicCompletion (Ideal.span {t}) S) t) := reg.of_flat
  rw [mem_nonZeroDivisors_iff_left]
  intro x hx
  apply h2
  change _ * x = _ * 0
  rw [hx, mul_zero]

lemma adicCompletion_eq_zero_of_mem_span_pow (S : Type u) [CommRing S] (t : S) (x : ParameterCompletion S t)
    (hx : ∀ n : ℕ, x ∈ Ideal.span {algebraMap S (ParameterCompletion S t) t ^ n}) : x = 0 := by
  change AdicCompletion (Ideal.span {t}) S at x
  apply IsHausdorff.haus' (I := Ideal.span {t}) x
  intro n
  rw [SModEq.zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hx n)
  rw [← hc, ← map_pow, mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n) Submodule.mem_top

end

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

lemma EtaleCoordinateChart.algebraMap_T_mem_nonZeroDivisors_sourceChart (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) :
    algebraMap A (E.ambientChartAt N M₄ M g J) E.parameter ∈ nonZeroDivisors (E.ambientChartAt N M₄ M g J) := by
  apply mem_nonZeroDivisors_of_isUnit_coe
  show IsUnit (algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) E.parameter)
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (E.parameter * E.jacobianDet g J))
    (E.parameter * E.jacobianDet g J)
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma EtaleCoordinateChart.algebraMap_T_mem_nonZeroDivisors_targetChart (E : EtaleCoordinateChart F A) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) :
    algebraMap B (E.fittingChartAt g J) F.parameter ∈ nonZeroDivisors (E.fittingChartAt g J) := by
  apply mem_nonZeroDivisors_of_isUnit_coe
  show IsUnit (algebraMap B (Localization.Away (F.parameter * E.restriction (E.jacobianDet g J))) F.parameter)
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (F.parameter * E.restriction (E.jacobianDet g J)))
    (F.parameter * E.restriction (E.jacobianDet g J))
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma EtaleCoordinateChart.exists_delta_mul_eq_T_pow_succ (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords) :
    ∃ w : E.ambientChartAt N M₄ M g J, algebraMap A _ (E.jacobianDet g J) * w = algebraMap A _ (E.parameter ^ (F.fittingExponent + 1)) := by
  have hj : E.parameter ^ (F.fittingExponent + 1) ∈ E.jacobianIdeal N := by
    unfold EtaleCoordinateChart.jacobianIdeal
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hmem : algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J))
      (E.parameter ^ (F.fittingExponent + 1) * E.parameter) *
      IsLocalization.Away.invSelf (E.parameter * E.jacobianDet g J) ∈ E.ambientChartAt N M₄ M g J := by
    unfold EtaleCoordinateChart.ambientChartAt EtaleCoordinateChart.ambientChart
    dsimp only
    rw [Subalgebra.mem_restrictScalars]
    have key : ∀ (S : Subalgebra A (Localization.Away (E.parameter * E.jacobianDet g J))) (x)
        (hx : x ∈ S), x ∈ integralClosure S (Localization.Away (E.parameter * E.jacobianDet g J)) :=
      fun S x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : S))
    apply key
    apply Algebra.subset_adjoin
    exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  show algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) (E.jacobianDet g J) *
      (algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J))
        (E.parameter ^ (F.fittingExponent + 1) * E.parameter) *
        IsLocalization.Away.invSelf (E.parameter * E.jacobianDet g J)) =
      algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) (E.parameter ^ (F.fittingExponent + 1))
  have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (E.parameter * E.jacobianDet g J))
    (E.parameter * E.jacobianDet g J)
  rw [map_mul] at h1
  rw [map_mul]
  calc _ = algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) (E.parameter ^ (F.fittingExponent + 1)) *
        (algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) E.parameter *
          algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) (E.jacobianDet g J) *
          IsLocalization.Away.invSelf (E.parameter * E.jacobianDet g J)) := by ring
    _ = _ := by rw [h1, mul_one]

private lemma chartParameter_mem_nonZeroDivisors_aux (E : EtaleCoordinateChart F A) (g : Fin E.codim → A)
    (J : Fin E.codim ↪ Fin E.numCoords) :
    E.chartParameter g J ∈ nonZeroDivisors (E.chartPolynomials g J) := by
  unfold EtaleCoordinateChart.chartParameter EtaleCoordinateChart.chartPolynomials
  show (MvPolynomial.C (algebraMap B (E.fittingChartAt g J) (E.restriction E.parameter)) :
    MvPolynomial (Fin E.codim) (E.fittingChartAt g J)) ∈ _
  rw [E.restriction_parameter]
  exact mvPolynomial_C_mem_nonZeroDivisors _ (E.algebraMap_T_mem_nonZeroDivisors_targetChart g J)

theorem eq_of_isTheta (E : EtaleCoordinateChart F A) (N M₄ M : ℕ) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords)
    [IsNoetherianRing (E.fittingChartAt g J)]
    (θ θ' : E.ambientChartAt N M₄ M g J →+* E.completedChartPolynomials g J) (h : E.IsTaylorShift N M₄ M g J θ) (h' : E.IsTaylorShift N M₄ M g J θ') :
    θ = θ' := by
  classical
  unfold EtaleCoordinateChart.IsTaylorShift at h h'
  obtain ⟨hk, hT, hJ, hR, hP⟩ := h
  obtain ⟨hk', hT', hJ', hR', hP'⟩ := h'
  haveI : IsNoetherianRing (E.chartPolynomials g J) := by
    unfold EtaleCoordinateChart.chartPolynomials; infer_instance
  have ht0 := chartParameter_mem_nonZeroDivisors_aux E g J
  have ht := algebraMap_mem_nonZeroDivisors_adicCompletion _ _ ht0
  
  have hA : θ.comp (algebraMap A _) = θ'.comp (algebraMap A _) := by
    letI instkC : Algebra k (E.completedChartPolynomials g J) :=
      (((algebraMap (E.chartPolynomials g J) (ParameterCompletion (E.chartPolynomials g J)
        (E.chartParameter g J))).comp (E.constantMap g J)).comp (algebraMap k A)).toAlgebra
    let φ₁ : A →ₐ[k] E.completedChartPolynomials g J := ⟨θ.comp (algebraMap A _), hk⟩
    let φ₂ : A →ₐ[k] E.completedChartPolynomials g J := ⟨θ'.comp (algebraMap A _), hk'⟩
    have hU : @Algebra.FormallyUnramified (MvPolynomial (Fin (E.numCoords + 1)) k) A _ _
        (MvPolynomial.aeval (R := k) (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra := by
      letI := (MvPolynomial.aeval (R := k) (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra
      haveI : Algebra.Etale (MvPolynomial (Fin (E.numCoords + 1)) k) A := E.etale_coordinates
      infer_instance
    have hf : ∀ i, φ₂ ((Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A) i) =
        φ₁ ((Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A) i) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · show θ'.comp (algebraMap A _) E.parameter = θ.comp (algebraMap A _) E.parameter
        rw [hT, hT']
      · show θ'.comp (algebraMap A _) (E.coord j) = θ.comp (algebraMap A _) (E.coord j)
        by_cases hj : j ∈ Set.range J
        · obtain ⟨j', rfl⟩ := hj
          rw [hJ j', hJ' j']
        · rw [hR j hj, hR' j hj]
    refine RingHom.ext fun a => sub_eq_zero.mp
      (adicCompletion_eq_zero_of_mem_span_pow _ _ _ fun n => ?_)
    have key := algHom_eq_of_formallyUnramified (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)
      (fun i => φ₁ ((Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A) i)) hU
      (Ideal.span {algebraMap (E.chartPolynomials g J) (ParameterCompletion (E.chartPolynomials g J)
        (E.chartParameter g J)) (E.chartParameter g J) ^ n})
      (Ideal.span {algebraMap (E.chartPolynomials g J) (ParameterCompletion (E.chartPolynomials g J)
        (E.chartParameter g J)) (E.chartParameter g J)}) n
      (le_of_eq (Ideal.span_singleton_pow _ n))
      ((Ideal.Quotient.mkₐ k _).comp φ₁) ((Ideal.Quotient.mkₐ k _).comp φ₂)
      (fun i => rfl) (fun i => by simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hf i])
      (fun x => by
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← RingHom.map_sub]
        apply Ideal.mem_map_of_mem
        have e : φ₁ x - φ₂ x = (θ.comp (algebraMap A _) x - (algebraMap _ _).comp (E.constantMap g J) x) -
            (θ'.comp (algebraMap A _) x - (algebraMap _ _).comp (E.constantMap g J) x) := by
          simp only [sub_sub_sub_cancel_right]; rfl
        rw [e]
        exact Ideal.sub_mem _ (hP x) (hP' x))
    have := congrArg (fun φ => φ a) key
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq.mp this
  
  obtain ⟨w, hw⟩ := E.exists_delta_mul_eq_T_pow_succ N M₄ M g J
  have hTA : θ (algebraMap A _ E.parameter) ∈ nonZeroDivisors (E.completedChartPolynomials g J) := by
    have := hT
    simp only [RingHom.comp_apply] at this
    rw [this]; exact ht
  have hδ : θ (algebraMap A _ (E.jacobianDet g J)) ∈ nonZeroDivisors (E.completedChartPolynomials g J) := by
    have hw' := congrArg θ hw
    rw [map_mul, map_pow, map_pow] at hw'
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply (mem_nonZeroDivisors_iff_right.mp (pow_mem hTA (F.fittingExponent + 1))) x
    rw [← hw', ← mul_assoc, hx, zero_mul]
  have hs : θ (algebraMap A _ (E.parameter * E.jacobianDet g J)) ∈
      nonZeroDivisors (E.completedChartPolynomials g J) := by
    rw [map_mul, map_mul]; exact mul_mem hTA hδ
  
  refine RingHom.ext fun x => ?_
  obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj (Submonoid.powers (E.parameter * E.jacobianDet g J))
    (x : Localization.Away (E.parameter * E.jacobianDet g J))
  obtain ⟨n, hn⟩ := s.2
  have hx : algebraMap A (E.ambientChartAt N M₄ M g J) (s : A) * x = algebraMap A _ a := by
    apply Subtype.ext
    show algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) (s : A) * (x : _) =
      algebraMap A (Localization.Away (E.parameter * E.jacobianDet g J)) a
    exact (mul_comm _ _).trans hsx
  have hsn : θ (algebraMap A (E.ambientChartAt N M₄ M g J) (s : A)) ∈
      nonZeroDivisors (E.completedChartPolynomials g J) := by
    rw [← hn, map_pow, map_pow]; exact pow_mem hs n
  have hsA : θ (algebraMap A (E.ambientChartAt N M₄ M g J) (s : A)) =
      θ' (algebraMap A (E.ambientChartAt N M₄ M g J) (s : A)) := congrArg (fun φ => φ (s : A)) hA
  have haA : θ (algebraMap A (E.ambientChartAt N M₄ M g J) a) =
      θ' (algebraMap A (E.ambientChartAt N M₄ M g J) a) := congrArg (fun φ => φ a) hA
  rw [← sub_eq_zero]
  apply (mem_nonZeroDivisors_iff_left.mp hsn)
  rw [mul_sub, ← map_mul, hsA, ← map_mul, hx, haA, sub_self]

end

theorem tube_step_four_of_step_three {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) (M₄ M N : ℕ) (hT3 : AmbientChartCompletionComparison E M₄ M N) (hBF : BlowupRegularityFormalInvariance.{u})
    (hBP : BlowupRegularityPolynomialInvariance.{u}) (hHM : ParameterCompletionModPow.{u})
    (hNC : ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords),
      IsNoetherianRing (E.ambientChartAt N M₄ M g J) ∧ IsNoetherianRing (E.fittingChartAt g J)) (hHN : ParameterCompletionNoetherian.{u}) :
    ChartRegularityTransfer E M₄ M N := by
  intro g J hg θ hθ Jt J₁ m hJt hJ₁ hmap
  obtain ⟨hNa, hNf⟩ := hNC g J
  haveI := hNa
  haveI := hNf
  haveI hNP : IsNoetherianRing (E.chartPolynomials g J) := by
    unfold EtaleCoordinateChart.chartPolynomials; infer_instance
  haveI hNC' : IsNoetherianRing (E.completedChartPolynomials g J) := hHN _ _
  obtain ⟨θ₀, hθ₀, happ⟩ := hT3 g J hg
  have hθeq : θ = θ₀ := eq_of_isTheta E N M₄ M g J θ θ₀ hθ hθ₀
  subst hθeq
  have ht0 := chartParameter_mem_nonZeroDivisors_aux E g J
  have ht := algebraMap_mem_nonZeroDivisors_adicCompletion _ _ ht0
  have hT : θ (algebraMap A _ E.parameter) =
      algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J) := hθ.2.1
  
  have h1 := hBF (E.ambientChartAt N M₄ M g J) (E.completedChartPolynomials g J) θ
    (algebraMap A _ E.parameter) (E.algebraMap_T_mem_nonZeroDivisors_sourceChart N M₄ M g J)
    (by rw [hT]; exact ht) (fun n => by rw [hT]; exact happ n) Jt m hJt
  
  have hJC : E.chartParameter g J ^ m ∈ Ideal.map (MvPolynomial.C : _ →+* E.chartPolynomials g J) J₁ := by
    have e : E.chartParameter g J = MvPolynomial.C (algebraMap B (E.fittingChartAt g J) F.parameter) := by
      unfold EtaleCoordinateChart.chartParameter
      show MvPolynomial.C (algebraMap B (E.fittingChartAt g J) (E.restriction E.parameter)) = _
      rw [E.restriction_parameter]
    rw [e, ← map_pow]
    exact Ideal.mem_map_of_mem _ hJ₁
  have h2 := hBF (E.chartPolynomials g J) (E.completedChartPolynomials g J)
    (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)) (E.chartParameter g J) ht0 ht
    (fun n => hHM _ _ n) _ m hJC
  
  have h3 := hBP (E.fittingChartAt g J) E.codim (algebraMap B (E.fittingChartAt g J) F.parameter) J₁
  have e : E.chartParameter g J = MvPolynomial.C (algebraMap B (E.fittingChartAt g J) F.parameter) := by
    unfold EtaleCoordinateChart.chartParameter
    show MvPolynomial.C (algebraMap B (E.fittingChartAt g J) (E.restriction E.parameter)) = _
    rw [E.restriction_parameter]
  rw [h1, hmap, ← Ideal.map_map, hT, ← h2, h3, e]

end Desingularization.FunctorialResolution.FormalTubes
