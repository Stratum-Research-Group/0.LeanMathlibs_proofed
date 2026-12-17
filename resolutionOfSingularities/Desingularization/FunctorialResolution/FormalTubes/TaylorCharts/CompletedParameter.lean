import Desingularization.FunctorialResolution.FormalTubes.AmbientChartConditions
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.KaehlerMinors
universe u

open MvPolynomial

namespace Desingularization.FunctorialResolution.FormalTubes
namespace TaylorCharts

private noncomputable def firstOrderMap {k A S : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing S]
    [Algebra k S] {R : ℕ} (d : Fin R → Derivation k A A) (y₀ : A →ₐ[k] S) (z : Fin R → S) (J : Ideal S)
    (hJ : Ideal.span (Set.range z) ^ 2 ≤ J) : A →ₐ[k] S ⧸ J where
  toFun a := Ideal.Quotient.mk J (y₀ a + ∑ i, z i * y₀ (d i a))
  map_one' := by simp [Derivation.map_one_eq_zero]
  map_mul' a b := by
    rw [← map_mul, Ideal.Quotient.eq]
    apply hJ
    have h1 : ∑ i, z i * y₀ (d i (a * b)) = y₀ a * ∑ i, z i * y₀ (d i b) + y₀ b * ∑ i, z i * y₀ (d i a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring
    have h2 : y₀ (a * b) + ∑ i, z i * y₀ (d i (a * b)) - (y₀ a + ∑ i, z i * y₀ (d i a)) * (y₀ b + ∑ i, z i * y₀ (d i b)) =
        -((∑ i, z i * y₀ (d i a)) * ∑ i, z i * y₀ (d i b)) := by
      rw [map_mul, h1]
      ring
    rw [h2, Ideal.neg_mem_iff, pow_two]
    have hs : ∀ c : Fin R → S, ∑ i, z i * c i ∈ Ideal.span (Set.range z) := fun c =>
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    exact Ideal.mul_mem_mul (hs _) (hs _)
  map_zero' := by simp
  map_add' a b := by
    rw [← map_add]
    congr 1
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  commutes' r := by simp [Derivation.map_algebraMap, Ideal.Quotient.mk_algebraMap]

private lemma firstOrderMap_apply {k A S : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing S]
    [Algebra k S] {R : ℕ} (d : Fin R → Derivation k A A) (y₀ : A →ₐ[k] S) (z : Fin R → S) (J : Ideal S)
    (hJ : Ideal.span (Set.range z) ^ 2 ≤ J) (a : A) :
    firstOrderMap d y₀ z J hJ a = Ideal.Quotient.mk J (y₀ a + ∑ i, z i * y₀ (d i a)) := rfl

theorem taylor_expansion_etale {k A S : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing S] [Algebra k S]
    (T : A) (R : ℕ) (y : Fin R → A) (d : Fin R → Derivation k A A)
    (hE : @Algebra.Etale (MvPolynomial (Fin (R + 1)) k) A _ _
      (MvPolynomial.aeval (R := k) (Fin.cons T y : Fin (R + 1) → A)).toRingHom.toAlgebra)
    (hdT : ∀ j, d j T = 0) (hdy : ∀ j i, d j (y i) = if i = j then 1 else 0)
    (y₀ Y : A →ₐ[k] S) (z : Fin R → S) (t : S) (h0T : y₀ T = t) (hYT : Y T = t)
    (hYy : ∀ i, Y (y i) = y₀ (y i) + z i) (hz : ∀ i, z i ∈ Ideal.span {t})
    (hmod : ∀ a, Y a - y₀ a ∈ Ideal.span {t}) (n : ℕ) (a : A) :
    Y a - y₀ a - ∑ i, z i * y₀ (d i a) ∈ Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {t ^ n} := by
  classical
  subst h0T
  letI := (MvPolynomial.aeval (R := k) (Fin.cons T y : Fin (R + 1) → A)).toRingHom.toAlgebra
  haveI := hE
  have hU : Algebra.FormallyUnramified (MvPolynomial (Fin (R + 1)) k) A := inferInstance
  have hJ : Ideal.span (Set.range z) ^ 2 ≤ Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {y₀ T ^ n} := le_sup_left
  have key := algHom_eq_of_formallyUnramified (f := (Fin.cons T y : Fin (R + 1) → A))
    (φ := (Fin.cons (y₀ T) (fun i => y₀ (y i) + z i) : Fin (R + 1) → S)) hU
    (Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {y₀ T ^ n}) (Ideal.span {y₀ T}) n
    (by rw [Ideal.span_singleton_pow]; exact le_sup_right)
    ((Ideal.Quotient.mkₐ k _).comp Y) (firstOrderMap d y₀ z _ hJ)
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hYT]
      · simp [hYy])
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [firstOrderMap_apply, hdT]
      · simp [firstOrderMap_apply, hdy])
    (fun x => by
      have hx : Y x - (y₀ x + ∑ i, z i * y₀ (d i x)) ∈ Ideal.span {y₀ T} := by
        rw [← sub_sub]
        exact Ideal.sub_mem _ (hmod x) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hz i))
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span (Set.range z) ^ 2 ⊔ Ideal.span {y₀ T ^ n})) hx
      rw [map_sub] at this
      exact this)
  have ha := congrArg (fun g => g a) key
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, firstOrderMap_apply] at ha
  rw [Ideal.Quotient.eq] at ha
  rw [sub_sub]
  exact ha

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

lemma jacobianDet_dvd_of_mem_fittingIdeal (E : EtaleCoordinateChart F A) (δ : A) (f : B) (hf : f ∈ fittingIdealOfFamily F) :
    ∃ q : E.fittingChart δ, algebraMap B (E.fittingChart δ) (E.restriction δ) * q = algebraMap B (E.fittingChart δ) f := by
  have hmem : algebraMap B (Localization.Away (F.parameter * E.restriction δ)) (f * F.parameter) *
      IsLocalization.Away.invSelf (F.parameter * E.restriction δ) ∈ E.fittingChart δ := by
    rw [EtaleCoordinateChart.fittingChart.eq_1, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    refine isIntegral_algebraMap (x := (⟨_, ?_⟩ : ↥(Algebra.adjoin B _)))
    exact Algebra.subset_adjoin ⟨f, hf, rfl⟩
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (F.parameter * E.restriction δ))
    (F.parameter * E.restriction δ)
  show algebraMap B (Localization.Away (F.parameter * E.restriction δ)) (E.restriction δ) *
    (algebraMap B (Localization.Away (F.parameter * E.restriction δ)) (f * F.parameter) *
      IsLocalization.Away.invSelf (F.parameter * E.restriction δ)) =
    algebraMap B (Localization.Away (F.parameter * E.restriction δ)) f
  rw [map_mul] at h1 ⊢
  linear_combination (algebraMap B (Localization.Away (F.parameter * E.restriction δ)) f) * h1

variable (E : EtaleCoordinateChart F A) (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords)

noncomputable abbrev completedConstantMap : A →+* E.completedChartPolynomials g J := (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp (E.constantMap g J)

noncomputable abbrev completedParameter : E.completedChartPolynomials g J := algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (E.chartParameter g J)

lemma completedConstantMap_apply (a : A) : completedConstantMap E g J a =
    algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.C (algebraMap B (E.fittingChartAt g J) (E.restriction a))) := rfl

lemma completedParameter_eq : completedParameter E g J = algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.C (algebraMap B (E.fittingChartAt g J) F.parameter)) := by
  unfold completedParameter
  congr 1
  rw [EtaleCoordinateChart.chartParameter.eq_1, EtaleCoordinateChart.constantMap.eq_1]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, E.restriction_parameter]

private noncomputable abbrev completedBaseMap : B →+* E.completedChartPolynomials g J :=
  (algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J)).comp
    (MvPolynomial.C.comp (algebraMap B (E.fittingChartAt g J)))

private lemma completedConstantMap_eq_base (a : A) :
    completedConstantMap E g J a = completedBaseMap E g J (E.restriction a) := rfl

private lemma completedParameter_eq_base : completedParameter E g J = completedBaseMap E g J F.parameter :=
  completedParameter_eq E g J

private lemma completedBaseMap_dvd {x y : B} (h : ∃ q : E.fittingChartAt g J, algebraMap B _ x * q = algebraMap B _ y) :
    completedBaseMap E g J x ∣ completedBaseMap E g J y := by
  obtain ⟨q, hq⟩ := h
  refine ⟨algebraMap (E.chartPolynomials g J) (E.completedChartPolynomials g J) (MvPolynomial.C q), ?_⟩
  simp only [completedBaseMap, RingHom.comp_apply]
  rw [← map_mul, ← map_mul, hq]

lemma completedConstantMap_mem_of_mem_vanishingIdeal (n : ℕ) (a : A) (ha : a ∈ E.vanishingIdeal n) : completedConstantMap E g J a ∈ Ideal.span {completedParameter E g J ^ n} := by
  rw [EtaleCoordinateChart.vanishingIdeal.eq_1, Ideal.mem_comap, Ideal.mem_span_singleton] at ha
  rw [Ideal.mem_span_singleton, completedParameter_eq_base, completedConstantMap_eq_base, ← map_pow]
  exact map_dvd _ ha

lemma completedConstantMap_jacobianDet_dvd : ∃ q : E.completedChartPolynomials g J, completedConstantMap E g J (E.jacobianDet g J) * q = completedParameter E g J ^ F.fittingExponent := by
  obtain ⟨q, hq⟩ := completedBaseMap_dvd E g J
    (jacobianDet_dvd_of_mem_fittingIdeal E (E.jacobianDet g J) (F.parameter ^ F.fittingExponent) F.9)
  refine ⟨q, ?_⟩
  rw [completedConstantMap_eq_base, completedParameter_eq_base, ← map_pow, hq]

lemma completedConstantMap_mem_of_mem_span_jacobianDets (N : ℕ) (a : A) (ha : a ∈ Ideal.span (E.jacobianDets N)) :
    completedConstantMap E g J a ∈ Ideal.span {completedConstantMap E g J (E.jacobianDet g J)} ⊔ Ideal.span {completedParameter E g J ^ N} := by
  letI := polynomialAlgebraOf (k := k) F.parameter
  have hra : E.restriction a ∈ fittingIdeal B Ω[B⁄Polynomial k] F.relativeDimension ⊔ Ideal.span {F.parameter ^ N} := by
    rw [fittingIdeal_kaehler_eq_jacobian_minors_mod_pow k B A F E N]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hra
  rw [completedConstantMap_eq_base E g J a, ← huv, map_add]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [Ideal.mem_span_singleton, completedConstantMap_eq_base]
    exact completedBaseMap_dvd E g J (jacobianDet_dvd_of_mem_fittingIdeal E (E.jacobianDet g J) u hu)
  · rw [Ideal.mem_span_singleton, completedParameter_eq_base, ← map_pow]
    exact map_dvd _ (Ideal.mem_span_singleton.mp hv)

lemma completedChartPolynomials_isAdicComplete : IsAdicComplete (Ideal.span {completedParameter E g J}) (E.completedChartPolynomials g J) := by
  have hfg : (Ideal.span {E.chartParameter g J}).FG := ⟨{E.chartParameter g J}, by simp⟩
  have h := AdicCompletion.isAdicComplete (M := E.chartPolynomials g J) hfg
  rw [← IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (Ideal.span {E.chartParameter g J}) (E.chartPolynomials g J)),
    Ideal.map_span, Set.image_singleton] at h
  exact h

end

end TaylorCharts
end Desingularization.FunctorialResolution.FormalTubes
