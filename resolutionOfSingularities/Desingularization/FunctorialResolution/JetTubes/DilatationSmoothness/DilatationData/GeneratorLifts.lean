import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.TaylorExpansion
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

lemma lift_generator_of_smooth (h : MvPolynomial (Fin D.numBaseVars) k) {B : Type u} [CommRing B] (gB : D.ParameterPolynomialRing →+* B) (TB : B)
    (hM : 0 < D.exponent) (hBsm : Algebra.Smooth k (D.BaseChart h))
    (hdiv0 : ∀ i ∈ D.definingIdeal, TB ^ D.exponent ∣ gB (rename Sum.inl i)) (hunit : IsUnit (gB (D.localizingPolynomial h))) :
    ∃ y : Fin D.numBaseVars → B, ∀ i ∈ D.definingIdeal, TB ^ (D.exponent + 1) ∣
      eval₂ (gB.comp C) (fun l => gB (X (Sum.inl l)) + TB ^ D.exponent * y l) i := by
  classical
  let _ : Algebra k B := (gB.comp C).toAlgebra
  have hev : ∀ (v : Fin D.numBaseVars → B) (q : MvPolynomial (Fin D.numBaseVars) k),
      eval₂ (gB.comp C) v q = aeval v q := fun v q => by
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
  have key : ∀ q : MvPolynomial (Fin D.numBaseVars) k,
      gB (rename Sum.inl q) = aeval (fun l => gB (X (Sum.inl l))) q := by
    intro q
    rw [← hev]
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hp]
  set J : Ideal B := Ideal.span {TB ^ (D.exponent + 1)} with hJ
  set N : Ideal (B ⧸ J) := Ideal.span {Ideal.Quotient.mk J (TB ^ D.exponent)} with hN
  have hNil : IsNilpotent N := by
    refine ⟨2, ?_⟩
    rw [pow_two, hN, Ideal.span_singleton_mul_span_singleton, ← map_mul, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton]
    exact ⟨TB ^ (D.exponent - 1), by rw [← pow_add, ← pow_add]; congr 1; omega⟩
  let π : B →ₐ[k] (B ⧸ J) ⧸ N := (Ideal.Quotient.mkₐ k N).comp (Ideal.Quotient.mkₐ k J)
  let f0 : MvPolynomial (Fin D.numBaseVars) k →ₐ[k] (B ⧸ J) ⧸ N :=
    π.comp (aeval (fun l => gB (X (Sum.inl l))))
  have hf0 : ∀ q, f0 q = π (gB (rename Sum.inl q)) := fun q => by
    simp only [f0, AlgHom.comp_apply, key]
  have hI : ∀ i ∈ D.definingIdeal, f0 i = 0 := by
    intro i hi
    obtain ⟨c, hc⟩ := hdiv0 i hi
    rw [hf0, hc]
    simp only [π, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let f1 : (MvPolynomial (Fin D.numBaseVars) k ⧸ D.definingIdeal) →ₐ[k] (B ⧸ J) ⧸ N :=
    Ideal.Quotient.liftₐ D.definingIdeal f0 hI
  have hf1 : ∀ q, f1 (Ideal.Quotient.mk D.definingIdeal q) = f0 q := fun q => rfl
  have hu : ∀ y : Submonoid.powers (Ideal.Quotient.mk D.definingIdeal h), IsUnit (f1 y) := by
    rintro ⟨y, n, rfl⟩
    simp only [map_pow]
    refine IsUnit.pow _ ?_
    rw [hf1, hf0]
    exact hunit.map π
  let f2 : D.BaseChart h →ₐ[k] (B ⧸ J) ⧸ N := IsLocalization.liftAlgHom hu
  have : Algebra.FormallySmooth k (D.BaseChart h) := hBsm.formallySmooth
  let L : D.BaseChart h →ₐ[k] B ⧸ J := Algebra.FormallySmooth.lift N hNil f2
  let ι : MvPolynomial (Fin D.numBaseVars) k →ₐ[k] D.BaseChart h :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin D.numBaseVars) k ⧸ D.definingIdeal) (D.BaseChart h)).comp
      (Ideal.Quotient.mkₐ k D.definingIdeal)
  have hf2 : ∀ s, f2 (algebraMap _ (D.BaseChart h) s) = f1 s := fun s => by
    simp only [f2, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  have hι : ∀ q, ι q = algebraMap _ (D.BaseChart h) (Ideal.Quotient.mk D.definingIdeal q) := fun q => by
    simp only [ι, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  have hL : ∀ q, Ideal.Quotient.mk N (L (ι q)) = π (gB (rename Sum.inl q)) := by
    intro q
    rw [Algebra.FormallySmooth.mk_lift, hι, hf2, hf1, hf0]
  have hlift : ∀ l, ∃ y : B, Ideal.Quotient.mk J (gB (X (Sum.inl l)) + TB ^ D.exponent * y) = L (ι (X l)) := by
    intro l
    have hmem : L (ι (X l)) - Ideal.Quotient.mk J (gB (X (Sum.inl l))) ∈ N := by
      rw [← Ideal.Quotient.eq, hL]
      simp [π, rename_X]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hmem
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine ⟨y, ?_⟩
    rw [map_add, map_mul, mul_comm, hw]
    ring
  choose y hy using hlift
  refine ⟨y, fun i hi => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hev]
  have hcomp : (Ideal.Quotient.mkₐ k J).comp (aeval (fun l => gB (X (Sum.inl l)) + TB ^ D.exponent * y l)) =
      L.comp ι := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    exact hy l
  have := congrArg (fun φ => φ i) hcomp
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  rw [this]
  have hι : ι i = 0 := by
    simp only [ι, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hi, map_zero]
  rw [hι, map_zero]

lemma lift_generator_of_divisible {B K : Type u} [CommRing B] [Field K] (gB : D.ParameterPolynomialRing →+* B) (TB : B)
    (hTnzd : TB ∈ nonZeroDivisors B) (hM : 0 < D.exponent) (ψ : B →+* K) (hT0 : ψ TB = 0) (y : Fin D.numBaseVars → B)
    (i : MvPolynomial (Fin D.numBaseVars) k)
    (hdiv : TB ^ (D.exponent + 1) ∣ eval₂ (gB.comp C) (fun l => gB (X (Sum.inl l)) + TB ^ D.exponent * y l) i)
    (g : B) (hg : TB ^ D.exponent * g = gB (rename Sum.inl i)) :
    ψ g = -∑ l, ψ (gB (rename Sum.inl (pderiv l i))) * ψ (y l) := by
  classical
  let _ : Algebra k B := (gB.comp C).toAlgebra
  have hev : ∀ (v : Fin D.numBaseVars → B) (q : MvPolynomial (Fin D.numBaseVars) k),
      eval₂ (gB.comp C) v q = aeval v q := fun v q => by
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
  have key : ∀ q : MvPolynomial (Fin D.numBaseVars) k,
      gB (rename Sum.inl q) = aeval (fun l => gB (X (Sum.inl l))) q := by
    intro q
    rw [← hev]
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hp]
  obtain ⟨r, hr⟩ := exists_first_order_taylor i (fun l => gB (X (Sum.inl l))) y (TB ^ D.exponent)
  obtain ⟨c, hc⟩ := hdiv
  rw [hev, hr, ← key, ← hg] at hc
  simp only [← key] at hc
  have h1 : (g + ∑ l, gB (rename Sum.inl (pderiv l i)) * y l + TB ^ D.exponent * r - TB * c) *
      TB ^ D.exponent = 0 := by
    rw [pow_succ] at hc
    linear_combination hc
  have h2 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hTnzd D.exponent)).mp h1
  have h3 := congrArg ψ h2
  simp only [map_sub, map_add, map_mul, map_sum, map_pow, hT0, zero_pow hM.ne', zero_mul,
    add_zero, sub_zero, map_zero] at h3
  linear_combination h3

attribute [local irreducible] Desingularization.FunctorialResolution.FormalTubes.dilatation

lemma exists_lift_of_parameter_eq_zero (h : MvPolynomial (Fin D.numBaseVars) k) (hM : 0 < D.exponent) (hBsm : Algebra.Smooth k (D.BaseChart h))
    {K : Type u} [Field K] (ψ : D.chartDilatation h →+* K)
    (hT0 : ψ (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) (D.localizedParameter h)) = 0) :
    ∃ y : Fin D.numBaseVars → D.chartDilatation h, ∀ (i : MvPolynomial (Fin D.numBaseVars) k) (hi : i ∈ D.definingIdeal),
      ψ (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)) = -∑ l, ψ (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h)
        (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h) (rename Sum.inl (pderiv l i)))) * ψ (y l) := by
  classical
  let gB : D.ParameterPolynomialRing →+* D.chartDilatation h :=
    (algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h)).comp
      (algebraMap D.ParameterPolynomialRing (D.LocalizedParameterRing h))
  let TB := algebraMap (D.LocalizedParameterRing h) (D.chartDilatation h) (D.localizedParameter h)
  have hdiv0 : ∀ i ∈ D.definingIdeal, TB ^ D.exponent ∣ gB (rename Sum.inl i) := fun i hi =>
    ⟨_, (D.parameter_pow_mul_dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi)).symm⟩
  have hunit : IsUnit (gB (D.localizingPolynomial h)) := by
    simp only [gB, RingHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit _).map _
  obtain ⟨y, hy⟩ := D.lift_generator_of_smooth h gB TB hM hBsm hdiv0 hunit
  refine ⟨y, fun i hi => ?_⟩
  have hTnzd : TB ∈ nonZeroDivisors (D.chartDilatation h) :=
    parameter_mem_nonZeroDivisors_dilatation _ _ _
  exact D.lift_generator_of_divisible gB TB hTnzd hM ψ hT0 y i (hy i hi) _
    (D.parameter_pow_mul_dilatedGeneratorOfMem h _)

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
