import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.AwayCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

namespace Desingularization.FunctorialResolution.SetupOverBase.BasisCharts

section

variable {A C K KC : Type u} [CommRing A] [CommRing C] [CommRing K] [CommRing KC]
  [Algebra A K] [Algebra C KC] [Algebra A C]

lemma isLocalization_reesAlgebra (M : Submonoid A) [IsLocalization M C]
    (φ : K →+* KC) (hα : ∀ a, φ (algebraMap A K a) = algebraMap C KC (algebraMap A C a))
    (Q : BigradedData A K) (QC : BigradedData C KC) (hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν)
    (Φ : TensorProduct A C Q.bigradedAlgebra ≃ₐ[C] QC.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : C),
      ((Φ (b ⊗ₜ Q.generator hx) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap C KC b * φ x)) :
    @IsLocalization Q.bigradedAlgebra _ (Algebra.algebraMapSubmonoid Q.bigradedAlgebra M) QC.bigradedAlgebra _
      (mapBigradedAlgebra Q QC (algebraMap A C) φ hα hM).toAlgebra := by
  let g : Q.bigradedAlgebra →+* QC.bigradedAlgebra := mapBigradedAlgebra Q QC (algebraMap A C) φ hα hM
  have hgalg : ∀ a, g (algebraMap A Q.bigradedAlgebra a) = algebraMap C QC.bigradedAlgebra (algebraMap A C a) :=
    fun a => mapBigradedAlgebra_algebraMap (Q := Q) (Q' := QC) (α := algebraMap A C) (ρ := φ) (hα := hα) (hM := hM) a
  letI iSS : Algebra Q.bigradedAlgebra QC.bigradedAlgebra := g.toAlgebra
  letI iASB : Algebra A QC.bigradedAlgebra := ((algebraMap C QC.bigradedAlgebra).comp (algebraMap A C)).toAlgebra
  haveI t1 : IsScalarTower A C QC.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI t2 : IsScalarTower A Q.bigradedAlgebra QC.bigradedAlgebra := IsScalarTower.of_algebraMap_eq fun a => (hgalg a).symm
  have hPB : Algebra.IsPushout A C Q.bigradedAlgebra QC.bigradedAlgebra := by
    rw [Algebra.isPushout_iff]
    exact IsBaseChange.of_equiv Φ.toLinearEquiv (fun x => baseChangeEquiv_one_tmul φ hα Q QC hM Φ hΦ x)
  exact (Algebra.isLocalization_iff_isPushout M C).mpr hPB.symm

noncomputable abbrev chartRatio (QC : BigradedData C KC) {n n' : ℕ} {m₁ m₂ z₁ z₂ : KC} (h₁ : m₁ ∈ QC.piece (n + 1, 0))
    (h₂ : m₂ ∈ QC.piece (0, n' + 1)) (w₁ : z₁ ∈ QC.piece (n + 1, 0)) (w₂ : z₂ ∈ QC.piece (0, n' + 1)) : QC.Chart h₁ h₂ :=
  algebraMap QC.bigradedAlgebra (QC.Chart h₁ h₂) (QC.generator w₁ * QC.generator w₂)

variable {k : Type u} [Field k] [Algebra k A] [Algebra k C] [IsScalarTower k A C]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem chartConditions_of_localization (M : Submonoid A) [IsLocalization M C]
    (φ : K →+* KC) (hα : ∀ a, φ (algebraMap A K a) = algebraMap C KC (algebraMap A C a))
    (Q : BigradedData A K) (QC : BigradedData C KC) (hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν)
    (Φ : TensorProduct A C Q.bigradedAlgebra ≃ₐ[C] QC.bigradedAlgebra)
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : C),
      ((Φ (b ⊗ₜ Q.generator hx) : QC.bigradedAlgebra) : AddMonoidAlgebra KC (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap C KC b * φ x))
    {n n' : ℕ} {y₁ y₂ : K} (k₁ : y₁ ∈ Q.piece (n + 1, 0)) (k₂ : y₂ ∈ Q.piece (0, n' + 1))
    {m₁ m₂ : KC} (h₁ : m₁ ∈ QC.piece (n + 1, 0)) (h₂ : m₂ ∈ QC.piece (0, n' + 1)) (j h h₃ : ℕ)
    (hfg : letI : Algebra k (Q.Chart k₁ k₂) := ((algebraMap A (Q.Chart k₁ k₂)).comp (algebraMap k A)).toAlgebra
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter k₁ k₂)
      Algebra.FiniteType k[X] (Q.Chart k₁ k₂))
    (HF : letI : Algebra k (Q.Chart k₁ k₂) := ((algebraMap A (Q.Chart k₁ k₂)).comp (algebraMap k A)).toAlgebra
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter k₁ k₂)
      Q.chartParameter k₁ k₂ ^ h ∈ fittingIdeal (Q.Chart k₁ k₂) (KaehlerDifferential k[X] (Q.Chart k₁ k₂)) j)
    (HH : letI : Algebra k (Q.Chart k₁ k₂) := ((algebraMap A (Q.Chart k₁ k₂)).comp (algebraMap k A)).toAlgebra
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter k₁ k₂)
      ∀ x : Algebra.H1Cotangent k[X] (Q.Chart k₁ k₂), Q.chartParameter k₁ k₂ ^ h₃ • x = 0) :
    letI : Algebra k (QC.Chart h₁ h₂) := ((algebraMap C (QC.Chart h₁ h₂)).comp (algebraMap k C)).toAlgebra
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (algebraMap (QC.Chart h₁ h₂)
      (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) (QC.chartParameter h₁ h₂))
    (algebraMap (QC.Chart h₁ h₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) (QC.chartParameter h₁ h₂)) ^ h ∈
        fittingIdeal (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
          (KaehlerDifferential k[X] (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))) j ∧
      ∀ x : Algebra.H1Cotangent k[X] (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))),
        (algebraMap (QC.Chart h₁ h₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
          (QC.chartParameter h₁ h₂)) ^ h₃ • x = 0 := by
  letI iR₀ : Algebra k (Q.Chart k₁ k₂) := ((algebraMap A (Q.Chart k₁ k₂)).comp (algebraMap k A)).toAlgebra
  letI iR : Algebra k (QC.Chart h₁ h₂) := ((algebraMap C (QC.Chart h₁ h₂)).comp (algebraMap k C)).toAlgebra
  let g : Q.bigradedAlgebra →+* QC.bigradedAlgebra := mapBigradedAlgebra Q QC (algebraMap A C) φ hα hM
  have hgalg : ∀ a, g (algebraMap A Q.bigradedAlgebra a) = algebraMap C QC.bigradedAlgebra (algebraMap A C a) :=
    fun a => mapBigradedAlgebra_algebraMap (Q := Q) (Q' := QC) (α := algebraMap A C) (ρ := φ) (hα := hα) (hM := hM) a
  let π : Q.bigradedAlgebra →+* Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)) :=
    (algebraMap QC.bigradedAlgebra (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))).comp g
  have hβ : g (Q.generator k₁ * Q.generator k₂) = QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂) := by
    rw [map_mul, mapBigradedAlgebra_generator k₁ (hM _ _ k₁), mapBigradedAlgebra_generator k₂ (hM _ _ k₂)]
  have hα₀ : g (Q.generator (Q.piece_step 0 n' k₂) * Q.generator k₁) = QC.generator (QC.piece_step 0 n' (hM _ _ k₂)) * QC.generator (hM _ _ k₁) := by
    rw [map_mul, mapBigradedAlgebra_generator (Q.piece_step 0 n' k₂) (QC.piece_step 0 n' (hM _ _ k₂)), mapBigradedAlgebra_generator k₁ (hM _ _ k₁)]
  have hSL : ∀ s : QC.bigradedAlgebra, algebraMap QC.bigradedAlgebra (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) s =
      algebraMap (QC.Chart h₁ h₂) _ (algebraMap QC.bigradedAlgebra (QC.Chart h₁ h₂) s) := fun s =>
    IsScalarTower.algebraMap_apply QC.bigradedAlgebra (QC.Chart h₁ h₂) _ s
  have hBu : IsUnit (algebraMap QC.bigradedAlgebra (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
      (QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂))) := by
    rw [hSL]; exact IsLocalization.Away.algebraMap_isUnit _
  have hWu : IsUnit (algebraMap QC.bigradedAlgebra (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
      (QC.generator h₁ * QC.generator h₂)) := by
    rw [hSL]; exact (IsLocalization.Away.algebraMap_isUnit (S := QC.Chart h₁ h₂) (QC.generator h₁ * QC.generator h₂)).map _
  have hunit : IsUnit (π (Q.generator k₁ * Q.generator k₂)) := by
    show IsUnit (algebraMap QC.bigradedAlgebra _ (g _)); rw [hβ]; exact hBu
  let ψ : Q.Chart k₁ k₂ →+* Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)) :=
    IsLocalization.Away.lift (Q.generator k₁ * Q.generator k₂) hunit
  have hψ : ∀ s, ψ (algebraMap Q.bigradedAlgebra (Q.Chart k₁ k₂) s) = π s := fun s => IsLocalization.Away.lift_eq _ hunit s
  letI i1 : Algebra (Q.Chart k₁ k₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) := ψ.toAlgebra
  letI i2 : Algebra Q.bigradedAlgebra (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) := π.toAlgebra
  letI iSS : Algebra Q.bigradedAlgebra QC.bigradedAlgebra := g.toAlgebra
  haveI t1 : @IsScalarTower Q.bigradedAlgebra (Q.Chart k₁ k₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun s => (hψ s).symm
  haveI t2 : @IsScalarTower Q.bigradedAlgebra QC.bigradedAlgebra (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun s => rfl
  haveI l1 := isLocalization_reesAlgebra M φ hα Q QC hM Φ hΦ
  haveI l2 : IsLocalization.Away (QC.generator h₁ * QC.generator h₂ * (QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂)))
      (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) :=
    IsLocalization.Away.mul' (QC.Chart h₁ h₂) _ _ _
  haveI l3 := IsLocalization.localization_localization_isLocalization (Algebra.algebraMapSubmonoid Q.bigradedAlgebra M)
    (Submonoid.powers (QC.generator h₁ * QC.generator h₂ * (QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂))))
    (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
  let N' : Submonoid Q.bigradedAlgebra := (IsUnit.submonoid (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))).comap π
  haveI l4 : IsLocalization N' (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) :=
    IsLocalization.of_le (M := IsLocalization.localizationLocalizationSubmodule (Algebra.algebraMapSubmonoid Q.bigradedAlgebra M)
      (Submonoid.powers (QC.generator h₁ * QC.generator h₂ * (QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂))))) N'
      (fun y hy => (IsUnit.mem_submonoid_iff _).mpr (IsLocalization.map_units _ (⟨y, hy⟩ :
        IsLocalization.localizationLocalizationSubmodule (Algebra.algebraMapSubmonoid Q.bigradedAlgebra M)
          (Submonoid.powers (QC.generator h₁ * QC.generator h₂ * (QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂)))))))
      (fun y hy => (IsUnit.mem_submonoid_iff _).mp hy)
  haveI l5 := IsLocalization.isLocalization_of_submonoid_le (Q.Chart k₁ k₂)
    (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂))) (Submonoid.powers (Q.generator k₁ * Q.generator k₂)) N'
    (Submonoid.powers_le.mpr ((IsUnit.mem_submonoid_iff _).mpr hunit))
  haveI t3 : @IsScalarTower k (Q.Chart k₁ k₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun c => by
      show _ = ψ (algebraMap A (Q.Chart k₁ k₂) (algebraMap k A c))
      rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart k₁ k₂), hψ]
      show _ = algebraMap QC.bigradedAlgebra _ (g _)
      rw [hgalg, IsScalarTower.algebraMap_apply k (QC.Chart h₁ h₂) _ c, hSL]
      show algebraMap (QC.Chart h₁ h₂) _ (algebraMap C (QC.Chart h₁ h₂) (algebraMap k C c)) = _
      rw [IsScalarTower.algebraMap_apply k A C c, IsScalarTower.algebraMap_apply C QC.bigradedAlgebra (QC.Chart h₁ h₂)]
  have hT : algebraMap (QC.Chart h₁ h₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
      (QC.chartParameter h₁ h₂) = algebraMap (Q.Chart k₁ k₂) _ (Q.chartParameter k₁ k₂) := by
    have e1 : algebraMap (QC.Chart h₁ h₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
        (QC.chartParameter h₁ h₂) * algebraMap QC.bigradedAlgebra _ (QC.generator h₁ * QC.generator h₂) =
        algebraMap QC.bigradedAlgebra _ (QC.generator (QC.piece_step 0 n' h₂) * QC.generator h₁) := by
      rw [hSL, hSL, ← map_mul, chartParameter_mul]
    have e2 : algebraMap (Q.Chart k₁ k₂) (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
        (Q.chartParameter k₁ k₂) * algebraMap QC.bigradedAlgebra _ (QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂)) =
        algebraMap QC.bigradedAlgebra _ (QC.generator (QC.piece_step 0 n' (hM _ _ k₂)) * QC.generator (hM _ _ k₁)) := by
      rw [← hβ, ← hα₀]
      show ψ _ * π _ = π _
      rw [← hψ, ← hψ, ← map_mul, chartParameter_mul]
    have e3 := mul_eq_of_mul_eq_of_isUnit hWu e1 (β' := algebraMap QC.bigradedAlgebra (Localization.Away (chartRatio QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)))
        (QC.generator (hM _ _ k₁) * QC.generator (hM _ _ k₂)))
      (α' := algebraMap QC.bigradedAlgebra _ (QC.generator (QC.piece_step 0 n' (hM _ _ k₂)) * QC.generator (hM _ _ k₁)))
      (by rw [← map_mul, ← map_mul, chart_cross_identity QC h₁ h₂ (hM _ _ k₁) (hM _ _ k₂)])
    exact hBu.mul_right_cancel (e3.trans e2.symm)
  exact ⟨fittingIdeal_pow_mem_of_algebraMap (N'.map (algebraMap Q.bigradedAlgebra (Q.Chart k₁ k₂))) (Q.chartParameter k₁ k₂) _ hT j h hfg HF,
    cotangentTorsionBound_of_algebraMap (N'.map (algebraMap Q.bigradedAlgebra (Q.Chart k₁ k₂))) (Q.chartParameter k₁ k₂) _ hT h₃ HH⟩

end

end Desingularization.FunctorialResolution.SetupOverBase.BasisCharts
