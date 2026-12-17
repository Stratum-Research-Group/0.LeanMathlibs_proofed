import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartMaps
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.FractionFieldEmbedding
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LocalSubring
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LocalizationEquiv
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Z : Ideal R} {c : K} {n : Fin r → ℤ}
  (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime]
  (A : Type u) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))]
  (w0 : R) (hw : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0 ≠ 0) (J : Ideal A) (hc : c ≠ 0) (hw0 : w0 ∈ Z) (hw0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0 ∉ Q)
  (hJ : J = Z.map (algebraMap R A)) (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) ≃+* Localization.AtPrime Q :=
  (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective _ _ _ _ _)).trans
    ((RingEquiv.subringCongr (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupLocalSubring_eq Q A w0 hw J hc hw0 hw0Q hJ hg hgZ)).trans
      (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _)).symm)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv_coe (y : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ)) :
    ((_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv Q A w0 hw J hc hw0 hw0Q hJ hg hgZ y) : _) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) =
      (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective _ _ _ _ _) y : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) := by
  simp only [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]; rfl

omit [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))] in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.eq_of_localizationEquiv_coe_eq {u v : Localization.AtPrime Q}
    (h : ((_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) u : _) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) =
      ((_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) v : _) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r)) : u = v :=
  (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv _ _ _).injective (Subtype.ext h)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv_algebraMap (x : R) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv Q A w0 hw J hc hw0 hw0Q hJ hg hgZ (algebraMap A (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ))
      (algebraMap R A x)) = algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x) := by
  apply _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.eq_of_localizationEquiv_coe_eq
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv_coe, IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localizationEquiv_algebraMap,
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localizationEquiv_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_algebraMap]
  rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv_quotient (x : R) (hx : x ∈ Z) (hxB : algebraMap A (Localization.Away (algebraMap R A w0)) (algebraMap R A x) *
    IsLocalization.Away.invSelf (algebraMap R A w0) ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv Q A w0 hw J hc hw0 hw0Q hJ hg hgZ (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) _ ⟨_, hxB⟩) *
        algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0) =
      algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hx) := by
  apply _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.eq_of_localizationEquiv_coe_eq
  rw [map_mul, Subring.coe_mul, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv_coe, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localizationEquiv_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localizationEquiv_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localizationEquiv_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_quotient]
  show algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0)⁻¹ *
      algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) ((w0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) =
    algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n)
  have hw' : algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (w0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := hw
  rw [map_mul, map_mul]
  show _ * (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (w0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))⁻¹ * _ = _
  field_simp

end

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_blowupChart_localization_equiv_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z)
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime] (w0 : R) (hw0 : w0 ∈ Z) (hw0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0 ∉ Q)
    (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))]
    (J : Ideal A) (hJ : J = Z.map (algebraMap R A)) :
    ∃ (Q' : PrimeSpectrum (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)))
      (Ψ : Localization.AtPrime Q'.asIdeal ≃+* Localization.AtPrime Q),
      Q'.asIdeal.comap (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0))) = maximalIdeal A ∧
      (∀ x : R, Ψ (algebraMap A _ (algebraMap R A x)) = algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n x)) ∧
      ∀ (x : R) (hx : x ∈ Z) (hxB : algebraMap A (Localization.Away (algebraMap R A w0)) (algebraMap R A x) *
          IsLocalization.Away.invSelf (algebraMap R A w0) ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)),
        Ψ (algebraMap (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) _ ⟨_, hxB⟩) *
            algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0) =
          algebraMap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hx) := by
  have hw : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0 ≠ 0 := by
    intro h
    apply hw0Q
    have h0 : w0 = 0 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective R (by rw [h, map_zero])
    have hz : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0 = 0 := Subtype.ext (by
      show (w0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 0
      rw [h0]; simp)
    rw [hz]; exact Q.zero_mem
  refine ⟨⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ, inferInstance⟩, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv Q A w0 hw J hc hw0 hw0Q hJ hg hgZ, ?_, ?_, ?_⟩
  · have hP : ∀ p : R, p ∈ Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n) →
        algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) (algebraMap R A p) ∈
          _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ := by
      intro p hp
      by_contra h
      have hm := (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_blowupChartPrime_iff Q A w0 hw J hc hw0 hw0Q hJ _).1 h
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_algebraMap] at hm
      refine hm.2.elim fun f hf => hf.elim fun d hd => ?_
      have hdQ := hd.1
      have he := hd.2
      have hd0 := _root_.Desingularization.FunctorialResolution.SubringLocalization.map_ne_zero_of_notMem (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) hdQ
      apply hdQ
      rw [eq_mul_inv_iff_mul_eq₀ hd0] at he
      have e : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) d = _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n p * f) := by
        rw [map_mul]
        have hpc : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n p) = algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (p : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := rfl
        rw [hpc, ← he, ← mul_assoc, mul_inv_cancel₀ hm.1, one_mul]
      rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _ e]
      exact Q.mul_mem_right _ hp
    have hle : maximalIdeal A ≤ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ).comap
        (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0))) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n)) A, Ideal.map_le_iff_le_comap]
      intro p hp
      exact hP p hp
    have hpr : ((_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ).comap
        (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)))).IsPrime := Ideal.comap_isPrime _ _
    show (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ).comap (algebraMap A (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0))) =
      maximalIdeal A
    exact le_antisymm (IsLocalRing.le_maximalIdeal hpr.ne_top) hle
  · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv_algebraMap Q A w0 hw J hc hw0 hw0Q hJ hg hgZ
  · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.chartLocalizationEquiv_quotient Q A w0 hw J hc hw0 hw0Q hJ hg hgZ

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LocalizationEquiv
