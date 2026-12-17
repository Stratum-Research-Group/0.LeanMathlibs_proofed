import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartMaps
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.FractionFieldEmbedding
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartPrime
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Z : Ideal R} {c : K} {n : Fin r → ℤ}
  (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) [Q.IsPrime]
  (A : Type u) [CommRing A] [Algebra R A] [IsLocalization.AtPrime A (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R Z c n))]
  (w0 : R) (hw : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0 ≠ 0) (J : Ideal A) (hc : c ≠ 0) (hw0 : w0 ∈ Z) (hw0Q : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0 ∉ Q)
  (hJ : J = Z.map (algebraMap R A))

instance _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.isLocalRing_localizationSubring : IsLocalRing (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _)) := _root_.Desingularization.FunctorialResolution.SubringLocalization.isLocalRing_localizationSubring _ _ _

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToLocalSubring : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0) →+* _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) :=
  (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J).codRestrict _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_mem Q A w0 hw J hc hw0 hw0Q hJ)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) :=
  (maximalIdeal _).comap (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToLocalSubring Q A w0 hw J hc hw0 hw0Q hJ)

instance _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime_isPrime : (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ).IsPrime := Ideal.comap_isPrime _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_blowupChartPrime_iff (b : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) :
    b ∉ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ ↔
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J b ≠ 0 ∧ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J b)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n)) Q (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective _) :=
  _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_comap_maximalIdeal_iff _ _ b

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_algebraMap (x : R) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J (algebraMap A _ (algebraMap R A x)) = algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_apply, Subalgebra.coe_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap]; rfl

include hJ in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.quotient_mem_blowupChart {x : R} (hx : x ∈ Z) : algebraMap A (Localization.Away (algebraMap R A w0)) (algebraMap R A x) *
    IsLocalization.Away.invSelf (algebraMap R A w0) ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0) :=
  Algebra.subset_adjoin ⟨algebraMap R A x, hJ ▸ Ideal.mem_map_of_mem _ hx, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_quotient (x : R) (hxB : algebraMap A (Localization.Away (algebraMap R A w0)) (algebraMap R A x) *
    IsLocalization.Away.invSelf (algebraMap R A w0) ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) :
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J ⟨_, hxB⟩ = algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0)⁻¹ := by
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_apply]
  show _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField Q A w0 hw (_ * _) = _
  rw [map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.awayToFractionField_invSelf, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localRingToFractionField_algebraMap]; rfl

include hc hw0 hw0Q hJ in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.algebraMap_mem_blowupLocalSubring (x : R) :
    algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective _ _ _ _ _) := by
  rw [← _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_algebraMap Q A w0 hw J x]; exact _root_.Desingularization.FunctorialResolution.SubringLocalization.map_mem_localizationSubring _ _ _ _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.mul_monomialInverse_mem_blowupLocalSubring (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z) {x : R} (hx : x ∈ Z) :
    algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ∈
      _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_injective _ _ _ _ _) := by
  have hgi := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.algebraMap_single_mul_monomialInverse hc n
  have hg0 : algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (AddMonoidAlgebra.single n c) ≠ 0 := left_ne_zero_of_mul_eq_one hgi
  have ha : (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (AddMonoidAlgebra.single n c))⁻¹ =
      algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) := inv_eq_of_mul_eq_one_right hgi
  have hgb : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField Q A w0 hw J ⟨_, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.quotient_mem_blowupChart A w0 J hJ hgZ⟩ =
      algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (AddMonoidAlgebra.single n c) * (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0)⁻¹ :=
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_quotient Q A w0 hw J ⟨_, hg⟩ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.quotient_mem_blowupChart A w0 J hJ hgZ)
  have hxb := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartToFractionField_quotient Q A w0 hw J x (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.quotient_mem_blowupChart A w0 J hJ hx)
  have hw' : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0 ≠ 0 := hw
  have hgQ : (⟨_, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.quotient_mem_blowupChart A w0 J hJ hgZ⟩ : _root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J (algebraMap R A w0)) ∉
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.blowupChartPrime Q A w0 hw J hc hw0 hw0Q hJ := by
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_blowupChartPrime_iff, hgb]
    refine ⟨mul_ne_zero hg0 (inv_ne_zero hw'), ?_⟩
    have e : (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (AddMonoidAlgebra.single n c) * (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField R w0)⁻¹)⁻¹ =
        _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartQuotient R Z c n hw0) := by
      rw [mul_inv, inv_inv, ha]
      show _ = algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) ((w0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n)
      rw [map_mul, mul_comm]; rfl
    rw [e]; exact _root_.Desingularization.FunctorialResolution.SubringLocalization.map_mem_localizationSubring _ _ _ _
  refine ⟨⟨_, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.quotient_mem_blowupChart A w0 J hJ hx⟩, ⟨_, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.quotient_mem_blowupChart A w0 J hJ hgZ⟩, hgQ, ?_⟩
  rw [hgb, hxb, map_mul, ← ha]
  field_simp

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.ChartPrime
