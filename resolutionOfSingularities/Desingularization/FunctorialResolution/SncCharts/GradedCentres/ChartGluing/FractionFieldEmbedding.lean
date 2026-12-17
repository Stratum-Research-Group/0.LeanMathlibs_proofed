import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SubringLocalization.SubringLocalization
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.FractionFieldEmbedding
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

abbrev _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField (K : Type u) [Field K] (r : ℕ) : Type u := FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)

noncomputable def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : S →+* _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r :=
  (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r)).comp (S.val : S →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_apply (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (x : S) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField S x = algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField_injective (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Function.Injective (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.subalgebraToFractionField S) :=
  (IsFractionRing.injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r)).comp Subtype.val_injective

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.single_mul_monomialInverse {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) :
    (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]
  rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.algebraMap_monomialInverse_ne_zero {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) :
    algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) ≠ 0 := by
  intro h
  have h1 := congrArg (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r)) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.single_mul_monomialInverse hc n)
  rw [map_mul, h, mul_zero, map_one] at h1
  exact zero_ne_one h1

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.algebraMap_single_mul_monomialInverse {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) :
    algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (AddMonoidAlgebra.single n c) * algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.LaurentFractionField K r) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) = 1 := by
  rw [← map_mul, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.single_mul_monomialInverse hc n, map_one]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.localizationEquiv_algebraMap {L : Type u} [Field L] {C : Type u} [CommRing C] (g : C →+* L) (Q : Ideal C) [Q.IsPrime]
    (hg : Function.Injective g) (c : C) :
    ((_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationEquiv g Q hg (algebraMap C (Localization.AtPrime Q) c) : _root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg) : L) = g c := by
  letI := _root_.Desingularization.FunctorialResolution.SubringLocalization.algebraLocalizationSubring g Q hg
  haveI := _root_.Desingularization.FunctorialResolution.SubringLocalization.isLocalization_localizationSubring g Q hg
  exact congrArg Subtype.val
    ((IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (_root_.Desingularization.FunctorialResolution.SubringLocalization.localizationSubring g Q hg)).commutes c)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.notMem_comap_maximalIdeal_iff {L : Type u} [Field L] (T : Subring L) [IsLocalRing T] {B : Type u} [CommRing B]
    (φ : B →+* T) (b : B) :
    b ∉ (maximalIdeal T).comap φ ↔ ((φ b : T) : L) ≠ 0 ∧ ((φ b : T) : L)⁻¹ ∈ T := by
  show φ b ∉ maximalIdeal T ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, _root_.Desingularization.FunctorialResolution.SubringLocalization.isUnit_subring_iff]

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartGluing.FractionFieldEmbedding
