import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCovers.RootCoverLifts
namespace Desingularization.FunctorialResolution.SquareRootCovers.LocalizedRadicands
universe u

section

open MvPolynomial AddMonoidAlgebra IsLocalRing

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.single_zero_mem_rootChart (O : Subalgebra k K) (l : Fin r → K) (x : O) :
    (single 0 (x : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, x.2, rfl⟩))))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootMonomial_mem_rootChart (O : Subalgebra k K) (l : Fin r → K) (D : Fin r) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩))))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mem_rootChart (O : Subalgebra k K) (l : Fin r → K) (D : Fin r) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.inverseMonomial_mem_rootChart (O : Subalgebra k K) (l : Fin r → K) (D : Fin r) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart (O : Subalgebra k K) (l : Fin r → K) : O →+* _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  RingHom.codRestrict ((singleZeroRingHom : K →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).comp O.val.toRingHom) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (fun x => _root_.Desingularization.FunctorialResolution.SquareRootCovers.single_zero_mem_rootChart O l x)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart_val (O : Subalgebra k K) (l : Fin r → K) (x : O) :
    ((_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l x : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 (x : K) := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField (O : Subalgebra k K) (𝔭 : Ideal O) [𝔭.IsPrime] : Localization.AtPrime 𝔭 →+* K :=
  IsLocalization.lift (M := 𝔭.primeCompl) (g := (O.val.toRingHom : O →+* K)) (fun s => by
    refine isUnit_iff_ne_zero.mpr ?_
    intro h
    exact s.2 (by
      have : (s : O) = 0 := Subtype.ext h
      rw [this]; exact 𝔭.zero_mem))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap (O : Subalgebra k K) (𝔭 : Ideal O) [𝔭.IsPrime] (x : O) :
    _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭 (algebraMap O _ x) = (x : K) := IsLocalization.lift_eq _ _

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraLocalizationFractionField (O : Subalgebra k K) (𝔭 : Ideal O) [𝔭.IsPrime] :
    Algebra (Localization.AtPrime 𝔭) K := (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭).toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraLocalizationFractionField

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.isFractionRing_localization (O : Subalgebra k K) (𝔭 : Ideal O) [𝔭.IsPrime] (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O) :
    IsFractionRing (Localization.AtPrime 𝔭) K := by
  have hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭) := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, s⟩, hz'⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl z
    change IsLocalization.mk' _ a s = z at hz'
    subst hz'
    have h2 := congrArg (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭) (IsLocalization.mk'_spec (Localization.AtPrime 𝔭) a s)
    rw [map_mul, hz, zero_mul, _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap] at h2
    have ha : a = 0 := Subtype.ext h2.symm
    rw [ha, IsLocalization.mk'_zero]
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => isUnit_iff_ne_zero.mpr ?_, fun z => ?_, fun hxy => ⟨1, ?_⟩⟩
  · exact (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero y.2)
  · obtain ⟨a, ha, b, hb, hb0, e⟩ := hF z
    have hb' : algebraMap O (Localization.AtPrime 𝔭) ⟨b, hb⟩ ≠ 0 := by
      intro h
      have := congrArg (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭) h
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap, map_zero] at this
      exact hb0 this
    refine ⟨⟨algebraMap O _ ⟨a, ha⟩, ⟨_, mem_nonZeroDivisors_of_ne_zero hb'⟩⟩, ?_⟩
    show z * _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭 _ = _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭 _
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap]
    exact e
  · rw [hinj hxy]

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hlO : ∀ D, l D ∈ O) :
    Fin r → Localization.AtPrime 𝔭 := fun D => algebraMap O _ ⟨l D, hlO D⟩

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_localizedRadicands {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hlO : ∀ D, l D ∈ O) (D : Fin r) :
    algebraMap (Localization.AtPrime 𝔭) K (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO D) = l D :=
  _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap O 𝔭 _

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands_ne_zero {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO D ≠ 0 := by
  intro h
  have := _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_localizedRadicands 𝔭 hlO D
  rw [h, map_zero] at this
  exact hl D this.symm

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r :=
  haveI := _root_.Desingularization.FunctorialResolution.SquareRootCovers.isFractionRing_localization O 𝔭 hF
  _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent (K := K) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands_ne_zero 𝔭 hl hlO)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))
    [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) : Localization.AtPrime 𝔭 →+* Localization.AtPrime P :=
  IsLocalization.lift (M := 𝔭.primeCompl) (g := (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P)).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l))
    (fun s => IsLocalization.map_units (Localization.AtPrime P) (⟨_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l s, fun h => s.2 (by
      have h' : (s : O) ∈ P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) := h
      rwa [h𝔭] at h')⟩ : P.primeCompl))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization_algebraMap {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))
    [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) (x : O) :
    _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭 (algebraMap O _ x) = algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) _ (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l x) :=
  IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.isUnit_scaledMonomial_chartLocalization {O : Subalgebra k K} {l : Fin r → K} (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime]
    (hl : ∀ D, l D ≠ 0) (D : Fin r) :
    IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P) ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹, _root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mem_rootChart O l D⟩) := by
  refine IsUnit.map _ (isUnit_iff_exists_inv.mpr ⟨⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D), _root_.Desingularization.FunctorialResolution.SquareRootCovers.inverseMonomial_mem_rootChart O l D⟩, ?_⟩)
  exact Subtype.ext (_root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mul_inverseMonomial D (hl D))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalization_root_relation {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) (D : Fin r) :
    algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P) ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootMonomial_mem_rootChart O l D⟩ ^ 2 =
      algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P) ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹, _root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mem_rootChart O l D⟩ *
        _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭 (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO D) := by
  rw [show _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO D = algebraMap O _ ⟨l D, hlO D⟩ from rfl, _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization_algebraMap, ← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootMonomial_sq D (hl D))

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) →+* Localization.AtPrime P :=
  _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭)
    (fun D => algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P) ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootMonomial_mem_rootChart O l D⟩)
    (fun D => algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P) ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹, _root_.Desingularization.FunctorialResolution.SquareRootCovers.scaledMonomial_mem_rootChart O l D⟩)
    (_root_.Desingularization.FunctorialResolution.SquareRootCovers.isUnit_scaledMonomial_chartLocalization P hl) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalization_root_relation 𝔭 hl hlO P h𝔭)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing {O : Subalgebra k K} {l : Fin r → K} (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] :
    Localization.AtPrime P →+* FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  IsLocalization.lift (M := P.primeCompl)
    (g := (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).val.toRingHom))
    (fun t => isUnit_iff_ne_zero.mpr (by
      refine (map_ne_zero_iff _ (IsFractionRing.injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))).mpr ?_
      intro h
      exact t.2 (by
        have : (t : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) = 0 := Subtype.ext h
        rw [this]; exact P.zero_mem)))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_algebraMap {O : Subalgebra k K} {l : Fin r → K} (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (y : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) :
    _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) _ y) = algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  IsLocalization.lift_eq _ _

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_injective {O : Subalgebra k K} {l : Fin r → K} (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] :
    Function.Injective (_root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨y, t⟩, hz'⟩ := IsLocalization.mk'_surjective P.primeCompl z
  change IsLocalization.mk' _ y t = z at hz'
  subst hz'
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P) (IsLocalization.mk'_spec (Localization.AtPrime P) y t)
  rw [map_mul, hz, zero_mul, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_algebraMap] at h1
  have hy : y = 0 := Subtype.ext ((map_eq_zero_iff _
    (IsFractionRing.injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))).mp h1.symm)
  rw [hy, IsLocalization.mk'_zero]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization_compatible {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O) :
    (_root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭) =
      (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF) := by
  have := _root_.Desingularization.FunctorialResolution.SquareRootCovers.isFractionRing_localization O 𝔭 hF
  refine _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCover_ringHom_ext (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) _ _ (fun b => ?_) (fun D => ?_) (fun D => ?_)
  · have hb : (_root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭) = (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp
        ((singleZeroRingHom : K →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField O 𝔭)) := by
      refine IsLocalization.ringHom_ext 𝔭.primeCompl (RingHom.ext fun x => ?_)
      simp only [RingHom.comp_apply]
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart_val, _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap]
      rfl
    have := DFunLike.congr_fun hb b
    simp only [RingHom.comp_apply] at this ⊢
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_algebraMap, this, _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap]
    rfl
  · simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_rootGenerator, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_rootGenerator]
  · simp only [RingHom.comp_apply]
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_unitGenerator, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator, _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_localizedRadicands]

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) :
    Ideal (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO)) :=
  (maximalIdeal (Localization.AtPrime P)).comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭)

instance _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime_isPrime {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) :
    (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).IsPrime := Ideal.comap_isPrime _ _

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.comap_rootCoverPrime_eq_maximalIdeal {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
    (hlO : ∀ D, l D ∈ O) (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭) :
    (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).comap (algebraMap (Localization.AtPrime 𝔭) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO))) =
      maximalIdeal (Localization.AtPrime 𝔭) := by
  have e1 : (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭).comp (algebraMap (Localization.AtPrime 𝔭) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO))) =
      _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭 := RingHom.ext fun b => by rw [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverLift_algebraMap]
  have e2 : (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭).comp (algebraMap O (Localization.AtPrime 𝔭)) =
      (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P)).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) :=
    RingHom.ext fun x => by rw [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization_algebraMap]; rfl
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime, Ideal.comap_comap, e1]
  have h3 : ((maximalIdeal (Localization.AtPrime P)).comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭)).comap (algebraMap O _) = 𝔭 := by
    rw [Ideal.comap_comap, e2, ← Ideal.comap_comap]
    have := Localization.AtPrime.under_maximalIdeal (I := P)
    rw [Ideal.under] at this
    rw [this, h𝔭]
  have h4 := IsLocalization.map_under 𝔭.primeCompl (Localization.AtPrime 𝔭)
    ((maximalIdeal (Localization.AtPrime P)).comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToChartLocalization 𝔭 P h𝔭))
  rw [Ideal.under] at h4
  rw [← h4, h3, Localization.AtPrime.map_eq_maximalIdeal]

end

end

end Desingularization.FunctorialResolution.SquareRootCovers.LocalizedRadicands
