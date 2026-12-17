import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ClosedFibre
import Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCoverRegularity
import Desingularization.FunctorialResolution.SquareRootCovers.LocalizedRadicands
import Desingularization.FunctorialResolution.SquareRootCovers.RootCoverLifts
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.SquareRootCovers.RegularityOfRootCharts
universe u

section

open MvPolynomial AddMonoidAlgebra IsLocalRing

attribute [local instance] _root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraLocalizationFractionField

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

section

private theorem exists_numerator_of_integral_over_regular {R L : Type u} [CommRing R] [Field L] (Q : Ideal R) [Q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime Q)] (f : R →+* L) (hf : Function.Injective f)
    (hQ : ∀ s ∉ Q, f s ≠ 0) (yL : L) (hfrac : ∃ a b, f b ≠ 0 ∧ f b * yL = f a)
    (hint : ∃ p : Polynomial R, p.Monic ∧ p.eval₂ f yL = 0) :
    ∃ x s, s ∉ Q ∧ f x = yL * f s := by
  classical
  haveI : IsDomain (Localization.AtPrime Q) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  haveI : IsIntegrallyClosed (Localization.AtPrime Q) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  let ω0 : Localization.AtPrime Q →+* L :=
    IsLocalization.lift (M := Q.primeCompl) (g := f) (fun s => isUnit_iff_ne_zero.mpr (hQ s s.2))
  have hω0 : ∀ x, ω0 (algebraMap _ _ x) = f x := fun x => IsLocalization.lift_eq _ _
  have hω0i : Function.Injective ω0 := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨⟨x, s⟩, hw'⟩ := IsLocalization.mk'_surjective Q.primeCompl w
    change IsLocalization.mk' _ x s = w at hw'
    subst hw'
    have h1 := congrArg ω0 (IsLocalization.mk'_spec (Localization.AtPrime Q) x s)
    rw [map_mul, hw, zero_mul, hω0] at h1
    have hx : x = 0 := hf (h1.symm.trans (map_zero f).symm)
    rw [hx, IsLocalization.mk'_zero]
  let ωF : FractionRing (Localization.AtPrime Q) →+* L := IsFractionRing.lift hω0i
  have hωF : ∀ w, ωF (algebraMap _ _ w) = ω0 w := fun w => IsFractionRing.lift_algebraMap hω0i w
  obtain ⟨a, b, hb, e⟩ := hfrac
  let xF := algebraMap (Localization.AtPrime Q) (FractionRing (Localization.AtPrime Q)) (algebraMap R _ a) /
    algebraMap (Localization.AtPrime Q) (FractionRing (Localization.AtPrime Q)) (algebraMap R _ b)
  have hωx : ωF xF = yL := by
    show ωF (_ / _) = _
    rw [map_div₀, hωF, hωF, hω0, hω0, ← e, mul_div_cancel_left₀ _ hb]
  have hcomp : (ωF.comp (algebraMap (Localization.AtPrime Q) _)).comp (algebraMap R (Localization.AtPrime Q)) = f :=
    RingHom.ext fun x => by simp only [RingHom.comp_apply]; rw [hωF, hω0]
  have hxint : IsIntegral (Localization.AtPrime Q) xF := by
    obtain ⟨p, hpm, hp⟩ := hint
    refine ⟨p.map (algebraMap R (Localization.AtPrime Q)), hpm.map _, ?_⟩
    apply ωF.injective
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcomp, hωx, hp]
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxint
  obtain ⟨⟨x, s⟩, hw'⟩ := IsLocalization.mk'_surjective Q.primeCompl w
  change IsLocalization.mk' _ x s = w at hw'
  subst hw'
  refine ⟨x, s, s.2, ?_⟩
  have h1 := congrArg ω0 (IsLocalization.mk'_spec (Localization.AtPrime Q) x s)
  rw [map_mul, hω0, hω0] at h1
  have h2 : ω0 (IsLocalization.mk' _ x s) = yL := by rw [← hωF, hw, hωx]
  rw [h2] at h1
  exact h1.symm

end

section

variable {O : Subalgebra k K} {l : Fin r → K} (𝔭 : Ideal O) [𝔭.IsPrime] (hl : ∀ D, l D ≠ 0)
  (hlO : ∀ D, l D ∈ O) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O)

include hl hF in
private theorem localizedRootCoverToLaurent_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF) := by
  haveI := _root_.Desingularization.FunctorialResolution.SquareRootCovers.isFractionRing_localization O 𝔭 hF
  exact _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_injective (K := K) _ _

include hl hF in
private theorem exists_localizedRootCoverToLaurent_fraction (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    ∃ a b, _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF b ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF b * y = _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF a := by
  haveI := _root_.Desingularization.FunctorialResolution.SquareRootCovers.isFractionRing_localization O 𝔭 hF
  exact _root_.Desingularization.FunctorialResolution.SquareRootCovers.exists_rootCoverToLaurent_fraction (K := K) _ _ y

include hl hF in
private theorem generators_mem_range_localizedRootCoverToLaurent : ∀ g ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l, g ∈ (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF).range := by
  haveI := _root_.Desingularization.FunctorialResolution.SquareRootCovers.isFractionRing_localization O 𝔭 hF
  have hO : ∀ (c : K) (hc : c ∈ O), (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF).range := by
    intro c hc
    refine RingHom.mem_range.mpr ⟨algebraMap _ _ (algebraMap O (Localization.AtPrime 𝔭) ⟨c, hc⟩), ?_⟩
    have h := _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_algebraMap (K := K) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands_ne_zero 𝔭 hl hlO) (algebraMap O (Localization.AtPrime 𝔭) ⟨c, hc⟩)
    rw [show algebraMap (Localization.AtPrime 𝔭) K (algebraMap O _ ⟨c, hc⟩) = c from _root_.Desingularization.FunctorialResolution.SquareRootCovers.localizationToFractionField_algebraMap O 𝔭 _] at h
    exact h
  intro g hg
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨c, hc, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩
    · exact hO c hc
    · exact RingHom.mem_range.mpr ⟨_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable _ D, _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_rootGenerator (K := K) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands_ne_zero 𝔭 hl hlO) D⟩
    · refine RingHom.mem_range.mpr ⟨_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable _ D, ?_⟩
      have h := _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator (K := K) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands_ne_zero 𝔭 hl hlO) D
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_localizedRadicands] at h
      exact h
    · refine RingHom.mem_range.mpr ⟨↑(_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) D).unit⁻¹, ?_⟩
      have h := _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToLaurent_unitGenerator_inv (K := K) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands_ne_zero 𝔭 hl hlO) D
      rw [_root_.Desingularization.FunctorialResolution.SquareRootCovers.algebraMap_localizedRadicands] at h
      exact h
  | algebraMap c =>
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_laurent]
    exact hO _ (O.algebraMap_mem c)
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy

variable (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭)

include hF in
private theorem exists_rootCover_numerator [IsRegularLocalRing (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭))] (y : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) :
    ∃ (x : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO)) (s : (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).primeCompl),
      algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Localization.AtPrime P) y * _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 s = _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 x := by
  classical
  have hc : ∀ x, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 x) =
      algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF x) :=
    fun x => DFunLike.congr_fun (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization_compatible 𝔭 hl hlO P h𝔭 hF) x
  have hjL : Function.Injective (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) := IsFractionRing.injective _ _
  have hψ := localizedRootCoverToLaurent_injective 𝔭 hl hlO hF
  have hQ : ∀ s ∉ _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭,
      ((algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF)) s ≠ 0 := by
    intro s hs
    rw [RingHom.comp_apply, ← hc]
    exact ((IsLocalRing.notMem_maximalIdeal.mp hs).map (_root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P)).ne_zero
  have hfrac : ∃ a b, ((algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF)) b ≠ 0 ∧
      ((algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF)) b *
        algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      ((algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF)) a := by
    obtain ⟨a, b, hb, e⟩ := exists_localizedRootCoverToLaurent_fraction 𝔭 hl hlO hF (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
    exact ⟨a, b, (map_ne_zero_iff _ hjL).mpr hb, by rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, e]⟩
  have hint : ∃ p : Polynomial (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO)), p.Monic ∧
      p.eval₂ ((algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF))
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = 0 := by
    have hgen := generators_mem_range_localizedRootCoverToLaurent 𝔭 hl hlO hF
    let e' : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) ≃+* (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF).range :=
      RingEquiv.ofBijective (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF).rangeRestrict
        ⟨fun x y h => hψ (congrArg Subtype.val h), (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF).rangeRestrict_surjective⟩
    let θ' : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l →+* (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF).range :=
      RingHom.codRestrict ((_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l).val.toRingHom) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF).range (fun g => hgen g g.2)
    let θ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) := e'.symm.toRingHom.comp θ'
    have hθ : ((algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF)).comp θ =
        (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := by
      refine RingHom.ext fun g => ?_
      simp only [RingHom.comp_apply]
      congr 1
      exact congrArg Subtype.val (e'.apply_symm_apply (θ' g))
    have hy : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := y.2
    obtain ⟨p, hpm, hp⟩ := hy
    refine ⟨p.map θ, hpm.map θ, ?_⟩
    rw [Polynomial.eval₂_map, hθ, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨x, s, hs, e⟩ := exists_numerator_of_integral_over_regular (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭)
    ((algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).comp (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF))
    (hjL.comp hψ) hQ _ hfrac hint
  refine ⟨x, ⟨s, hs⟩, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_injective P ?_⟩
  rw [map_mul, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing_algebraMap, hc, hc]
  exact e.symm

end

theorem _root_.Desingularization.FunctorialResolution.SquareRootCovers.isRegularLocalRing_rootChart_localization {O : Subalgebra k K} {l : Fin r → K} (hl : ∀ D, l D ≠ 0) (hlO : ∀ D, l D ∈ O) (hF : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsFractionSubalgebra O)
    (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime] (𝔭 : Ideal O) [𝔭.IsPrime] (h𝔭 : P.comap (_root_.Desingularization.FunctorialResolution.SquareRootCovers.baseToRootChart O l) = 𝔭)
    [IsRegularLocalRing (Localization.AtPrime 𝔭)] (m : ℕ) (z : Fin m → Localization.AtPrime 𝔭)
    (hz : Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime 𝔭))
    (hdim : ringKrullDim (Localization.AtPrime 𝔭) = m)
    (hσ : ∃ σ : {D : Fin r // ¬ IsUnit (algebraMap O (Localization.AtPrime 𝔭) ⟨l D, hlO D⟩)} → Fin m,
      Function.Injective σ ∧ ∀ D, algebraMap O (Localization.AtPrime 𝔭) ⟨l D.1, hlO D.1⟩ = z (σ D)) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  haveI : IsRegularLocalRing (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭)) :=
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.isRegularLocalRing_localization_squareRootCover (Localization.AtPrime 𝔭) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO) m z hz hdim hσ (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.comap_rootCoverPrime_eq_maximalIdeal 𝔭 hl hlO P h𝔭)
  letI : Algebra (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRadicands 𝔭 hlO)) (Localization.AtPrime P) := (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭).toAlgebra
  have hc : ∀ x, _root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 x) =
      algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (_root_.Desingularization.FunctorialResolution.SquareRootCovers.localizedRootCoverToLaurent 𝔭 hl hlO hF x) :=
    fun x => DFunLike.congr_fun (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization_compatible 𝔭 hl hlO P h𝔭 hF) x
  have hunit : ∀ s : (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).primeCompl, IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 s) :=
    fun s => IsLocalRing.notMem_maximalIdeal.mp s.2
  haveI : IsLocalization (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).primeCompl (Localization.AtPrime P) := by
    rw [isLocalization_iff]
    refine ⟨hunit, fun w => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · obtain ⟨⟨y, t⟩, hw'⟩ := IsLocalization.mk'_surjective P.primeCompl w
      change IsLocalization.mk' _ y t = w at hw'
      subst hw'
      obtain ⟨x₁, s₁, e₁⟩ := exists_rootCover_numerator 𝔭 hl hlO hF P h𝔭 y
      obtain ⟨x₂, s₂, e₂⟩ := exists_rootCover_numerator 𝔭 hl hlO hF P h𝔭 (t : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
      have hx₂ : x₂ ∈ (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).primeCompl := by
        show _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 x₂ ∉ maximalIdeal _
        rw [← e₂]
        exact IsLocalRing.notMem_maximalIdeal.mpr
          ((IsLocalization.map_units (Localization.AtPrime P) t).mul (hunit s₂))
      refine ⟨(x₁ * s₂, ⟨x₂ * s₁, (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).primeCompl.mul_mem hx₂ s₁.2⟩), ?_⟩
      show IsLocalization.mk' _ y t * _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 (x₂ * s₁) = _root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverToChartLocalization 𝔭 hl hlO P h𝔭 (x₁ * s₂)
      rw [map_mul, map_mul, ← e₁, ← e₂, ← IsLocalization.mk'_spec (Localization.AtPrime P) y t]
      ring
    · rw [OneMemClass.coe_one, one_mul, one_mul]
      refine localizedRootCoverToLaurent_injective 𝔭 hl hlO hF (IsFractionRing.injective (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (FractionRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ?_)
      rw [← hc, ← hc]
      exact congrArg (_root_.Desingularization.FunctorialResolution.SquareRootCovers.chartLocalizationToFractionRing P) hxy
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭).primeCompl
    (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.SquareRootCovers.rootCoverPrime 𝔭 hl hlO P h𝔭)) (Localization.AtPrime P)).toRingEquiv

end

end Desingularization.FunctorialResolution.SquareRootCovers.RegularityOfRootCharts
