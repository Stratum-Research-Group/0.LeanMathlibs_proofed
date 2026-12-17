import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousRegularParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.GeneratorExistence
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.RegularQuotient
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
universe u

section

open AddMonoidAlgebra IsLocalRing

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_mem_span_singleton_eq_of_span_image_eq {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A] {ι : Type*} (f : ι → A) (T : Set ι)
    {z : A} (hz : z ≠ 0) (h : Ideal.span (f '' T) = Ideal.span {z}) : ∃ j ∈ T, Ideal.span {f j} = Ideal.span {z} := by
  by_contra hcon
  push Not at hcon
  have hle : Ideal.span (f '' T) ≤ maximalIdeal A * Ideal.span {z} := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hfj : f j ∈ Ideal.span {z} := h ▸ Ideal.subset_span ⟨j, hj, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hfj
    have hcu : ¬ IsUnit c := by
      intro hu
      apply hcon j hj
      rw [← hc, Ideal.span_singleton_mul_left_unit hu]
    exact Ideal.mem_mul_span_singleton.2 ⟨c, (mem_maximalIdeal c).2 hcu, hc⟩
  rw [h] at hle
  obtain ⟨a, ha, haz⟩ := Ideal.mem_mul_span_singleton.1 (hle (Ideal.mem_span_singleton_self z))
  have hu : IsUnit (1 - a) := isUnit_one_sub_self_of_mem_nonunits a ha
  apply hz
  have h0 : (1 - a) * z = 0 := by rw [sub_mul, one_mul, haz, sub_self]
  exact (hu.mul_right_eq_zero).1 h0

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow (c : K) (n : Fin r → ℤ) (M : ℕ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c n (M : ℤ) = (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, zpow_natCast, single_pow, natCast_zsmul]

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) : R := ⟨single nπ cπ, hπ⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.not_exists_notMem_mul_piElement_mem_span {Dset : Finset (Fin r)} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hD : D ∈ Dset)
    (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) {P : Ideal R}
    (hIle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n) (hn : Odd (n D)) :
    ¬ ∃ t ∉ P, t * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement hπ ∈ Ideal.span {z} := by
  rintro ⟨t, htP, ht⟩
  obtain ⟨w, hw, hzw⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.eq_coordinate_mul_of_odd hD hu hroot z.2 hz hn
  obtain ⟨x, hx, M, rfl⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_piInverted_iff hc hπ).1 hw
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 ht
  have e : (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single nπ cπ = (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * z := by
    have h1 := congrArg Subtype.val hb
    exact h1.symm
  apply htP
  apply hIle
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_of_mul_monomialPower hc hπ (hu D hD) t (b * ⟨x, hx⟩) (M + 1) ?_
  calc (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ ((M + 1 : ℕ) : ℤ) = (t * single nπ cπ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ M := by
        rw [Nat.cast_succ, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_one]; ring
    _ = (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * (x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (-(M : ℤ)))) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ M := by rw [e, hzw]
    _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * ((b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (-(M : ℤ)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ M) := by ring
    _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * ((b * ⟨x, hx⟩ : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, neg_add_cancel, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, mul_one]; rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinate_ne_zero (D : Fin r) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff (Pi.single D 1)) h
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate] at h1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_localization_injective (P : Ideal R) [P.IsPrime] : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
  IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_parameter_span_eq_oddGenerator (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) [hN : IsNoetherianRing R] {Dset : Finset (Fin r)} (hD : D ∈ Dset)
    (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) {P : Ideal R} [hPp : P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P)
    (hodd : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P) {z : R}
    (hloc : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) z})
    {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) :
    ∃ j, Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} =
      Ideal.span {algebraMap R (Localization.AtPrime P) z} := by
  have hg := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal_localization_eq_span_oddParameters k K r D R hR hN P hP hodd d y hy hrsp
  rw [hloc] at hg
  have hz0 : algebraMap R (Localization.AtPrime P) z ≠ 0 := by
    intro h0
    have huR : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R :=
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single (Pi.single D 1) 1) (by simp)
    have h1 := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime P)) huR
    rw [hloc, h0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h1
    have h2 : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, hu D hD⟩ : R) = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_localization_injective P (by rw [h1, map_zero])
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.coordinate_ne_zero D (congrArg Subtype.val h2)
  obtain ⟨j, -, hj⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_mem_span_singleton_eq_of_span_image_eq (fun j => algebraMap R (Localization.AtPrime P) (y j)) _ hz0 hg.symm
  exact ⟨j, hj⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
