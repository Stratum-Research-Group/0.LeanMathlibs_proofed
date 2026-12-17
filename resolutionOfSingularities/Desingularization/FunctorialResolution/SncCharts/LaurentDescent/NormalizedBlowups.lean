import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.LaurentDescent.ExtendedPrime
import Desingularization.FunctorialResolution.LaurentDescent.LaurentCharts
import Desingularization.FunctorialResolution.LaurentDescent.MultiLaurentLocalization
import Desingularization.FunctorialResolution.LaurentDescent.RegularityDescent
import Desingularization.FunctorialResolution.LaurentPolynomialSmoothness.SmoothMultiLaurent
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Descent.FromLaurentLocalization
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.RingEquivInvariance
namespace Desingularization.FunctorialResolution.SncCharts.LaurentDescent.NormalizedBlowups
open IsLocalRing AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

universe u

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isLocalization_laurent {C S : Type u} [CommRing C] [CommRing S] [Algebra C S] (n : ℕ) (N : Submonoid C)
    [IsLocalization N S] :
    IsLocalization (Algebra.algebraMapSubmonoid (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) N) (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent S n) := by
  classical
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨s, hs, hy⟩ := y.2
    show IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent S n) (y : _root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n))
    rw [← hy, _root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single, _root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_single]
    rw [show single (0 : Fin n →₀ ℤ) (algebraMap C S s) =
      algebraMap S (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent S n) (algebraMap C S s) by simp [coe_algebraMap]]
    exact (IsLocalization.map_units S ⟨s, hs⟩).map _
  · intro z
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset N (z.coeff.support.image z.coeff)
    choose c hc using fun m (hm : m ∈ z.coeff.support) =>
      hb (z.coeff m) (Finset.mem_image_of_mem _ hm)
    let s := z.coeff.support
    refine ⟨⟨ofCoeff (Finsupp.onFinset s (fun m => if hm : m ∈ s then c m hm else 0) ?_),
      ⟨_, (b : C), b.2, rfl⟩⟩, ?_⟩
    · intro m hm; by_contra h; simp [h] at hm
    · ext m
      simp only [_root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single, _root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_single, coeff_mul_single_apply, neg_zero, add_zero,
        _root_.Desingularization.FunctorialResolution.LaurentDescent.coeff_algebraMap_multiLaurent, Finsupp.onFinset_apply]
      by_cases hm : m ∈ s
      · rw [dif_pos hm, hc m hm, Algebra.smul_def, mul_comm]
      · rw [dif_neg hm, Finsupp.notMem_support_iff.mp hm, map_zero, zero_mul]
  · intro x y hxy
    have hc : ∀ m, ∃ k : N, (k : C) * x.coeff m = k * y.coeff m := fun m => by
      have h1 := congrArg (fun z => z.coeff m) hxy
      simp only [_root_.Desingularization.FunctorialResolution.LaurentDescent.coeff_algebraMap_multiLaurent] at h1
      exact IsLocalization.exists_of_eq (M := N) h1
    choose k hk using hc
    let s := x.coeff.support ∪ y.coeff.support
    let K : C := ∏ m ∈ s, (k m : C)
    have hK : K ∈ N := Submonoid.prod_mem _ fun m _ => (k m).2
    refine ⟨⟨_, K, hK, rfl⟩, ?_⟩
    ext m
    simp only [_root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single, coeff_single_mul_apply, zero_add, neg_zero]
    by_cases hm : m ∈ s
    · show (∏ m ∈ s, (k m : C)) * x.coeff m = (∏ m ∈ s, (k m : C)) * y.coeff m
      rw [← Finset.mul_prod_erase s (fun m => (k m : C)) hm, mul_comm (k m : C), mul_assoc, mul_assoc, hk m]
    · simp only [s, Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at hm
      rw [hm.1, hm.2]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isSimpleNormalCrossing_span_of_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    (e : R ≃+* R') (x : R) (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {x}) Fin.elim0) : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (Ideal.span {e x}) Fin.elim0 := by
  have h' := _root_.Desingularization.FunctorialResolution.SncCharts.isSimpleNormalCrossing_of_ringEquiv e _ _ h
  have hcol : (fun l : Fin 0 => ((Fin.elim0 l : Ideal R)).map (e : R →+* R')) = Fin.elim0 :=
    funext fun l => l.elim0
  rw [hcol, Ideal.map_span, Set.image_singleton] at h'
  exact h'

theorem _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation_single {C : Type u} [CommRing C] (n : ℕ) (c : C) :
    (AddMonoidAlgebra.lift C C (Fin n →₀ ℤ) 1) (single 0 c) = c := by
  simp [AddMonoidAlgebra.lift_single]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (C : Type u) [CommRing C] (n : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n →+* C :=
  (AddMonoidAlgebra.lift C C (Fin n →₀ ℤ) 1).toRingHom

theorem _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.exists_localization_laurent_equiv {C : Type u} [CommRing C] (n : ℕ) (Q : Ideal C) [Q.IsPrime] :
    ∃ ψ : Localization.AtPrime (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation C n)) ≃+*
      Localization.AtPrime ((maximalIdeal (Localization.AtPrime Q)).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Q) n)),
      ∀ c : C, ψ (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) _ (single 0 c)) =
        algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (Localization.AtPrime Q) n) _ (single 0 (algebraMap C (Localization.AtPrime Q) c)) := by
  classical
  have : IsLocalization (Algebra.algebraMapSubmonoid (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) Q.primeCompl) (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (Localization.AtPrime Q) n) :=
    _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isLocalization_laurent n _
  have hcomm : (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Q) n).comp (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (Localization.AtPrime Q) n)) =
      (algebraMap C (Localization.AtPrime Q)).comp (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation C n) := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c; simp [AddMonoidAlgebra.lift_single]
    · intro g; simp [AddMonoidAlgebra.lift_single]
  have hm : (maximalIdeal (Localization.AtPrime Q)).comap (algebraMap C (Localization.AtPrime Q)) = Q :=
    Localization.AtPrime.under_maximalIdeal
  have hcomap : ((maximalIdeal (Localization.AtPrime Q)).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Q) n)).comap
      (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (Localization.AtPrime Q) n)) = Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation C n) := by
    rw [Ideal.comap_comap, hcomm, ← Ideal.comap_comap, hm]
  have hT : IsLocalization.AtPrime (Localization.AtPrime
      ((maximalIdeal (Localization.AtPrime Q)).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Q) n))) (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation C n)) := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) Q.primeCompl)
      (Localization.AtPrime ((maximalIdeal (Localization.AtPrime Q)).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Q) n)))
      ((maximalIdeal (Localization.AtPrime Q)).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Q) n))
    have hpc : (((maximalIdeal (Localization.AtPrime Q)).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Q) n)).comap
        (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n) (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (Localization.AtPrime Q) n))).primeCompl = (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation C n)).primeCompl :=
      Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    unfold IsLocalization.AtPrime at this ⊢
    rwa [hpc] at this
  refine ⟨(IsLocalization.algEquiv (Q.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation C n)).primeCompl _ _).toRingEquiv, fun c => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, IsScalarTower.algebraMap_apply (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent C n)
    (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (Localization.AtPrime Q) n), _root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_single]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isNoetherianRing_of_laurent_localization {R : Type u} [CommRing R] [IsLocalRing R] (n : ℕ)
    [IsNoetherianRing (Localization.AtPrime ((maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n)))] : IsNoetherianRing R := by
  have := _root_.Desingularization.FunctorialResolution.LaurentPolynomialSmoothness.smooth_multiLaurent R n
  have : Module.Flat R (Localization.AtPrime ((maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n))) :=
    Module.Flat.trans R (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R n) _
  have : IsLocalHom (algebraMap R (Localization.AtPrime ((maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n)))) := by
    refine ⟨fun x hx => ?_⟩
    by_contra hxu
    have hm : x ∈ maximalIdeal R := (mem_maximalIdeal _).2 hxu
    have hP : algebraMap R (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R n) x ∈ (maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n) := by
      rw [Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single, _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation_single]
      exact hm
    have : algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R n) (Localization.AtPrime ((maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n)))
        (algebraMap R (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R n) x) ∈ maximalIdeal (Localization.AtPrime ((maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n))) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hP
    rw [← IsScalarTower.algebraMap_apply] at this
    exact (mem_maximalIdeal _).1 this hx
  have : Module.FaithfullyFlat R (Localization.AtPrime ((maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n))) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact _root_.Desingularization.FunctorialResolution.LaurentDescent.isNoetherianRing_of_faithfullyFlat R (Localization.AtPrime ((maximalIdeal R).comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation R n)))

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.hasNormalCrossingsOnNormalizedBlowup_of_laurent : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalizedBlowupLaurentDescent.{u} := by
  intro R₀ _ _ n J t hsnc j hj Qp ht
  have : Qp.asIdeal.IsPrime := Qp.isPrime
  have : (Qp.asIdeal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n)).IsPrime := Ideal.comap_isPrime _ _
  have hQ1 : algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (J.map (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n))) (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n) j))
      (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n) t) ∈ (Qp.asIdeal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n)).comap (_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm := by
    rw [Ideal.mem_comap, ← _root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv_algebraMap, RingEquiv.symm_apply_apply, _root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single, Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation_single]
    exact ht
  have : ((Qp.asIdeal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n)).comap (_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm).IsPrime := Ideal.comap_isPrime _ _
  have h1 := hsnc _ (Ideal.mem_map_of_mem _ hj)
    ⟨(Qp.asIdeal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n)).comap (_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm, this⟩ hQ1
  obtain ⟨e1, he1⟩ : ∃ e1 : Localization.AtPrime ((Qp.asIdeal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n)).comap (_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm) ≃+*
      Localization.AtPrime (Qp.asIdeal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n)), ∀ x, e1 (algebraMap _ _ x) =
        algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n) _ ((_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm x) :=
    ⟨IsLocalization.ringEquivOfRingEquiv _ _ (_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm
      ((_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm.map_primeCompl_comap_eq (Qp.asIdeal.comap (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) n))),
      fun x => IsLocalization.ringEquivOfRingEquiv_eq _ x⟩
  have hey : (_root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv n J j).symm (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n)
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (J.map (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n))) (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n) j)) (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n) t)) =
      single 0 (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) t) := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentDescent.laurentChartEquiv_algebraMap, RingEquiv.symm_apply_apply, _root_.Desingularization.FunctorialResolution.LaurentDescent.algebraMap_multiLaurent_eq_single]
  obtain ⟨ψ, hψ⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.exists_localization_laurent_equiv n Qp.asIdeal
  have h2 := _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isSimpleNormalCrossing_span_of_ringEquiv (e1.trans ψ) _ h1
  have hx : (e1.trans ψ) (algebraMap _ _ (algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n)
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (J.map (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n))) (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n) j)) (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent R₀ n) t))) =
      algebraMap (_root_.Desingularization.FunctorialResolution.LaurentDescent.MultiLaurent (Localization.AtPrime Qp.asIdeal) n) _
        (single 0 (algebraMap (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) (Localization.AtPrime Qp.asIdeal) (algebraMap R₀ (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart J j) t))) := by
    refine (congrArg ψ ((he1 _).trans (congrArg (algebraMap _ _) hey))).trans ?_
    exact hψ _
  rw [hx] at h2
  have : IsNoetherianRing (Localization.AtPrime ((maximalIdeal (Localization.AtPrime Qp.asIdeal)).comap
      (_root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.augmentation (Localization.AtPrime Qp.asIdeal) n))) := h2.1
  have : IsNoetherianRing (Localization.AtPrime Qp.asIdeal) := _root_.Desingularization.FunctorialResolution.SncCharts.LaurentDescent.isNoetherianRing_of_laurent_localization n
  exact _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.isSimpleNormalCrossing_of_laurent_localization (Localization.AtPrime Qp.asIdeal) n _ h2

end

end Desingularization.FunctorialResolution.SncCharts.LaurentDescent.NormalizedBlowups
