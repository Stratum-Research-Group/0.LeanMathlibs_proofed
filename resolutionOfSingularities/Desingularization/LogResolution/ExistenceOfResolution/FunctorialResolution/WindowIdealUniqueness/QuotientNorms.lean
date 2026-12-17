import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.AffineIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.AffineIdealSheaves
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ (0 : WittVector p O ⧸ Ideal.span {ξ}) = 0 := by
  rw [← map_zero (Ideal.Quotient.mk (Ideal.span {ξ})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ (1 : WittVector p O ⧸ Ideal.span {ξ}) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_one_of_isUnit (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (y : WittVector p O ⧸ Ideal.span {ξ}) (hy : IsUnit y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ y = 1 := by
  obtain ⟨b, hb⟩ := hy.exists_right_inv
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨-, hmul, -, -, -, hle, hcongr, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), Ideal.Quotient.eq] at hb
  have h1 := hcongr _ _ hb
  rw [hmul, hunit 1 isUnit_one] at h1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  apply le_antisymm (hle x)
  calc (1 : ℝ≥0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x' := h1.symm
    _ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x * 1 := mul_le_mul_of_nonneg_left (hle x') zero_le
    _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := mul_one _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_of_quotientNorm_eq_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (y : WittVector p O ⧸ Ideal.span {ξ}) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ y = 1) : IsUnit y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨-, -, -, -, -, -, -, hdiv, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk] at hy
  obtain ⟨z, hz⟩ := hdiv 1 x (by rw [hy, hunit 1 isUnit_one])
  have h : Ideal.Quotient.mk (Ideal.span {ξ}) x * Ideal.Quotient.mk (Ideal.span {ξ}) z = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {ξ}))]
    exact (Ideal.Quotient.eq.2 hz).symm
  exact isUnit_iff_exists_inv.2 ⟨_, h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (y : WittVector p O ⧸ Ideal.span {ξ}) : IsUnit y ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ y = 1 :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_one_of_isUnit Vp ξ hξ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_of_quotientNorm_eq_one Vp ξ hξ y⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    IsLocalRing (WittVector p O ⧸ Ideal.span {ξ}) := by
  have : Nontrivial (WittVector p O ⧸ Ideal.span {ξ}) := by
    refine nontrivial_of_ne 0 1 fun h => ?_
    have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ) h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_zero Vp ξ hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_one Vp ξ hξ] at this
    exact zero_ne_one this
  refine IsLocalRing.of_nonunits_add fun a b ha hb hab => ?_
  have hlt : ∀ c : WittVector p O ⧸ Ideal.span {ξ}, c ∈ nonunits _ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ c < 1 := fun c hc =>
    lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_le_one Vp ξ c) fun h1 => hc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_of_quotientNorm_eq_one Vp ξ hξ c h1)
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.quotientNorm_eq_one_of_isUnit Vp ξ hξ _ hab
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_add_le Vp ξ a b
  rw [h1] at h2
  exact absurd h2 (not_le.2 (max_lt (hlt a ha) (hlt b hb)))

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) :
    (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
  Ideal.quotientMap (Ideal.span {j (χ.C.equation p)}) j
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_comap.mpr (Ideal.subset_span rfl)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)) ≫ χ.c := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) : ∃ τ₀ : Fin χ.n → O,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) = Vp.v (∏ i, τ₀ i ^ χ.C.α i) ∧
      (∏ i, τ₀ i ^ χ.C.α i) ≠ 0 ∧ Vp.v (∏ i, τ₀ i ^ χ.C.α i) < 1 := by
  obtain ⟨⟨τ₀, hw, h0, h1⟩, hd⟩ := hj
  obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd
  let f : WittVector p O →* ℝ≥0 :=
    { toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)), map_one' := hunit 1 isUnit_one, map_mul' := hmul }
  refine ⟨τ₀, ?_, h0, h1⟩
  have hf : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) x = f x := fun _ => rfl
  rw [hf, map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ χ.C.xs
  · obtain ⟨w, hwu, hjw⟩ := hw i hi
    rw [map_pow, map_pow, map_pow, hjw, map_mul]
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp _ _ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp _ _) ^ _ = _
    rw [hT, hunit w hwu, mul_one]
  · rw [χ.C.α_zero i hi]
    simp only [pow_zero, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.mem_support_specIdealSheaf_span {R : Type u} [CommRing R] (r : R) (x : Spec (CommRingCat.of R))
    (h : r ∈ (show PrimeSpectrum R from x).asIdeal) : x ∈ (_root_.Desingularization.Blowup.specIdealSheaf (Ideal.span {r})).support := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.mem_support_specIdealSheaf_iff, Ideal.map_span, Set.image_singleton, Scheme.zeroLocus_span,
    ← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (π : V.IdealSheafData) {ι : Type}
    (B : ι → Set V) (hs : χ.IsStrict π B) (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    ∃ x : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})),
      (∀ y, y ⤳ x) ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x ∈ π.support := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  refine ⟨IsLocalRing.closedPoint _, fun y => IsLocalRing.specializes_closedPoint y, ?_⟩
  obtain ⟨τ₀, hτ, -, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ j hj
  obtain ⟨I, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.exists_eq_specIdealSheaf (π.comap χ.c)
  have hI' : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} = I := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.globalIdealOfSpec_specIdealSheaf I
    rw [← hI, hs.1] at h
    exact SetLike.coe_injective h
  have h1 : (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j))).base (IsLocalRing.closedPoint _) ∈
      (π.comap χ.c).support := by
    have h2 : IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) ∈
        ((π.comap χ.c).comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j)))).support := by
      rw [hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.AffineIdealSheaves.comap_specIdealSheaf_specMap, ← hI', Ideal.map_span, Set.image_singleton]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.mem_support_specIdealSheaf_span (R := WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) _ _ ?_
      show _ ∈ IsLocalRing.maximalIdeal _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp _ hj.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, hτ]
      exact ne_of_lt hlt
    rw [Scheme.IdealSheafData.support_comap] at h2
    exact h2
  rw [Scheme.IdealSheafData.support_comap] at h1
  exact h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
