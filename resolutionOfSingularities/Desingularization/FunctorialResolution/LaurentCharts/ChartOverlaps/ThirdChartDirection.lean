import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.InversePowerIdentities
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.Saturation
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.SecondChartDirection
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.ThirdChartDirection
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

variable {k : Type u} [Field k] {s j : ℕ}

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

set_option maxHeartbeats 500000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.third_chart_pair_overlap (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    {C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))} {O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))}
    {l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)} {Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)}
    {cn cn' : FractionRing Γ(W.variety.X, ⊤)} {nn nn' : Fin G.rank → ℤ}
    (hy : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3 O l Gn cn nn) (hy' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3' O' l' Gn' cn' nn')
    {h h' : FractionRing Γ(W.variety.X, ⊤)} (hh' : h' ∈ C3') (hh'0 : h' ≠ 0) {L L' : List (FractionRing Γ(W.variety.X, ⊤))}
    (hL : (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h⁻¹})) {g | g ∈ L} :
      Set (FractionRing Γ(W.variety.X, ⊤))) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h)))
    (hL' : (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h'⁻¹})) {g | g ∈ L'} :
      Set (FractionRing Γ(W.variety.X, ⊤))) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h') (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h'))) :
    ∀ x ∈ L', ∃ γ : FractionRing Γ(W.variety.X, ⊤), γ ≠ 0 ∧
      γ⁻¹ ∈ Algebra.adjoin Γ(W.variety.X, ⊤) (((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') ∪ {h'⁻¹}) ∧
      ∃ M : ℕ, γ ^ M * x ∈
        Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h⁻¹})) {g | g ∈ L} := by
  obtain ⟨γ₁, hγ₁0, hΓ₁, hγ₁inv, -, hY₁, hu, hu', -⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_common_denominator_of_admissible R W G hy.1 hy'.1
  obtain ⟨γ₂, hγ₂0, hΓ₂, hγ₂inv, -, hY₂, -, -, -⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.exists_common_denominator_of_admissible R W G hy'.1 hy.1
  have hl := hy.1.2.1
  have hl' := hy'.1.2.1
  have hcn := hy.2.2.2.2.1
  have hcn' := hy'.2.2.2.2.1
  have hC3 := hy.2.2.2.2.2.2.2.2.2
  have hC3' := hy'.2.2.2.2.2.2.2.2.2
  obtain ⟨ha₁, hb₁, Mζ, hζ⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.overlap_side C hl hy.2.2.2.2.2.2.1 hy'.2.2.2.2.2.2.1 hy'.2.2.2.2.2.1 hC3 hΓ₁ hY₁
  obtain ⟨-, -, Mζ', hζ'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.overlap_side C hl' hy'.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.1 hC3' hΓ₂ hY₂
  have hYS : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup _ _ _ _
  have hY'S' : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l' ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup _ _ _ _
  have hOC3 : ∀ o ∈ O, o ∈ C3 := fun o ho => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_degreeZero_of_single_zero_mem hC3 (hYS (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l
    (isIntegral_algebraMap : IsIntegral O (algebraMap O (FractionRing Γ(W.variety.X, ⊤)) ⟨o, ho⟩))))
  have hO'C3' : ∀ o ∈ O', o ∈ C3' := fun o ho => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_degreeZero_of_single_zero_mem hC3' (hY'S' (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_normalizedLaurentChart l'
    (isIntegral_algebraMap : IsIntegral O' (algebraMap O' (FractionRing Γ(W.variety.X, ⊤)) ⟨o, ho⟩))))
  have hQ : ∀ x ∈ C3, x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hQ' : ∀ x ∈ C3', x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hPQ : ∀ x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O'),
      x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin (fun z hz => hz.elim (fun h => hQ _ (hOC3 _ h)) (fun h => hQ' _ (hO'C3' _ h)))
      (fun a => Subalgebra.algebraMap_mem _ a)
  have hζ0 : (cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hcn' (inv_ne_zero hcn)))
      (Finset.prod_ne_zero_iff.mpr fun D _ => zpow_ne_zero _ (inv_ne_zero (hl D)))
  have hζ'Q : (cn * cn'⁻¹) ^ 2 * ∏ D, (l' D)⁻¹ ^ (-((nn + -nn') D)) ∈
      Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') := by
    have e : (cn * cn'⁻¹) ^ 2 * ∏ D, (l' D)⁻¹ ^ (-((nn + -nn') D)) =
        γ₂⁻¹ ^ Mζ' * (γ₂ ^ Mζ' * ((cn * cn'⁻¹) ^ 2 * ∏ D, (l' D)⁻¹ ^ (-((nn + -nn') D)))) := by
      exact (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inv_pow_mul_pow_mul_cancel _ _ _ hγ₂0).symm
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (hQ _ (hOC3 _ hγ₂inv)) _) (hQ' _ hζ')
  have hPi : ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun D _ => zpow_ne_zero _ (inv_ne_zero (hl D))
  have hζinv : ((cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)))⁻¹ =
      (cn * cn'⁻¹) ^ 2 * (∏ D, (l' D)⁻¹ ^ (-((nn + -nn') D))) * ∏ D, (l' D * (l D)⁻¹) ^ ((nn' + -nn) D) := by
    rw [mul_inv, ← Finset.prod_inv_distrib, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · field_simp
    · refine Finset.prod_congr rfl fun D _ => ?_
      have hw : (nn + -nn') D = -((nn' + -nn) D) := by simp only [Pi.add_apply, Pi.neg_apply]; ring
      rw [hw, neg_neg, mul_zpow, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ (hl' D), one_zpow, one_mul,
        zpow_neg, inv_inv]
  have hζinvQ : ((cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)))⁻¹ ∈
      Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') := by
    have hinvr : ∀ D, (l' D * (l D)⁻¹)⁻¹ = l D * (l' D)⁻¹ := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inv_mul_inv_eq _ _
    rw [hζinv]
    exact Subalgebra.mul_mem _ hζ'Q (Subalgebra.prod_mem _ fun D _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.zpow_mem_of_inv_mem (hPQ _ (hu' D))
      (by rw [hinvr D]; exact hPQ _ (hu D)) _)
  have hζ₁0 : γ₁ ^ Mζ * ((cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hγ₁0) hζ0
  have hγ₁C3 : γ₁ ∈ C3 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_degreeZero_of_single_zero_mem hC3 (hYS hΓ₁)
  generalize hZ : (cn' * cn⁻¹) ^ 2 * ∏ D, (l D)⁻¹ ^ (-((nn' + -nn) D)) = Z at hζ hζ0 hζinvQ hζ₁0
  have hG₂ : (single 0 (γ₁ * (γ₁ ^ Mζ * Z)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_of_mem_degreeZero hC3 (C3.mul_mem hγ₁C3 hζ)
  have hdiv : ∀ y, (∃ M : ℕ, (single 0 γ₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ M * y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) →
      ∃ M : ℕ, (single 0 (γ₁ * (γ₁ ^ Mζ * Z)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ M * y ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := fun y hyM => by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturated_mul (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_of_mem_degreeZero hC3 hζ) hyM
  have hSsat : ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn', ∃ M : ℕ,
      (single 0 (γ₁ * (γ₁ ^ Mζ * Z)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ M * y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedGradedBlowup_saturated (fun z hz => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.normalizedGradedBlowup_integrally_closed hz) hG₂ (fun y hy => hdiv y ((hY₁ y hy).elim fun M hM => ⟨M, hYS hM⟩)) ?_
    intro g' hg'
    have htp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => (l D)⁻¹) (nn' + -nn) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn :=
      hYS (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem (fun D => inv_ne_zero (hl D)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
        (fun D => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.squareMonomial_mem_normalizedLaurentChart O l D, by simp only [inv_inv]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inverseSquareMonomial_mem_normalizedLaurentChart O l D⟩) _)
    have e : g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn' nn' = (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) * (single nn' cn' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) *
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => (l D)⁻¹) (nn' + -nn) * (single 0 Z⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) := by
      rw [← hZ]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_monomialInverse_eq_factorization g' hcn hcn' nn nn' hPi
    rw [e]
    refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation _ hG₂).mul_mem ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation _ hG₂).mul_mem ((_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation _ hG₂).mul_mem (hdiv _ (ha₁ g' hg'))
      (hdiv _ hb₁)) ⟨0, by rw [pow_zero, one_mul]; exact htp⟩) ⟨1, ?_⟩
    have e2 : γ₁ * (γ₁ ^ Mζ * Z) * Z⁻¹ = γ₁ ^ (Mζ + 1) := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_pow_mul_inv_eq_pow_succ' _ _ _ hζ0
    rw [pow_one, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, e2, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow]
    exact Subalgebra.pow_mem _ (hYS hΓ₁) _
  obtain ⟨Mh, hMh⟩ := hSsat _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_of_mem_degreeZero hC3' hh')
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_pow, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero] at hMh
  have hh'' := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_degreeZero_of_single_zero_mem hC3 hMh
  generalize hH : (γ₁ * (γ₁ ^ Mζ * Z)) ^ Mh * h' = H at hh'' hMh
  have hH0 : H ≠ 0 := by rw [← hH]; exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hγ₁0 hζ₁0)) hh'0
  have hΓS : (single 0 (γ₁ * (γ₁ ^ Mζ * Z) * H) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_of_mem_degreeZero hC3 (C3.mul_mem (C3.mul_mem hγ₁C3 hζ) hh'')
  have hΓloc := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_localization _ h hΓS
  have hloc : ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h', ∃ M : ℕ,
      (single 0 (γ₁ * (γ₁ ^ Mζ * Z) * H) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ^ M * y ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.localization_saturated hΓloc (fun y hy => ?_) ⟨1, ?_⟩
    · obtain ⟨M, hM⟩ := hSsat y hy
      refine ⟨M, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_localization _ h ?_⟩
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_pow_mul_comm]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_of_mem_degreeZero hC3 hh'') _) hM
    · have e3 : γ₁ * (γ₁ ^ Mζ * Z) * H * h'⁻¹ = (γ₁ * (γ₁ ^ Mζ * Z)) ^ (Mh + 1) := by
        rw [← hH]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_pow_mul_inv_eq_pow_succ _ _ _ hh'0
      rw [pow_one, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mul_single_zero, e3]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_localization _ h (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.single_zero_mem_of_mem_degreeZero hC3 (C3.pow_mem (C3.mul_mem hγ₁C3 hζ) _))
  intro x hx
  have hx' : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h') (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h')) := by
    rw [← hL']; exact Submodule.subset_span hx
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.degree_zero_saturated hΓloc hloc (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.transitionSet_saturated C hΓloc hloc hy) hx'
  refine ⟨γ₁ * (γ₁ ^ Mζ * Z) * H, mul_ne_zero (mul_ne_zero hγ₁0 hζ₁0) hH0, ?_, M, ?_⟩
  · have hle : ∀ x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3'),
        x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) (((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') ∪ {h'⁻¹}) :=
      fun x hx => Algebra.adjoin_mono Set.subset_union_left hx
    have hγ₁Q := hle _ (hQ' _ (hO'C3' _ hγ₁inv))
    have hZQ := hle _ hζinvQ
    have e4 : (γ₁ * (γ₁ ^ Mζ * Z) * H)⁻¹ = γ₁⁻¹ * (γ₁⁻¹ ^ Mζ * Z⁻¹) * ((γ₁⁻¹ * (γ₁⁻¹ ^ Mζ * Z⁻¹)) ^ Mh * h'⁻¹) := by
      rw [← hH]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.inv_pow_mul_identity _ _ _ _ _
    rw [e4]
    have hh'Q : h'⁻¹ ∈ Algebra.adjoin Γ(W.variety.X, ⊤) (((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') ∪ {h'⁻¹}) :=
      Algebra.subset_adjoin (Or.inr rfl)
    have hA : γ₁⁻¹ * (γ₁⁻¹ ^ Mζ * Z⁻¹) ∈
        Algebra.adjoin Γ(W.variety.X, ⊤) (((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') ∪ {h'⁻¹}) :=
      Subalgebra.mul_mem _ hγ₁Q (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hγ₁Q _) hZQ)
    exact Subalgebra.mul_mem _ hA (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hA _) hh'Q)
  · have : (γ₁ * (γ₁ ^ Mζ * Z) * H) ^ M * x ∈ (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h⁻¹}))
        {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) := by rw [hL]; exact hM
    exact this

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.third_chart_overlap_direction (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) {C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))}
    {L L' : List (FractionRing Γ(W.variety.X, ⊤))} (hP : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3 L) (hP' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3' L') :
    ∀ x ∈ L', x ∈ Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3'))
      {g | g ∈ L} := by
  obtain ⟨O, l, Gn, cn, nn, hy, n, f, b, hfb, hsum, hspan⟩ := hP
  obtain ⟨O', l', Gn', cn', nn', hy', n', f', b', hfb', hsum', hspan'⟩ := hP'
  have hQ : ∀ x ∈ C3, x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hQ' : ∀ x ∈ C3', x ∈ Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ C3') :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.span_direction_of_partition_of_unity _ L L' f b f' b' (fun q => ⟨hQ _ (hfb q).1, hQ _ (hfb q).2⟩) hsum
    (fun q => ⟨hQ' _ (hfb' q).1, hQ' _ (hfb' q).2⟩) hsum'
    (fun p => Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {(f p)⁻¹})) ?_ ?_
  · intro q q' y hy
    have hg := Subalgebra.mul_mem _ (hQ _ (hfb q).1) (hQ' _ (hfb' q').1)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin (T := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation _ hg) ?_ (fun a => ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ a⟩) y hy
    rintro z (hz | hz)
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hQ _ hz⟩
    · rw [Set.mem_singleton_iff] at hz; subst hz
      refine ⟨1, ?_⟩
      by_cases h0 : f q = 0
      · rw [h0, inv_zero, mul_zero]; exact Subalgebra.zero_mem _
      · have : (f q * f' q') ^ 1 * (f q)⁻¹ = f' q' := by field_simp
        rw [this]; exact hQ' _ (hfb' q').1
  · intro q q' _ hf'0 x hx
    obtain ⟨γ, hγ0, hγinv, M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.third_chart_pair_overlap R W G C hy hy' (hfb' q').1 hf'0 (hspan q) (hspan' q') x hx
    refine ⟨γ, hγ0, ?_, M, hM⟩
    have hg := Subalgebra.mul_mem _ (hQ _ (hfb q).1) (hQ' _ (hfb' q').1)
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mem_of_mem_adjoin (T := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.saturation _ hg) ?_ (fun a => ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ a⟩) _ hγinv
    rintro z ((hz | hz) | hz)
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hQ _ hz⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact hQ' _ hz⟩
    · rw [Set.mem_singleton_iff] at hz; subst hz
      refine ⟨1, ?_⟩
      have : (f q * f' q') ^ 1 * (f' q')⁻¹ = f q := by field_simp
      rw [this]; exact hQ _ (hfb q).1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.overlap_second_third_charts_of_pairs : _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedListsSpanOverlap.{u} := by
  intro k _ _ p _ _ s j R W w G
  let _ := G.isDomain
  intro C _
  refine ⟨fun O₂ O₂' L L' hP hP' => le_antisymm ?_ ?_, fun C3 C3' L L' hP hP' => le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.second_chart_overlap_direction R W G C hP' hP x hx
    rwa [Set.union_comm] at this
  · rw [Submodule.span_le]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.second_chart_overlap_direction R W G C hP hP'
  · rw [Submodule.span_le]
    intro x hx
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.third_chart_overlap_direction R W G C hP' hP x hx
    rwa [Set.union_comm] at this
  · rw [Submodule.span_le]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.third_chart_overlap_direction R W G C hP hP'

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.ThirdChartDirection
