import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeProperties
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.AdjoinSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.SaturatedExtension
import Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.SaturationImage
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.EvenPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeSubalgebraFlat
open AddMonoidAlgebra

universe u

section

private theorem isUnit_single_of_ne_zero {K : Type u} [Field K] {r : ℕ} {c : K} (hc : c ≠ 0) (m : Fin r → ℤ) :
    IsUnit (AddMonoidAlgebra.single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
  isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-m) c⁻¹, by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]
    rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChange_flat_of_monomial_localization : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeFlatOfMonomialLocalization.{u} := by
  intro k K K' _ _ _ _ _ r R X φ B c m hc hs hRX hXY ψ hψ hfl
  let ψ' : X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X := ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ).comp X.val.toRingHom).codRestrict (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)
    (fun x => Algebra.subset_adjoin (Or.inl ⟨(x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), x.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)⟩))
  refine ⟨ψ', fun x => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).symm, ?_⟩
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.flat_of_saturated_extension (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ) R X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (AddMonoidAlgebra.single m c) hs (isUnit_single_of_ne_zero hc m)
    hRX (fun x hx => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInversion.exists_mul_pow_mem hc hs (hXY hx)).elim fun N hN => ⟨N, by rw [mul_comm]; exact hN N le_rfl⟩)
    (Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono (SetLike.coe_subset_coe.mpr hRX))))
    (fun x' hx' => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.mem_span_image_of_mem_adjoin (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ)
      (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)
      ((fun b => AddMonoidAlgebra.single 0 b) '' B) (fun x _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ x)
      (fun y hy => Algebra.subset_adjoin (Or.inr hy)) hx')
    ψ (fun x => (hψ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) hfl ψ' (fun _ => rfl)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChange_preserves_saturation : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangePreservesSaturation.{u} := by
  intro k K K' _ _ _ _ _ r X φ B a μ G hμ hG ψ hψ hfl z hz N hzN
  have htt : AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (AddMonoidAlgebra.single μ a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff) =
      (AddMonoidAlgebra.single μ (φ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq]
    simp
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.mem_span_saturation_image (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) X
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) ψ hψ hfl _ hμ _ htt G hG z hz N hzN

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeSubalgebraFlat
