import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CompExpansionRename
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitMultiples
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ₁ σ₂ : Type}

theorem prod_const_pow_eq_pow_degree (d : σ →₀ ℕ) (v : K) : d.prod (fun _ n => v ^ n) = v ^ d.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

theorem coeff_rescale_const (v : K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (rescale (fun _ => v) F) = v ^ d.degree * coeff d F := by
  rw [coeff_rescale, prod_const_pow_eq_pow_degree]

theorem eq_mapDomain_inl_add_mapDomain_inr (d : σ₁ ⊕ σ₂ →₀ ℕ) : d = Finsupp.mapDomain Sum.inl (Finsupp.sumFinsuppEquivProdFinsupp d).1 +
    Finsupp.mapDomain Sum.inr (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  ext x
  rcases x with a | b
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.mapDomain_of_notMem_range,
      Finsupp.fst_sumFinsuppEquivProdFinsupp, add_zero]
    rintro ⟨b, hb⟩; cases hb
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range,
      Finsupp.snd_sumFinsuppEquivProdFinsupp, zero_add]
    rintro ⟨a, ha⟩; cases ha

theorem degree_eq_sumFinsuppEquivProdFinsupp_add (d : σ₁ ⊕ σ₂ →₀ ℕ) : d.degree = (Finsupp.sumFinsuppEquivProdFinsupp d).1.degree +
    (Finsupp.sumFinsuppEquivProdFinsupp d).2.degree := by
  conv_lhs => rw [eq_mapDomain_inl_add_mapDomain_inr d]
  rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

theorem hasCoeffsIn_one (S : Subalgebra k K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d; rw [coeff_one]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_pow {S : Subalgebra k K} {W : MvPowerSeries σ K} (hW : HasCoeffsIn (S : Set K) W) (n : ℕ) :
    HasCoeffsIn (S : Set K) (W ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasCoeffsIn_one S
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hW

theorem hasCoeffsIn_rescale {S : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F) {c : K}
    (hc : c ∈ S) : HasCoeffsIn (S : Set K) (rescale (fun _ => c) F) := by
  intro d; rw [coeff_rescale_const]; exact S.mul_mem (S.pow_mem hc _) (hF d)

noncomputable def rescaleComp (v : K) (β : PowerSeriesHom k K σ) : PowerSeriesHom k K σ :=
  ((rescaleAlgHom (fun _ => v)).restrictScalars (⊥ : Subfield k)).comp β

theorem rescaleComp_apply (v : K) (β : PowerSeriesHom k K σ) (f : K) : rescaleComp v β f = rescaleFamily (fun _ => v) β f :=
  rescaleAlgHom_apply _ _

theorem isUnitMultiple_rescaleComp_iff {S : Set K} (v : K) (β : PowerSeriesHom k K σ) (m : K) :
    IsUnitMultiple S (rescaleComp v β) m ↔ IsUnitMultiple S (rescaleFamily (fun _ => v) β) m := by
  simp only [IsUnitMultiple, rescaleComp_apply]

theorem preserves_rescaleComp_iff {S : Set K} (v : K) (β : PowerSeriesHom k K σ) :
    Preserves (rescaleComp v β) S ↔ Preserves (rescaleFamily (fun _ => v) β) S := by
  simp only [Preserves, rescaleComp_apply]

theorem hasCoeffsIn_rescale_compExpansion (β : PowerSeriesHom k K σ₁) (τ : K → MvPowerSeries σ₂ K) (y : Subalgebra k K) {v : K} (hv : v ≠ 0)
    (hK : Preserves (rescaleFamily (fun _ => v) β) (y : Set K)) (hS : IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) β) v) (f : K)
    (hf : HasCoeffsIn (y : Set K) (rescale (fun _ => v) (τ f))) :
    HasCoeffsIn (y : Set K) (rescale (fun _ => v) (compExpansion β τ f)) := by
  obtain ⟨W, hW, -, hWv⟩ := isUnitMultiple_inv hv ((isUnitMultiple_rescaleComp_iff v β v).2 hS)
  have hKH := (preserves_rescaleComp_iff v β).2 hK
  intro d
  rw [coeff_rescale_const, coeff_compExpansion, degree_eq_sumFinsuppEquivProdFinsupp_add]
  set d1 := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  set d2 := (Finsupp.sumFinsuppEquivProdFinsupp d).2
  set g := v ^ d2.degree * coeff d2 (τ f) with hg
  have hgy : g ∈ y := by have := hf d2; rwa [coeff_rescale_const] at this
  have hc : coeff d2 (τ f) = g * v⁻¹ ^ d2.degree := by
    rw [hg, mul_comm (v ^ _), mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
  have key : v ^ d1.degree * coeff d1 (β (coeff d2 (τ f))) = coeff d1 (rescaleComp v β (coeff d2 (τ f))) := by
    rw [rescaleComp_apply, rescaleFamily, coeff_rescale_const]
  have h2 : rescaleComp v β (coeff d2 (τ f)) = C (v⁻¹ ^ d2.degree) * (rescaleComp v β g * W ^ d2.degree) := by
    rw [hc, map_mul, map_pow, hWv, mul_pow, map_pow]; ring
  have h3 : v ^ (d1.degree + d2.degree) * coeff d1 (β (coeff d2 (τ f))) =
      coeff d1 (rescaleComp v β g * W ^ d2.degree) := by
    rw [pow_add, mul_comm (v ^ d1.degree), mul_assoc, key, h2, coeff_C_mul, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hv, one_pow, one_mul]
  rw [h3]
  exact hasCoeffsIn_mul (hKH g hgy) (hasCoeffsIn_pow hW _) d1

theorem isUnitMultiple_rescaleFamily_compExpansion (β : PowerSeriesHom k K σ₁) (τ : K → MvPowerSeries σ₂ K) (y : Subalgebra k K) {v : K} (hv : v ≠ 0)
    (hK : Preserves (rescaleFamily (fun _ => v) β) (y : Set K)) (hS : IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) β) v) {m : K}
    (hm : IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) β) m) (hτ : IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) τ) m) :
    IsUnitMultiple (y : Set K) (rescaleFamily (fun _ => v) (compExpansion β τ)) m := by
  obtain ⟨W, hW, -, hWv⟩ := isUnitMultiple_inv hv ((isUnitMultiple_rescaleComp_iff v β v).2 hS)
  have hKH := (preserves_rescaleComp_iff v β).2 hK
  obtain ⟨Um, hUm, hUm1, hUmv⟩ := (isUnitMultiple_rescaleComp_iff v β m).2 hm
  obtain ⟨u, hu, hu1, huv⟩ := hτ
  let U : MvPowerSeries (σ₁ ⊕ σ₂) K := fun d =>
    coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (Um * rescaleComp v β (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 u) *
        W ^ (Finsupp.sumFinsuppEquivProdFinsupp d).2.degree)
  have hUc : ∀ d, coeff d U = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (Um * rescaleComp v β (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 u) *
        W ^ (Finsupp.sumFinsuppEquivProdFinsupp d).2.degree) := fun d => rfl
  refine ⟨U, fun d => ?_, ?_, ?_⟩
  · rw [hUc]
    exact hasCoeffsIn_mul (hasCoeffsIn_mul hUm (hKH _ (hu _))) (hasCoeffsIn_pow hW _) _
  · have h0 : Finsupp.sumFinsuppEquivProdFinsupp (0 : σ₁ ⊕ σ₂ →₀ ℕ) = (0, 0) := by
      ext a <;> simp [Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.snd_sumFinsuppEquivProdFinsupp]
    rw [← coeff_zero_eq_constantCoeff_apply, hUc, h0, map_zero Finsupp.degree, pow_zero, mul_one,
      coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hu1, map_one, mul_one, hUm1]
  · ext d
    rw [rescaleFamily, coeff_rescale_const, coeff_compExpansion, degree_eq_sumFinsuppEquivProdFinsupp_add, coeff_C_mul, hUc]
    set d1 := (Finsupp.sumFinsuppEquivProdFinsupp d).1
    set d2 := (Finsupp.sumFinsuppEquivProdFinsupp d).2
    have hcu : coeff d2 (τ m) = m * coeff d2 u * v⁻¹ ^ d2.degree := by
      have := congrArg (coeff d2) huv
      rw [rescaleFamily, coeff_rescale_const, coeff_C_mul] at this
      rw [← this, mul_comm (v ^ _), mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, mul_one]
    have key : v ^ d1.degree * coeff d1 (β (coeff d2 (τ m))) = coeff d1 (rescaleComp v β (coeff d2 (τ m))) := by
      rw [rescaleComp_apply, rescaleFamily, coeff_rescale_const]
    have h2 : rescaleComp v β (coeff d2 (τ m)) =
        C (m * v⁻¹ ^ d2.degree) * (Um * rescaleComp v β (coeff d2 u) * W ^ d2.degree) := by
      rw [hcu, map_mul, map_mul, map_pow, hWv, hUmv, mul_pow]
      rw [show (C (m * v⁻¹ ^ d2.degree) : MvPowerSeries σ₁ K) = C m * C v⁻¹ ^ d2.degree by
        rw [map_mul, map_pow]]
      ring
    rw [pow_add, mul_comm (v ^ d1.degree), mul_assoc, key, h2, coeff_C_mul]
    rw [show v ^ d2.degree * (m * v⁻¹ ^ d2.degree * coeff d1 (Um * rescaleComp v β (coeff d2 u) * W ^ d2.degree)) =
      m * ((v ^ d2.degree * v⁻¹ ^ d2.degree) * coeff d1 (Um * rescaleComp v β (coeff d2 u) * W ^ d2.degree)) by ring]
    rw [← mul_pow, mul_inv_cancel₀ hv, one_pow, one_mul]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord
