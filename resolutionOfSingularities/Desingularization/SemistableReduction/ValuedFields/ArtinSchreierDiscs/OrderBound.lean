import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PrimeOrderDivisibility
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationOrder
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LinearChangeOfCoordinates
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.JacobianSubstitution
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.BaseChangeCoordinates
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuadraticCoordinateMaps
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GaloisSystemResidue
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition

theorem exists_order_bound {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    IsOrdinaryValuation k p := by
  intro j P _ _ _ β β' w T i lam U hBig hq hβ' hJ hT _hlam hU hUl hUn
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.ConstantCoeffResidue.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, e, c, hc1, hrad⟩ := id hq
  have hQ : AdaptedBasis w bas := ⟨hw, hbas, hdec, hiso⟩
  have hβeq : β = fun m => subst w (β' m) := funext fun m => (hβ' m).2
  subst hβeq
  have hb' : ∀ m, IsBounded (β' m) := fun m => (hβ' m).1
  have hJ' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β') := constantCoeff_jacobian_div hq hb' hJ
  have hT' : IsBoundedTaylorSeries β' (taylorMap hJ') := isTaylorBounded_taylorMap hJ'
  have hbβ : ∀ m, IsBounded (subst w (β' m)) := fun m => isBounded_subst hw (hb' m)
  have hTb : ∀ f, IsBounded f → ∀ K, IsBounded (coeff K (T f)) := fun f hf K => taylor_bounded hbβ hJ T hT hf K
  have hT'b : ∀ g, IsBounded g → ∀ K, IsBounded (coeff K (taylorMap hJ' g)) := fun g hg K =>
    taylorMap_bounded hb' hJ' hg K
  have hcomp := taylor_subst_comm hq hJ' hT hT'
  have hc0 : 0 ≤ c := by
    obtain ⟨g, _, hb⟩ := hrad 0 (fun I => by simp)
    exact (supNorm_nonneg _).trans hb
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨cc, _, h1⟩ := hdec 1 hasBoundedCoeffs_one
    simp at h1
  have hr : radius w (p ^ (e + d)) c := radical_pow hw hc0 hc1.le hrad d
  have hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0 := fun m => (hU m).1
  have hUi : ∀ m, IsIntegralPolynomial (U m) := fun m => (hU m).2
  have hqk : p ^ (e + d) = p ^ (e + d) := rfl
  refine ⟨valuationOrder w U (p ^ (e + d)) c, fun f g hf hg => ⟨order_mul_eq_add hq hU0 hUi hr hc1 hqk hf hg,
    order_add_ge_min hq hU0 hUi hr hc1 hqk hf hg⟩, fun f hf => Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition.order_zero hq hU0 hUi hr hc1 hqk hf,
    fun f hf hs => order_top hq hU0 hUi hr hc1 hqk hf hs, ?_, order_X hq hU0 hUi hr hc1 hqk hUn⟩
  intro N f hf hk m hm
  have hkN := Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition.norm_eq_zero hQ i hT.1 hTb hT'b hcomp (hasBoundedCoeffs_of_isIntegral hf) hk
  have hx := evalLeft_eq_zero_of_vanishing hT hJ.1 i lam hkN
  rw [evalLeft_subst (fun m => (hw m).2) hT hJ'.1 hU0 hUl] at hx
  have hrel := order_congr (valuation_norm_psi hQ hU0 hUi hr hc1 hf)
  rw [order_pow (isIntegralSeries_subst hU0 hUi (norm_isIntegral hQ hf)), order_pow (isIntegral_changeOfVariables hq hU0 hUi hr hf)] at hrel
  have hm' : polynomialOrder (psi w U (p ^ (e + d)) c f) = m := hm
  rw [hm'] at hrel
  have hq0 : (p ^ (e + d) : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hfin : polynomialOrder (subst U (norm w bas f)) ≠ ⊤ := by
    intro htop
    rw [htop, ENat.mul_top (by exact_mod_cast hq0)] at hrel
    have e2 : (d : ℕ∞) * m = ((d * m : ℕ) : ℕ∞) := by push_cast; rfl
    rw [e2] at hrel
    exact ENat.coe_ne_top _ hrel.symm
  obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hm'] at hrel
  have hnat : p ^ (e + d) * m' = d * m := by exact_mod_cast hrel
  exact dvd_of_mul_eq (Fact.out : p.Prime) hd (by omega) hnat.symm (dvd_primeOrder hx hm'.symm)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
