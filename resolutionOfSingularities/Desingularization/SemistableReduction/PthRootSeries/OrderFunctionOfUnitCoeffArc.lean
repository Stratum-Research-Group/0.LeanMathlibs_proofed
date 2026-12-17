import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.ReductionOrder.PrimePowApprox
import Desingularization.ReductionOrder.ReductionLineOrder
import Desingularization.SemistableReduction.PthRootSeries.TaylorMapInCoordinates
import Desingularization.SemistableReduction.PthRootSeries.JacobianOfSubstitution
import Desingularization.SemistableReduction.PthRootSeries.TaylorBasisCoordMatrix
import Desingularization.SemistableReduction.PthRootSeries.LineTaylorExpansion
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
import Desingularization.HahnEmbedding.ResidueAutomorphism
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.CoordinateLineTaylorExpansion Desingularization.NilpotentDerivations.OrderIdeals

theorem existsOrderFunctionOfUnitCoeffArc_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsOrderFunctionOfUnitCoeffArc k p := by
  intro j P _ _ _ β β' w T i lam U hBig hq hβ' hJ hT _hlam hU hUl hUn
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace P := Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨hw, -, ⟨d, bas, hbas, hdec, hiso⟩, e, c, hc1, hrad⟩ := id hq
  have hQ : Desingularization.NilpotentDerivations.OrderIdeals.IsQuotientBasis w bas := ⟨hw, hbas, hdec, hiso⟩
  have hβeq : β = fun m => subst w (β' m) := funext fun m => (hβ' m).2
  subst hβeq
  have hb' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) := fun m => (hβ' m).1
  have hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := hasDominantConstantCoeff_jacobian_of_subst hq hb' hJ
  have hT' : IsTaylorExpansionInCoords β' (taylorMap hJ') := isTaylorExpansionInCoords_taylorMap hJ'
  have hbβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w (β' m)) := fun m => Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw (hb' m)
  have hTb : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (T f)) := fun f hf K => isBounded_coeff_of_isTaylorExpansionInCoords hbβ hJ T hT hf K
  have hT'b : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∀ K, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (coeff K (taylorMap hJ' g)) := fun g hg K =>
    isBounded_coeff_taylorMap hb' hJ' hg K
  have hcomp := coeff_apply_subst_eq_subst_coeff hq hJ' hT hT'
  have hc0 : 0 ≤ c := by
    obtain ⟨g, _, hb⟩ := hrad 0 (fun I => by simp)
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans hb
  have hd : d ≠ 0 := by
    rintro rfl
    obtain ⟨cc, _, h1⟩ := hdec 1 Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
    simp at h1
  have hr : Desingularization.NilpotentDerivations.OrderIdeals.PowApproxByPullback w (p ^ (e + d)) c := Desingularization.NilpotentDerivations.OrderIdeals.powApproxByPullback_prime_pow_add hw hc0 hc1.le hrad d
  have hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0 := fun m => (hU m).1
  have hUi : ∀ m, Desingularization.NilpotentDerivations.OrderIdeals.HasIntegralCoeffs (U m) := fun m => (hU m).2
  have hqk : p ^ (e + d) = p ^ (e + d) := rfl
  refine ⟨Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder w U (p ^ (e + d)) c, fun f g hf hg => ⟨Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder_mul hq hU0 hUi hr hc1 hqk hf hg,
    Desingularization.NilpotentDerivations.OrderIdeals.min_reductionLineOrder_le_add hq hU0 hUi hr hc1 hqk hf hg⟩, fun f hf => Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder_eq_zero_iff hq hU0 hUi hr hc1 hqk hf,
    fun f hf hs => Desingularization.NilpotentDerivations.OrderIdeals.reductionLineOrder_eq_top_of_forall_norm_coeff_lt_one hq hU0 hUi hr hc1 hqk hf hs, ?_, Desingularization.NilpotentDerivations.OrderIdeals.exists_reductionLineOrder_X_ne_top hq hU0 hUi hr hc1 hqk hUn⟩
  intro N f hf hk m hm
  have hkN := isKilledByHasseDerivs_subst_norm hQ i hT.1 hTb hT'b hcomp (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_of_hasIntegralCoeffs hf) hk
  have hx := coeff_lineEvalAlgHom_eq_zero_of_isKilledByHasseDerivs hT hJ.1 i lam hkN
  rw [lineEvalAlgHom_subst (fun m => (hw m).2) hT hJ'.1 hU0 hUl] at hx
  have hrel := Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder_eq_of_isCloseCoeffwise (Desingularization.NilpotentDerivations.OrderIdeals.isCloseCoeffwise_subst_relNorm_pow hQ hU0 hUi hr hc1 hf)
  rw [Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder_pow (Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_subst_of_norm_coeff_le_one hU0 hUi (Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_relNorm hQ hf)), Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder_pow (Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_lineRestriction hq hU0 hUi hr hf)] at hrel
  have hm' : Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder (Desingularization.NilpotentDerivations.OrderIdeals.lineRestriction w U (p ^ (e + d)) c f) = m := hm
  rw [hm'] at hrel
  have hq0 : (p ^ (e + d) : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hfin : Desingularization.NilpotentDerivations.OrderIdeals.reductionOrder (subst U (Desingularization.NilpotentDerivations.OrderIdeals.relNorm w bas f)) ≠ ⊤ := by
    intro htop
    rw [htop, ENat.mul_top (by exact_mod_cast hq0)] at hrel
    have e2 : (d : ℕ∞) * m = ((d * m : ℕ) : ℕ∞) := by push_cast; rfl
    rw [e2] at hrel
    exact ENat.coe_ne_top _ hrel.symm
  obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hm'] at hrel
  have hnat : p ^ (e + d) * m' = d * m := by exact_mod_cast hrel
  exact Desingularization.NilpotentDerivations.OrderIdeals.pow_dvd_of_mul_eq_pow_mul (Fact.out : p.Prime) hd (by omega) hnat.symm (Desingularization.NilpotentDerivations.OrderIdeals.dvd_reductionOrder_of_coeff_eq_zero hx hm'.symm)

end Desingularization.SemistableReduction.ArtinSchreierDiscs
