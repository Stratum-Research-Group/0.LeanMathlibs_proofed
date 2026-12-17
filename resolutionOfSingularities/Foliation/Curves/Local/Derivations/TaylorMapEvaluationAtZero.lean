import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.Local.Derivations.TaylorMapPartialDerivative
import Foliation.Curves.Local.Derivations.IteratedLevelEvaluation

universe u

open MvPowerSeries

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

open Classical

structure TaylorExpansionHypotheses (c : TowerChart F T) : Prop where
  isStandardFramedSetup : IsStandardFramedSetup K F
  monomialExpansionFacts : MonomialExpansionFacts K F
  blockRingHenselisationOverHenselianBase : BlockRingHenselisationOverHenselianBase K F
  chartRingsRegularHenselisation : ChartRingsRegularHenselisation K F
  chartDerivationLatticeBasis : ChartDerivationLatticeBasis K F
  isTower : T.IsBlockTower F
  isChart : c.IsTowerChart

variable {c : TowerChart F T}

theorem TaylorExpansionHypotheses.toEvHyp (H : c.TaylorExpansionHypotheses) : c.EvaluationHypotheses := ⟨H.isStandardFramedSetup, H.blockRingHenselisationOverHenselianBase, H.chartRingsRegularHenselisation, H.isTower, H.isChart⟩
theorem TaylorExpansionHypotheses.toIotaHyp (H : c.TaylorExpansionHypotheses) : c.PowerSeriesEmbeddingHypotheses := ⟨H.isStandardFramedSetup, H.monomialExpansionFacts, H.chartRingsRegularHenselisation, H.isTower, H.isChart⟩
theorem TaylorExpansionHypotheses.toTaylorMapWithBasisDerivations (H : c.TaylorExpansionHypotheses) : c.PowerSeriesEmbeddingDerivationHypotheses := ⟨H.toIotaHyp, H.chartDerivationLatticeBasis⟩

def MonomialFreeOfBlocksFrom (j : ℕ) (m : RegularParameterIndex F T →₀ ℕ) : Prop := ∀ p : T.Index, j ≤ p.1.val → m (Sum.inr p) = 0

variable (H : c.TaylorExpansionHypotheses) {j : ℕ} (hj : j ≤ T.numBlocks)

noncomputable def evalFromHom : c.stageRing T.numBlocks →+* c.stageRing T.numBlocks where
  toFun h := ⟨c.evalFrom j h, c.R_mono hj ((H.toEvHyp.evalFromProperties j hj).map_mem h h.2)⟩
  map_one' := Subtype.ext ((H.toEvHyp.evalFromProperties j hj).fixes 1 (Subalgebra.one_mem _))
  map_mul' a b := Subtype.ext ((H.toEvHyp.evalFromProperties j hj).map_mul a a.2 b b.2)
  map_zero' := Subtype.ext ((H.toEvHyp.evalFromProperties j hj).fixes 0 (Subalgebra.zero_mem _))
  map_add' a b := Subtype.ext ((H.toEvHyp.evalFromProperties j hj).map_add a a.2 b b.2)

theorem evalFromHom_apply (h : c.stageRing T.numBlocks) : ((evalFromHom H hj h : c.stageRing T.numBlocks) : Ω) = c.evalFrom j h := rfl

theorem evalFromHom_regularParameter (e : RegularParameterIndex F T) :
    evalFromHom H hj (regularParameter e) = if ∃ p : T.Index, e = Sum.inr p ∧ j ≤ p.1.val then 0 else regularParameter e := by
  have P := H.toEvHyp.evalFromProperties j hj
  apply Subtype.ext
  rw [evalFromHom_apply]
  rcases e with i | p
  · rw [if_neg (by rintro ⟨p, hp, -⟩; cases hp)]
    exact P.fixes _ (c.xp_mem_R i j)
  · by_cases hp : j ≤ p.1.val
    · rw [if_pos ⟨p, rfl, hp⟩]; exact P.kills_u p hp
    · rw [if_neg (by rintro ⟨q, hq, hq'⟩; cases hq; exact hp hq')]
      exact P.fixes _ (c.u_mem_R p (by omega))

theorem evalFromHom_of_mem_kap {a : Ω} (ha : a ∈ c.residueField) (h : a ∈ c.stageRing T.numBlocks) : evalFromHom H hj ⟨a, h⟩ = ⟨a, h⟩ :=
  Subtype.ext ((H.toEvHyp.evalFromProperties j hj).fixes a (c.kap_subset_R j ha))

theorem evalFromHom_polyEvalInChartRing_monomial (m : RegularParameterIndex F T →₀ ℕ) (a : c.residueField) :
    evalFromHom H hj (polyEvalInChartRing H.toIotaHyp (MvPolynomial.monomial m a)) =
      if MonomialFreeOfBlocksFrom j m then polyEvalInChartRing H.toIotaHyp (MvPolynomial.monomial m a) else 0 := by
  classical
  rw [polyEvalInChartRing_monomial H.toIotaHyp, map_mul, map_prod, evalFromHom_of_mem_kap H hj (a := algebraMap c.residueField Ω a) a.2]
  split_ifs with hu
  · congr 1
    refine Finset.prod_congr rfl fun e he => ?_
    rw [map_pow, evalFromHom_regularParameter, if_neg]
    rintro ⟨p, rfl, hp⟩
    exact (Finsupp.mem_support_iff.mp he) (hu p hp)
  · simp only [MonomialFreeOfBlocksFrom, not_forall] at hu
    obtain ⟨p, hp, hne⟩ := hu
    rw [Finset.prod_eq_zero (i := Sum.inr p) (Finsupp.mem_support_iff.mpr hne), MulZeroClass.mul_zero]
    rw [map_pow, evalFromHom_regularParameter, if_pos ⟨p, rfl, hp⟩, zero_pow hne]

noncomputable def partFreeOfBlocksFrom (j : ℕ) (Q : MvPolynomial (RegularParameterIndex F T) c.residueField) :
    MvPolynomial (RegularParameterIndex F T) c.residueField :=
  ∑ m ∈ Q.support, if MonomialFreeOfBlocksFrom j m then MvPolynomial.monomial m (MvPolynomial.coeff m Q) else 0

theorem coeff_partFreeOfBlocksFrom (Q : MvPolynomial (RegularParameterIndex F T) c.residueField) (m : RegularParameterIndex F T →₀ ℕ) :
    MvPolynomial.coeff m (partFreeOfBlocksFrom j Q) = if MonomialFreeOfBlocksFrom j m then MvPolynomial.coeff m Q else 0 := by
  classical
  unfold partFreeOfBlocksFrom
  rw [MvPolynomial.coeff_sum]
  simp only [apply_ite (MvPolynomial.coeff m), MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply]
  by_cases hm : m ∈ Q.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.mp hm, ite_self]
    refine Finset.sum_eq_zero fun b hb => ?_
    have : b ≠ m := fun h => hm (h ▸ hb)
    simp [this]

theorem evalFromHom_polyEvalInChartRing (Q : MvPolynomial (RegularParameterIndex F T) c.residueField) :
    evalFromHom H hj (polyEvalInChartRing H.toIotaHyp Q) = polyEvalInChartRing H.toIotaHyp (partFreeOfBlocksFrom j Q) := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [polyEvalInChartRing_sum, map_sum, partFreeOfBlocksFrom, polyEvalInChartRing_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [evalFromHom_polyEvalInChartRing_monomial]
  split_ifs <;> simp [show polyEvalInChartRing H.toIotaHyp 0 = 0 from Subtype.ext (map_zero _)]

theorem map_evalFromHom_regularParameterIdeal_pow_le (n : ℕ) : Ideal.map (evalFromHom H hj) (regularParameterIdeal c ^ n) ≤ regularParameterIdeal c ^ n := by
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [regularParameterIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
  rw [evalFromHom_regularParameter]
  split_ifs
  · exact zero_mem _
  · exact regularParameter_mem_regularParameterIdeal e

theorem coeff_iota_evalFromHom (g : c.stageRing T.numBlocks) (m : RegularParameterIndex F T →₀ ℕ) :
    coeff m (chartRingToPowerSeries H.toIotaHyp (evalFromHom H hj g)) = if MonomialFreeOfBlocksFrom j m then coeff m (chartRingToPowerSeries H.toIotaHyp g) else 0 := by
  obtain ⟨Q, hQ⟩ := exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_pow H.toIotaHyp (m.degree + 1) g
  have hg : g = (g - polyEvalInChartRing H.toIotaHyp Q) + polyEvalInChartRing H.toIotaHyp Q := by ring
  have h1 : coeff m (chartRingToPowerSeries H.toIotaHyp (g - polyEvalInChartRing H.toIotaHyp Q)) = 0 :=
    coeff_iota_eq_zero_of_mem_regularParameterIdeal_pow H.toIotaHyp hQ m (Nat.lt_succ_self _)
  have h2 : coeff m (chartRingToPowerSeries H.toIotaHyp (evalFromHom H hj (g - polyEvalInChartRing H.toIotaHyp Q))) = 0 :=
    coeff_iota_eq_zero_of_mem_regularParameterIdeal_pow H.toIotaHyp (map_evalFromHom_regularParameterIdeal_pow_le H hj _ (Ideal.mem_map_of_mem _ hQ)) m (Nat.lt_succ_self _)
  rw [hg, map_add, map_add, evalFromHom_polyEvalInChartRing, map_add, map_add, map_add, h1, h2, zero_add, zero_add,
    chartRingToPowerSeries_polyEvalInChartRing, chartRingToPowerSeries_polyEvalInChartRing, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_partFreeOfBlocksFrom]

end TowerChart

end Foliation.Curves.Local.Derivations
