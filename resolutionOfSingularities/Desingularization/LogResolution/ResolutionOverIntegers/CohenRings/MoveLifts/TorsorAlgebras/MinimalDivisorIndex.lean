import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DominationInNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
namespace MonomialPullback

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart 

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] (AA : Subalgebra k K) {r : ℕ} (X : Fin r → K)
  (hX : ∀ i, X i ∈ AA)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.CoordDvd (l i : Fin r) : Prop := (⟨X l, hX l⟩ : AA) ∣ ⟨X i, hX i⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.IsMinimalDivisorIndex (i : Fin r) : Prop := ∀ l < i, ¬ CoordDvd AA X hX l i

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.minDivisorIndex (i : Fin r) : Fin r :=
  (wellFounded_lt : WellFounded ((· < ·) : Fin r → Fin r → Prop)).min {l | CoordDvd AA X hX l i} ⟨i, dvd_refl _⟩

variable {AA X hX}
variable (hPr : ∀ i, Prime (⟨X i, hX i⟩ : AA))
include hPr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.coordDvd_symm {l i : Fin r} (h : CoordDvd AA X hX l i) : CoordDvd AA X hX i l :=
  dvd_of_prime_dvd_prime (hPr l) (hPr i) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.coordDvd_trans {a b c : Fin r} (h1 : CoordDvd AA X hX a b) (h2 : CoordDvd AA X hX b c) : CoordDvd AA X hX a c :=
  dvd_trans h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.coordDvd_minDivisorIndex (i : Fin r) : CoordDvd AA X hX (minDivisorIndex AA X hX i) i := by
  unfold minDivisorIndex
  exact WellFounded.min_mem _ {l | CoordDvd AA X hX l i} _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.isMinimalDivisorIndex_minDivisorIndex (i : Fin r) : IsMinimalDivisorIndex AA X hX (minDivisorIndex AA X hX i) := by
  classical
  intro l hl hd
  have hli : CoordDvd AA X hX l i := coordDvd_trans hPr hd (coordDvd_minDivisorIndex hPr i)
  unfold minDivisorIndex at hl
  exact WellFounded.not_lt_min _ {l | CoordDvd AA X hX l i} hli hl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.not_coordDvd_of_isMinimalDivisorIndex_of_ne {e e' : Fin r} (he : IsMinimalDivisorIndex AA X hX e) (he' : IsMinimalDivisorIndex AA X hX e') (hne : e ≠ e') :
    ¬ CoordDvd AA X hX e e' := by
  intro h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact he' e hlt h
  · exact he e' hlt (coordDvd_symm hPr h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_isUnitIn_eq_mul_minDivisorIndex (i : Fin r) : ∃ w : K, IsUnitIn AA w ∧ X i = w * X (minDivisorIndex AA X hX i) := by
  obtain ⟨c, hc⟩ := coordDvd_minDivisorIndex hPr i
  obtain ⟨d, hd⟩ := coordDvd_symm hPr (coordDvd_minDivisorIndex hPr i)
  have h0 : (⟨X i, hX i⟩ : AA) ≠ 0 := (hPr i).ne_zero
  have hcd : c * d = 1 := by
    have : (⟨X i, hX i⟩ : AA) * 1 = ⟨X i, hX i⟩ * (c * d) := by
      conv_lhs => rw [mul_one, hc]
      rw [hd]; ring
    exact (mul_left_cancel₀ h0 this).symm
  have hc0 : (c : K) ≠ 0 := fun h => by
    have := congrArg Subtype.val hcd
    simp [h] at this
  have hinv : (c : K)⁻¹ = d := by
    have := congrArg Subtype.val hcd
    push_cast at this
    exact inv_eq_of_mul_eq_one_right this
  refine ⟨c, ⟨c.2, hc0, by rw [hinv]; exact d.2⟩, ?_⟩
  have := congrArg Subtype.val hc
  push_cast at this
  rw [this, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_isUnitIn_mul_monomial_of_pow_eq_mul {R : Subalgebra k K} (hR : R ∈ spec AA) (α : Fin r → ℕ) {y c : K} (hy : y ∈ R) (hc : c ∈ R)
    {N : ℕ} (h : (∏ i, X i ^ α i) ^ N = c * y) : ∃ (u : K) (c' : Fin r → ℕ), IsUnitIn R u ∧ y = u * ∏ i, X i ^ c' i := by
  obtain ⟨P, hP, rfl⟩ := hR
  let xR : Fin r → localizationAt AA P := fun i => ⟨X i, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_localizationAt AA P (hX i)⟩
  have hxR : ∀ i, Prime (xR i) ∨ IsUnit (xR i) := fun i => prime_or_isUnit_localizationAt hP (hPr i)
  have e2 : ∏ i, X i ^ (N * α i) = (∏ i, X i ^ α i) ^ N := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => pow_mul' _ _ _
  have hdvd : (⟨y, hy⟩ : localizationAt AA P) ∣ ∏ i, xR i ^ (N * α i) := by
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    have e : ((∏ i, xR i ^ (N * α i) : localizationAt AA P) : K) = ∏ i, X i ^ (N * α i) := by
      simp only [xR, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    show _ = y * c
    rw [e, e2, h, mul_comm]
  obtain ⟨u, c', hu, hyu⟩ := exists_eq_unit_mul_prod_pow_of_dvd_prod_pow xR hxR (fun i => N * α i) Finset.univ ⟨y, hy⟩ hdvd
  refine ⟨u, c', isUnitIn_of_isUnit hu, ?_⟩
  have := congrArg Subtype.val hyu
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, xR] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.MonomialPullback.exists_monomial_of_isMinimalDivisorIndex {R : Subalgebra k K} (hAR : AA ≤ R) {y u : K} (c : Fin r → ℕ) (hu : IsUnitIn R u)
    (hy : y = u * ∏ i, X i ^ c i) :
    ∃ (U : K) (C : Fin r → ℕ), IsUnitIn R U ∧ y = U * ∏ e, X e ^ C e ∧ ∀ e, ¬ IsMinimalDivisorIndex AA X hX e → C e = 0 := by
  classical
  choose w hw hwX using exists_isUnitIn_eq_mul_minDivisorIndex hPr
  refine ⟨u * ∏ i, w i ^ c i, fun e => ∑ i ∈ Finset.univ.filter (fun i => minDivisorIndex AA X hX i = e), c i,
    isUnitIn_mul hu (isUnitIn_prod _ _ fun i _ => isUnitIn_pow (isUnitIn_mono hAR (hw i)) _), ?_, ?_⟩
  · beta_reduce
    rw [hy, mul_assoc, ← prod_pow_comp_eq_prod_pow_sum_fiber X (minDivisorIndex AA X hX) c, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hwX i, mul_pow]
  · intro e he
    apply Finset.sum_eq_zero
    intro i hi
    exact absurd ((Finset.mem_filter.1 hi).2 ▸ isMinimalDivisorIndex_minDivisorIndex hPr i) he

end

end MonomialPullback
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
