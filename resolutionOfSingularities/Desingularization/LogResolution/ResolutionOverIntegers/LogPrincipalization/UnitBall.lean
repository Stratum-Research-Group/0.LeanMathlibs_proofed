import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_isNormalAffineChart_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hc, e⟩, -⟩ := hW
  rw [e] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, by rw [e]; exact Set.subset_biUnion_of_mem hA⟩

theorem isLocalSubalgebra_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := exists_isNormalAffineChart_of_mem hW hR
  exact (NormalAffineChart.mem_spec_iff.1 hRA).1

theorem subset_of_isCoherentIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) {R : Subalgebra k K}
    (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem hW hR
  obtain ⟨S, -, hS, -, e⟩ := hJ A hA hAW
  rw [e R hRA]
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact NormalAffineChart.le_of_mem_spec hRA (hS hy)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem r.2 ha

theorem toFun_neg (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have hm : (-1 : K) ∈ w.R := neg_mem (one_mem _)
  have h1 : w.v (-1) = 1 := by
    have e := w.mul (-1) hm (-1) hm
    rw [neg_one_mul, neg_neg, w.one] at e
    nlinarith [w.nonneg (-1)]
  rw [neg_eq_neg_one_mul, w.mul _ hm _ hx, h1, one_mul]

theorem isUnitIn_point_of_toFun_ne_zero {w : LocalSeminorm k K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra h'; exact h ((w.supp x hx).2 h')

def unitBall (w : LocalSeminorm k K) : Subalgebra k K where
  carrier := {x | x ∈ w.R ∧ w.v x ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [w.mul a ha b hb]
    nlinarith [w.nonneg a, w.nonneg b]
  add_mem' := by
    rintro a b ⟨ha, ha1⟩ ⟨hb, hb1⟩
    exact ⟨add_mem ha hb, (w.add a ha b hb).trans (max_le ha1 hb1)⟩
  algebraMap_mem' c := ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem toFun_inv_mul_toFun_of_isUnitIn {w : LocalSeminorm k K} {x : K} (hx : IsUnitIn w.R x) : w.v x⁻¹ * w.v x = 1 := by
  rw [← w.mul _ hx.2.2 _ hx.1, inv_mul_cancel₀ hx.2.1, w.one]

theorem isUnitIn_unitBall_of_toFun_eq_one {w : LocalSeminorm k K} {x : K} (hx : x ∈ w.R) (h1 : w.v x = 1) : IsUnitIn (unitBall w) x := by
  have hu := isUnitIn_point_of_toFun_ne_zero hx (by rw [h1]; exact one_ne_zero)
  have := toFun_inv_mul_toFun_of_isUnitIn hu
  rw [h1, mul_one] at this
  exact ⟨⟨hx, h1.le⟩, hu.2.1, ⟨hu.2.2, this.le⟩⟩

theorem isLocalSubalgebra_unitBall (w : LocalSeminorm k K) : IsLocalSubalgebra (unitBall w) := by
  rintro x ⟨hx, hx1⟩
  rcases hx1.lt_or_eq with h | h
  · right
    have hm : 1 - x ∈ w.R := sub_mem (one_mem _) hx
    have e1 : w.v (1 - x) ≤ 1 := by
      have := w.add 1 (one_mem _) (-x) (neg_mem hx)
      rw [← sub_eq_add_neg, w.one, toFun_neg w hx] at this
      exact this.trans (max_le le_rfl hx1)
    have e2 : 1 ≤ w.v (1 - x) := by
      have := w.add (1 - x) hm x hx
      rw [sub_add_cancel, w.one] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · linarith
    exact isUnitIn_unitBall_of_toFun_eq_one hm (le_antisymm e1 e2)
  · left; exact isUnitIn_unitBall_of_toFun_eq_one hx h

theorem unitBall_dominates_of_isCentredAt {w : LocalSeminorm k K} {R : Subalgebra k K} (c : w.IsCentredAt R) : Dominates (unitBall w) R := by
  refine ⟨fun x hx => ⟨c.1 hx, (c.2 x hx).1⟩, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨⟨c.1 hx, (c.2 x hx).1⟩, fun hu => ?_⟩
  have hlt := (c.2 x hx).2.2 hnu
  have := toFun_inv_mul_toFun_of_isUnitIn (w := w) ⟨c.1 hx, hu.2.1, hu.2.2.1⟩
  have h2 := hu.2.2.2
  nlinarith [w.nonneg x, w.nonneg x⁻¹]

theorem eq_of_isCentredAt {W : PointSpace k K} (hW : IsNormalVariety W) {w : LocalSeminorm k K} {R R' : Subalgebra k K} (hR : R ∈ W)
    (hR' : R' ∈ W) (c : w.IsCentredAt R) (c' : w.IsCentredAt R') : R = R' := by
  obtain ⟨O, hO, hd⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates (isLocalSubalgebra_unitBall w)
  exact hW.2 R hR R' hR' O hO (NormalAffineChart.dominates_trans hd (unitBall_dominates_of_isCentredAt c)) (NormalAffineChart.dominates_trans hd (unitBall_dominates_of_isCentredAt c'))

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
