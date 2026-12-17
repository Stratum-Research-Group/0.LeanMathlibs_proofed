import Foliation.AllRanks.Global.Stages.DecompositionGroupStability

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem toE_awayE (K : IntermediateField k E) (A0 : Subalgebra k K) (v : K) :
    Statement.mapToExtension K (awayE A0 v) = awayE (Statement.mapToExtension K A0) (v : E) := by
  unfold awayE Statement.mapToExtension
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, map_inv₀]
  rfl

theorem dominates_toE_restrictK (K : IntermediateField k E) (T : Subalgebra k E) :
    Dominates T (Statement.mapToExtension K (restrictK K T)) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy; exact hz
  · obtain ⟨⟨z, hz, rfl⟩, hU⟩ := hy
    refine ⟨hz, fun hT => hU ⟨⟨z, hz, rfl⟩, hT.2.1, ⟨z⁻¹, ?_, map_inv₀ K.val z⟩⟩⟩
    show K.val z⁻¹ ∈ T
    rw [map_inv₀]; exact hT.2.2

theorem liesOver_of_dominates_restrictK (K : IntermediateField k E) {C : Subalgebra k E} {Q : Ideal C} {R : Subalgebra k K}
    (h : Dominates (restrictK K (locE C Q)) R) : LiesOverPoint K C Q R :=
  dominates_trans_subalgebraE (dominates_toE_restrictK K (locE C Q)) (dominates_toE_of_dominates K h)

theorem awayE_eq_of_eq_mul_unit_pow {C : Subalgebra k E} {w b g : E} (hb : b ∈ C) (hg : g ∈ C) (hgi : g⁻¹ ∈ C)
    (hw0 : w ≠ 0) (hb0 : b ≠ 0) (hg0 : g ≠ 0) {n : ℕ} (hwb : w = b * g⁻¹ ^ n) : awayE C w = awayE C b := by
  have hwC : w ∈ C := by rw [hwb]; exact C.mul_mem hb (C.pow_mem hgi n)
  apply le_antisymm
  · refine CentreLocus.awayE_le_of_inv_mem (subalgebra_le_awayE C b) ?_
    have e : w⁻¹ = g ^ n * b⁻¹ := by rw [hwb, mul_inv, inv_pow, inv_inv, mul_comm]
    rw [e]
    exact (awayE C b).mul_mem (subalgebra_le_awayE C b (C.pow_mem hg n)) (inv_mem_awayE_self C b)
  · refine CentreLocus.awayE_le_of_inv_mem (subalgebra_le_awayE C w) ?_
    have e : b⁻¹ = w⁻¹ * g⁻¹ ^ n := by
      rw [hwb, mul_inv, ← inv_pow, inv_inv, mul_assoc, ← mul_pow, mul_inv_cancel₀ hg0, one_pow, mul_one]
    rw [e]
    exact (awayE C w).mul_mem (inv_mem_awayE_self C w) (subalgebra_le_awayE C w (C.pow_mem hgi n))

theorem isEtaleOverAt_of_two_zariskiCharts (K : IntermediateField k E) [Desingularization.PerfectBaseField k] (W Yl : Model k K) (hWv : IsNormalVariety W)
    (hYW : Yl ⊆ W) (A0 : Subalgebra k K) (hA0 : IsAffineChart A0) (hA0Y : spec A0 ⊆ Yl)
    {Ax Bx B : Subalgebra k E} (hAxBx : Ax ≤ Bx) (hA0Ax : Statement.mapToExtension K A0 ≤ Ax) (hBBx : B ≤ Bx)
    (hAxEt : IsEtaleOver (Statement.mapToExtension K A0) Ax) (hBxEt : IsEtaleOver B Bx)
    (Q' : Ideal Bx) (hQ' : Q'.IsPrime)
    (hB : EtaleOverCoarseAt K Yl B (idealSet (Q'.comap (Subalgebra.inclusion hBBx)))) :
    IsEtaleOverAt Ax Bx (idealSet Q') := by
  have hBase := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨A0', hA0', hA0'Y, g', hg'B, hg'Q, hA0'le, hA0'Et⟩ := hB
  rw [CentreLocus.idealSet_comap] at hg'Q
  have hg'Q' : g' ∉ idealSet Q' := fun h1 => hg'Q ⟨h1, hg'B⟩
  have hg'0 : g' ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hg'Q'
  set T : Subalgebra k E := locE Bx Q' with hTdef
  have hTloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T := (hBase.spec_iff.1 ⟨Q', hQ', rfl⟩).1
  have hSloc := isLocalSubalgebra_restrictK K hTloc
  have hBxT : Bx ≤ T := InvariantIdeals.self_le_localizationAt Bx Q'
  have hg'T : g'⁻¹ ∈ T := (isUnitIn_locE_of_not_mem Q' hQ' (hBBx hg'B) hg'Q').2.2
  have hBgT : awayE B g' ≤ T := CentreLocus.awayE_le_of_inv_mem (hBBx.trans hBxT) hg'T
  have hA0S : A0 ≤ restrictK K T := fun y hy => hBxT (hAxBx (hA0Ax ⟨y, hy, rfl⟩))
  have hA0'S : A0' ≤ restrictK K T := fun y hy => hBgT (hA0'le ⟨y, hy, rfl⟩)
  obtain ⟨R1, ⟨hR1, hd1⟩, -⟩ := hBase.centre hSloc hA0S
  obtain ⟨R2, ⟨hR2, hd2⟩, -⟩ := hBase.centre hSloc hA0'S
  have hlo1 : LiesOverPoint K Bx Q' R1 := liesOver_of_dominates_restrictK K hd1
  have hlo2 : LiesOverPoint K Bx Q' R2 := liesOver_of_dominates_restrictK K hd2
  have heq12 : R1 = R2 := CentreLocus.eq_of_liesOver_of_isVariety K W hWv (hYW (hA0Y hR1)) (hYW (hA0'Y hR2)) Bx Q' hQ' hlo1 hlo2
  obtain ⟨p1, hp1, hR1e⟩ := hR1
  obtain ⟨p2, hp2, hR2e⟩ := hR2
  obtain ⟨v, hv, hvp, w, hw, hwp, hvw⟩ :=
    exists_common_basicOpen_of_locAt_eq hA0.1 hA0'.1 hp1 hp2 (hR1e.symm.trans (heq12.trans hR2e))

  have hunit : ∀ z : K, z ∈ R1 → z ≠ 0 → z⁻¹ ∈ R1 → IsUnitIn T (z : E) := by
    intro z hz hz0 hzi
    refine ⟨hd1.1 hz, fun h0 => hz0 (Subtype.ext h0), ?_⟩
    have := hd1.1 hzi
    have e : ((z⁻¹ : K) : E) = (z : E)⁻¹ := map_inv₀ K.val z
    rw [← e]; exact this
  have hv0 : v ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hvp
  have hw0 : w ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hwp
  have hvU : IsUnitIn T (v : E) := by
    refine hunit v ?_ hv0 ?_
    · rw [hR1e]; exact InvariantIdeals.self_le_localizationAt A0 p1 hv
    · rw [hR1e]; exact InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨v, hv⟩ : A0) (fun h1 => hvp ⟨_, h1, rfl⟩)
  have hwU : IsUnitIn T (w : E) := by
    refine hunit w ?_ hw0 ?_
    · rw [heq12, hR2e]; exact InvariantIdeals.self_le_localizationAt A0' p2 hw
    · rw [heq12, hR2e]; exact InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨w, hw⟩ : A0') (fun h1 => hwp ⟨_, h1, rfl⟩)
  have hvE : (v : E) ∈ Statement.mapToExtension K A0 := ⟨v, hv, rfl⟩
  have hwE : (w : E) ∈ Statement.mapToExtension K A0' := ⟨w, hw, rfl⟩
  have hv0E : (v : E) ≠ 0 := hvU.2.1
  have hw0E : (w : E) ≠ 0 := hwU.2.1
  have hvBx : (v : E) ∈ Bx := hAxBx (hA0Ax hvE)
  have hvQ : (v : E) ∉ idealSet Q' := fun h1 => not_isUnitIn_locE_of_mem Q' hQ' h1 hvU

  obtain ⟨b, hbB, n, hwb⟩ := exists_mul_inv_pow_of_mem_awayE hg'B hg'0 (hA0'le hwE)
  have hb0 : b ≠ 0 := by
    intro h0; apply hw0E; rw [hwb, h0, zero_mul]
  have hbU : IsUnitIn T b := by
    refine ⟨hBxT (hBBx hbB), hb0, ?_⟩
    have e : b⁻¹ = (w : E)⁻¹ * g'⁻¹ ^ n := by
      rw [hwb, mul_inv, ← inv_pow, inv_inv, mul_assoc, ← mul_pow, mul_inv_cancel₀ hg'0, one_pow, mul_one]
    rw [e]; exact T.mul_mem hwU.2.2 (T.pow_mem hg'T n)
  have hbQ : b ∉ idealSet Q' := fun h1 => not_isUnitIn_locE_of_mem Q' hQ' h1 hbU
  have hA00 : awayE (Statement.mapToExtension K A0) (v : E) = awayE (Statement.mapToExtension K A0') (w : E) := by
    rw [← toE_awayE, ← toE_awayE, hvw]

  have E1 : IsEtaleOver (awayE (Statement.mapToExtension K A0) (v : E)) (awayE Ax (v : E)) :=
    CentreLocus.isEtaleOver_awayE_awayE hAxEt hvE hv0E
  have E2 : IsEtaleOver (Statement.mapToExtension K A0') (awayE Bx g') :=
    CentreLocus.isEtaleOver_trans hA0'Et (CentreLocus.isEtaleOver_awayE_awayE hBxEt hg'B hg'0)
  have hCeq : awayE (awayE Bx g') (w : E) = awayE (awayE Bx g') b :=
    awayE_eq_of_eq_mul_unit_pow (subalgebra_le_awayE Bx g' (hBBx hbB)) (subalgebra_le_awayE Bx g' (hBBx hg'B))
      (inv_mem_awayE_self Bx g') hw0E hb0 hg'0 hwb
  have E3 : IsEtaleOver (awayE (Statement.mapToExtension K A0) (v : E)) (awayE (awayE Bx g') b) := by
    rw [hA00, ← hCeq]; exact CentreLocus.isEtaleOver_awayE_awayE E2 hwE hw0E
  have hBxC : Bx ≤ awayE (awayE Bx g') b :=
    (subalgebra_le_awayE Bx g').trans (subalgebra_le_awayE _ _)
  have hvC : (v : E) ∈ awayE (awayE Bx g') b := hBxC hvBx
  have E4 : IsEtaleOver (awayE (Statement.mapToExtension K A0) (v : E)) (awayE (awayE (awayE Bx g') b) (v : E)) :=
    CentreLocus.isEtaleOver_trans E3 (isEtaleOver_awayE _ _ hvC hv0E)
  have E5 : awayE Ax (v : E) ≤ awayE (awayE (awayE Bx g') b) (v : E) :=
    CentreLocus.awayE_le_of_inv_mem ((hAxBx.trans hBxC).trans (subalgebra_le_awayE _ _)) (inv_mem_awayE_self _ _)
  have E6 := isEtaleOver_right_cancel E1 E4 E5
  have E7 : IsEtaleOver Ax (awayE (awayE (awayE Bx g') b) (v : E)) :=
    CentreLocus.isEtaleOver_trans (isEtaleOver_awayE Ax _ (hA0Ax hvE) hv0E) E6
  have hg'Bx : g' ∈ Bx := hBBx hg'B
  have hbBx : b ∈ Bx := hBBx hbB
  have hE8 : awayE Bx (g' * b * (v : E)) = awayE (awayE (awayE Bx g') b) (v : E) := by
    rw [awayE_mul Bx (Bx.mul_mem hg'Bx hbBx) hvBx (mul_ne_zero hg'0 hb0) hv0E,
      awayE_mul Bx hg'Bx hbBx hg'0 hb0]
  refine ⟨hAxBx, g' * b * (v : E), Bx.mul_mem (Bx.mul_mem hg'Bx hbBx) hvBx, ?_, ?_⟩
  · exact mul_not_mem_idealSet_of_isPrime hQ' (Bx.mul_mem hg'Bx hbBx) hvBx
      (mul_not_mem_idealSet_of_isPrime hQ' hg'Bx hbBx hg'Q' hbQ) hvQ
  · rw [hE8]; exact E7

end Foliation.AllRanks.Global.Stages.QuotientChart
