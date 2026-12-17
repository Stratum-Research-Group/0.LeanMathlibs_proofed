import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IntegralClosureProdPowIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem stableIdealHomogeneousComponents_of_properties (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (FC : FamilyLemmas vk) (C : LogTaylorCalculus vk) (hG : GaussExtensionProperties vk) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk)
    (hCubeChartsOverPrincipal : BallFamilies.CubeChartsOverPrincipalChart vk) : StableIdealHomogeneousComponents vk := by
  intro A B i ι _ v N hc Ξ hΞ
  classical
  obtain ⟨s, hsg, hscov⟩ := exists_finset_isInvariantPrincipalChart_cover L A
  have hgenS : ∀ c ∈ s, ∃ S : Set B.K, S.Finite ∧ CommutativeAlgebra.IsGeneratedOn (BallFamilies.cubeChartOfGenerator i c.1 c.2 v N) Ξ S ∧
      ∀ x ∈ S, ∃ f : A.K, ∃ e : ι → ℤ, x = i f * ∏ t, v t ^ e t := by
    intro c hc'
    obtain ⟨hCc, hCsub, hCi, -, -⟩ := cubeChartOfGenerator_isAffineChart_and_dominates L hCubeChartsOverPrincipal hc (hsg c hc')
    obtain ⟨S, hSf, hSg, hSh, -, -⟩ := L.idls.inv_fin hΞ.1.1 hΞ.1.2.1 hCc hCi hCsub
    exact ⟨S, hSf, hSg, fun x hx => exists_eq_mul_prod_zpow_of_isHomogeneous hCubeGradingDetermined hc (hSh x hx)⟩
  choose! Sf hSf hSg hSe using hgenS
  choose! ff ee hfe using hSe
  set E : Set (ι → ℤ) := ⋃ c ∈ (s : Set (Subalgebra vk.integer A.K × A.K)), ee c '' Sf c
  have hEfin : E.Finite := Set.Finite.biUnion s.finite_toSet (fun c hc' => (hSf c hc').image _)
  set n : ℕ := ∑ e ∈ hEfin.toFinset, ∑ t, (-(e t)).toNat
  have hnn : ∀ e ∈ E, ∀ t, 0 ≤ e t + n := by
    intro e he t
    have h1 : (-(e t)).toNat ≤ ∑ t', (-(e t')).toNat :=
      Finset.single_le_sum (f := fun t' => (-(e t')).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have h2 : ∑ t', (-(e t')).toNat ≤ n :=
      Finset.single_le_sum (f := fun e' : ι → ℤ => ∑ t', (-(e' t')).toNat) (fun _ _ => Nat.zero_le _)
        ((Set.Finite.mem_toFinset hEfin).2 he)
    have h3 : -(e t) ≤ ((-(e t)).toNat : ℤ) := Int.self_le_toNat _
    omega
  set D : Finset (ι → ℕ) := insert 0 (hEfin.toFinset.image (fun (e : ι → ℤ) t => (e t + (n : ℤ)).toNat))
  obtain ⟨hΦi, hΦv, hΦs⟩ := integralClosureProdPowIdeal_isCoherent_and_homogeneous L Fm FC C hc hΞ n
  obtain ⟨K0, hK0⟩ := exists_pow_mul_prod_mem_integralClosureProdPowIdeal L Fm hc hΞ n
  have hv0 : ∀ a, v a ≠ 0 := coordinate_ne_zero L Fm hc
  refine ⟨D, componentIdeal A B i v (integralClosureProdPowIdeal B Ξ v n), n, Finset.insert_nonempty _ _,
    fun d => componentIdeal_isStableIdeal L FC hCubeChartsOverPrincipal hc hΦi hΦv hΦs d ⟨K0, fun R hR p hp R'' hR'' hle => hK0 R hR p hp R'' hR'' hle d⟩,
    fun R'' hR'' => ?_⟩
  obtain ⟨R1, hR1, hd1⟩ := exists_dominates_map_of_isCube hc hR''
  have hl := isLocalSubalgebra_of_mem L B.F.var hR''
  apply Set.Subset.antisymm
  · apply L.icl.mono le_rfl
    show monomialIdealSum A B i v D (componentIdeal A B i v (integralClosureProdPowIdeal B Ξ v n)) R'' ⊆ integralClosureIdeal R'' _
    unfold monomialIdealSum
    rw [← L.icl.span.1]
    apply span_subset_span_of_subset
    intro z hz
    obtain ⟨d, -, y, hy, rfl⟩ := Set.mem_iUnion₂.1 hz
    rw [pullbackIdeal_apply_of_dominates i L.var A.F.var hR1 hl hd1] at hy
    refine span_subset_span_of_subset ?_ (mul_mem_span_image_mul_right _ hy)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact mem_span_of_mem (hg.2 R'' hR'' hd1.1)
  · apply L.icl.mono le_rfl
    obtain ⟨c, hcs, hR1c⟩ := hscov R1 hR1
    obtain ⟨-, -, -, -, hpts⟩ := cubeChartOfGenerator_isAffineChart_and_dominates L hCubeChartsOverPrincipal hc (hsg c hcs)
    have hA0R1 := le_of_mem_spec L hR1c
    have hR''C := (hpts R'' hR'' ((Subalgebra.map_mono hA0R1).trans hd1.1)).1
    have hR1pt : CommutativeAlgebra.IsPoint R1 := by obtain ⟨A1, hA1, hRA1, -⟩ := L.var.pt A.F.var hR1; exact ⟨A1, hA1, hRA1⟩
    have key : ∀ x ∈ Sf c, x * (∏ t, v t) ^ n ∈ monomialIdealSum A B i v D (componentIdeal A B i v (integralClosureProdPowIdeal B Ξ v n)) R'' := by
      intro x hx
      have hxe := hfe c hcs x hx
      have heE : ee c x ∈ E := Set.mem_iUnion₂.2 ⟨c, hcs, x, hx, rfl⟩
      set d : ι → ℕ := fun t => (ee c x t + (n : ℤ)).toNat with hd
      have hdD : d ∈ D := Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨ee c x, (Set.Finite.mem_toFinset hEfin).2 heE, rfl⟩)
      have hxd : x * (∏ t, v t) ^ n = i (ff c x) * ∏ t, v t ^ d t := by
        conv_lhs => rw [hxe]
        rw [mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro t _
        rw [← zpow_natCast (v t) n, ← zpow_add₀ (hv0 t), ← zpow_natCast (v t) (d t), hd]
        dsimp only
        rw [Int.toNat_of_nonneg (hnn _ heE t)]
      have hf : ff c x ∈ componentIdeal A B i v (integralClosureProdPowIdeal B Ξ v n) d R1 := by
        refine ⟨mem_of_mul_prod_mem_cubeChartOfGenerator L hG hc (hsg c hcs).gmem hR1pt hA0R1 (by rw [← hxe]; exact (hSg c hcs).1 hx), ?_⟩
        intro R''' hR''' hle
        have hC3 := (hpts R''' hR''' ((Subalgebra.map_mono hA0R1).trans hle)).1
        rw [← hxd]
        apply L.icl.span.2.2.1
        apply mem_span_of_mem
        apply mem_span_of_mem
        exact ⟨x, by rw [(hSg c hcs).2 R''' hC3]; exact mem_span_of_mem hx, _, mem_span_singleton_self _ _, rfl⟩
      rw [hxd]
      unfold monomialIdealSum
      apply mem_span_of_mem
      refine Set.mem_iUnion₂.2 ⟨d, hdD, i (ff c x), ?_, rfl⟩
      rw [pullbackIdeal_apply_of_dominates i L.var A.F.var hR1 hl hd1]
      exact mem_span_of_mem ⟨ff c x, hf, rfl⟩
    show idealMul Ξ (principalIdeal ((∏ b, v b) ^ n)) R'' ⊆ _
    unfold idealMul
    rw [← L.icl.span.1]
    apply span_subset_span_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [(hSg c hcs).2 R'' hR''C] at ha
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff_exists_eq_mul.1 hb
    have h2 : a * (∏ t, v t) ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R'' (integralClosureIdeal R'' (monomialIdealSum A B i v D (componentIdeal A B i v (integralClosureProdPowIdeal B Ξ v n)) R'')) := by
      refine span_subset_span_of_subset ?_ (mul_mem_span_image_mul_right _ ha)
      rintro _ ⟨x, hx, rfl⟩
      exact mem_span_of_mem (L.icl.span.2.2.1 (mem_span_of_mem (key x hx)))
    have := mul_mem_span hr h2
    convert this using 1; ring
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
