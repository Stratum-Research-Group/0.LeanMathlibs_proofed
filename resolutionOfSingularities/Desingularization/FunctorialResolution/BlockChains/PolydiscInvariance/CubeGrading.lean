import Desingularization.SemistableReduction.PolydiscInvariance.CubeGrading
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.IntegralClosureMonomialPowers
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.stableIdealHomogeneousComponents_of_cubeGrading (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hG : GaussExtensionProperties k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k)
    (hCubeChartsOverPrincipalChart : BallFamilies.CubeChartsOverPrincipalChart k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents k := by
  intro A B i ι _ v N hc Ξ hΞ
  classical
  obtain ⟨s, hsg, hscov⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_finite_isInvariantPrincipalChart_cover L A
  have hgenS : ∀ c ∈ s, ∃ S : Set B.K, S.Finite ∧ BirationalAlgebra.IsGeneratedOn (BallFamilies.cubeChartOfGenerator i c.1 c.2 v N) Ξ S ∧
      ∀ x ∈ S, ∃ f : A.K, ∃ e : ι → ℤ, x = i f * ∏ t, v t ^ e t := by
    intro c hc'
    obtain ⟨hCc, hCsub, hCi, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isAffineChart_cubeChartOfGenerator L hCubeChartsOverPrincipalChart hc (hsg c hc')
    obtain ⟨S, hSf, hSg, hSh, -, -⟩ := L.idls.inv_fin hΞ.1.1 hΞ.1.2.1 hCc hCi hCsub
    exact ⟨S, hSf, hSg, fun x hx => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_eq_mul_monomial_of_isHomogeneous hCubeGradingDetermined hc (hSh x hx)⟩
  choose! Sf hSf hSg hSe using hgenS
  choose! ff ee hfe using hSe
  set E : Set (ι → ℤ) := ⋃ c ∈ (s : Set (Subalgebra k A.K × A.K)), ee c '' Sf c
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
  obtain ⟨hΦi, hΦv, hΦs⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isCoherentIdeal_integralClosureMulMonomialPow L Fm FC C hc hΞ n
  obtain ⟨K0, hK0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_pow_mul_mem_integralClosureMulMonomialPow L Fm hc hΞ n
  have hv0 : ∀ a, v a ≠ 0 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.cubeCoordinate_ne_zero L Fm hc
  refine ⟨D, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n), n, Finset.insert_nonempty _ _,
    fun d => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_exponentComponent L FC hCubeChartsOverPrincipalChart hc hΦi hΦv hΦs d ⟨K0, fun R hR p hp R'' hR'' hle => hK0 R hR p hp R'' hR'' hle d⟩,
    fun R'' hR'' => ?_⟩
  obtain ⟨R1, hR1, hd1⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_dominates_map_of_isCube hc hR''
  have hl := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isLocalSubalgebra_of_mem L B.F.var hR''
  apply Set.Subset.antisymm
  · apply L.icl.mono le_rfl
    show _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v D (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n)) R'' ⊆ Desingularization.LogRegularModels.integralClosureIdeal R'' _
    unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal
    rw [← L.icl.span.1]
    apply spanIn_subset_spanIn_of_subset
    intro z hz
    obtain ⟨d, -, y, hy, rfl⟩ := Set.mem_iUnion₂.1 hz
    rw [pullAlong_apply_eq_spanIn_image i L.var A.F.var hR1 hl hd1] at hy
    refine spanIn_subset_spanIn_of_subset ?_ (mul_mem_spanIn_image_mul _ hy)
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact mem_spanIn_of_mem (hg.2 R'' hR'' hd1.1)
  · apply L.icl.mono le_rfl
    obtain ⟨c, hcs, hR1c⟩ := hscov R1 hR1
    obtain ⟨-, -, -, -, hpts⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isAffineChart_cubeChartOfGenerator L hCubeChartsOverPrincipalChart hc (hsg c hcs)
    have hA0R1 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hR1c
    have hR''C := (hpts R'' hR'' ((Subalgebra.map_mono hA0R1).trans hd1.1)).1
    have hR1pt : BirationalAlgebra.IsPoint R1 := by
      obtain ⟨A1, hA1, hRA1, -⟩ := L.var.pt A.F.var hR1
      exact ⟨A1, hA1, hRA1⟩
    have key : ∀ x ∈ Sf c, x * (∏ t, v t) ^ n ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v D (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n)) R'' := by
      intro x hx
      have hxe := hfe c hcs x hx
      have heE : ee c x ∈ E := Set.mem_iUnion₂.2 ⟨c, hcs, x, hx, rfl⟩
      set d : ι → ℕ := fun t => (ee c x t + (n : ℤ)).toNat with hd
      have hdD : d ∈ D :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨ee c x, (Set.Finite.mem_toFinset hEfin).2 heE, rfl⟩)
      have hxd : x * (∏ t, v t) ^ n = i (ff c x) * ∏ t, v t ^ d t := by
        conv_lhs => rw [hxe]
        rw [mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro t _
        rw [← zpow_natCast (v t) n, ← zpow_add₀ (hv0 t), ← zpow_natCast (v t) (d t), hd]
        dsimp only
        rw [Int.toNat_of_nonneg (hnn _ heE t)]
      have hf : ff c x ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n) d R1 := by
        refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.mem_of_mul_monomial_mem_cubeChartOfGenerator L hG hc (hsg c hcs).gmem hR1pt hA0R1 (by rw [← hxe]; exact (hSg c hcs).1 hx), ?_⟩
        intro R''' hR''' hle
        have hC3 := (hpts R''' hR''' ((Subalgebra.map_mono hA0R1).trans hle)).1
        rw [← hxd]
        apply L.icl.span.2.2.1
        apply mem_spanIn_of_mem
        apply mem_spanIn_of_mem
        exact ⟨x, by rw [(hSg c hcs).2 R''' hC3]; exact mem_spanIn_of_mem hx, _, mem_spanIn_singleton_self _ _, rfl⟩
      rw [hxd]
      unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal
      apply mem_spanIn_of_mem
      refine Set.mem_iUnion₂.2 ⟨d, hdD, i (ff c x), ?_, rfl⟩
      rw [pullAlong_apply_eq_spanIn_image i L.var A.F.var hR1 hl hd1]
      exact mem_spanIn_of_mem ⟨ff c x, hf, rfl⟩
    show mulIdeal Ξ (principalIdeal ((∏ b, v b) ^ n)) R'' ⊆ _
    unfold mulIdeal
    rw [← L.icl.span.1]
    apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [(hSg c hcs).2 R'' hR''C] at ha
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hb
    have h2 : a * (∏ t, v t) ^ n ∈ Desingularization.LogRegularModels.spanIn R'' (Desingularization.LogRegularModels.integralClosureIdeal R'' (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A B i v D (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.integralClosureMulMonomialPow B Ξ v n)) R'')) := by
      refine spanIn_subset_spanIn_of_subset ?_ (mul_mem_spanIn_image_mul _ ha)
      rintro _ ⟨x, hx, rfl⟩
      exact mem_spanIn_of_mem (L.icl.span.2.2.1 (mem_spanIn_of_mem (key x hx)))
    have := mul_mem_spanIn hr h2
    convert this using 1
    ring
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
