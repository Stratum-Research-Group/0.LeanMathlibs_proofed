import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.AdjoinFractionField
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.FiniteNormalization.IntegralClosureFG

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem mem_adjoin_fractionRing_of_mem_adjoin {O K : Type u} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [Algebra (FractionRing O) K] [IsScalarTower O (FractionRing O) K] (s : Set K) {x : K}
    (hx : x ∈ Algebra.adjoin O s) : x ∈ Algebra.adjoin (FractionRing O) s := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply O (FractionRing O) K]
    exact (Algebra.adjoin (FractionRing O) s).algebraMap_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_mul_mem_of_mem_adjoin_fractionRing {O K : Type u} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [Algebra (FractionRing O) K] [IsScalarTower O (FractionRing O) K] (A : Subalgebra O K) {a : K}
    (ha : a ∈ Algebra.adjoin (FractionRing O) (A : Set K)) : ∃ d : O, d ≠ 0 ∧ algebraMap O K d * a ∈ A := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact hx⟩
  | algebraMap r =>
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := O) r
    refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
    have hd0 : algebraMap O (FractionRing O) d ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
    have key : algebraMap O K d * algebraMap (FractionRing O) K
        (algebraMap O _ n / algebraMap O _ d) = algebraMap O K n := by
      rw [IsScalarTower.algebraMap_apply O (FractionRing O) K d, ← map_mul, mul_div_cancel₀ _ hd0,
        ← IsScalarTower.algebraMap_apply]
    rw [key]
    exact A.algebraMap_mem n
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have key : algebraMap O K (c * d) * (x + y)
        = algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [key]
    exact add_mem (mul_mem (A.algebraMap_mem d) hcx) (mul_mem (A.algebraMap_mem c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have key : algebraMap O K (c * d) * (x * y)
        = (algebraMap O K c * x) * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [key]
    exact mul_mem hcx hdy

theorem exists_finset_algebraMap_mul_mem_span_of_isIntegral {O K : Type u} [CommRing O] [IsDomain O] [Field K] [CharZero K] [Algebra O K] [FaithfulSMul O K]
    (A : Subalgebra O K) (hA : A.FG) (hf : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    ∃ b1 : Finset K, ∀ x, IsIntegral A x →
      ∃ c : O, c ≠ 0 ∧ algebraMap O K c * x ∈ Submodule.span A (b1 : Set K) := by
  classical
  letI := FractionRing.liftAlgebra O K
  haveI := FractionRing.isScalarTower_liftAlgebra O K
  haveI : CharZero (FractionRing O) :=
    ((algebraMap (FractionRing O) K).charZero_iff (algebraMap (FractionRing O) K).injective).2 inferInstance
  have hess : Algebra.EssFiniteType (FractionRing O) K := by
    obtain ⟨s, rfl⟩ := hA
    rw [Algebra.essFiniteType_iff]
    refine ⟨s, fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hf x
    exact ⟨b, mem_adjoin_fractionRing_of_mem_adjoin _ hb, isUnit_iff_ne_zero.mpr hb0, by
      rw [div_mul_cancel₀ _ hb0]; exact mem_adjoin_fractionRing_of_mem_adjoin _ ha⟩
  have hfg : (Algebra.adjoin (FractionRing O) (A : Set K)).FG := by
    obtain ⟨s, rfl⟩ := hA
    refine ⟨s, le_antisymm (Algebra.adjoin_mono Algebra.subset_adjoin) (Algebra.adjoin_le ?_)⟩
    intro x hx
    exact mem_adjoin_fractionRing_of_mem_adjoin _ hx
  obtain ⟨bC, hbC⟩ := GaussRingFiniteness.fg_integralClosure_of_charZero (FractionRing O) K
    (Algebra.adjoin (FractionRing O) (A : Set K)) hess hfg
  refine ⟨bC, fun x hx => ?_⟩
  have hx' : IsIntegral (Algebra.adjoin (FractionRing O) (A : Set K)) x :=
    GaussRingFiniteness.isIntegral_of_isIntegralElem_of_map_mem (algebraMap A K) _ (fun r => Algebra.subset_adjoin r.2) hx
  have hmul : ∀ (a : K) (_ : a ∈ A) (z : K), z ∈ Submodule.span A (bC : Set K) →
      a * z ∈ Submodule.span A (bC : Set K) := fun a ha z hz =>
    Submodule.smul_mem _ (⟨a, ha⟩ : A) hz
  have key : ∀ z ∈ Submodule.span (Algebra.adjoin (FractionRing O) (A : Set K)) (bC : Set K),
      ∃ c : O, c ≠ 0 ∧ algebraMap O K c * z ∈ Submodule.span A (bC : Set K) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem β hβ => exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Submodule.subset_span hβ⟩
    | zero => exact ⟨1, one_ne_zero, by rw [mul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨d, hd, hdy⟩ := hy
      refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
      have e : algebraMap O K (c * d) * (x + y)
          = algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
        rw [map_mul]; ring
      rw [e]
      exact add_mem (hmul _ (A.algebraMap_mem d) _ hcx) (hmul _ (A.algebraMap_mem c) _ hdy)
    | smul a x _ hx =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨d, hd, hda⟩ := exists_mul_mem_of_mem_adjoin_fractionRing A a.2
      refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
      have e : algebraMap O K (c * d) * (a • x)
          = (algebraMap O K d * (a : K)) * (algebraMap O K c * x) := by
        rw [map_mul, Algebra.smul_def]
        change _ * ((a : K) * x) = _
        ring
      rw [e]
      exact hmul _ hda _ hcx
  exact key x ((hbC x).mp hx')

end Desingularization.SemistableReduction.LevelIdeals
