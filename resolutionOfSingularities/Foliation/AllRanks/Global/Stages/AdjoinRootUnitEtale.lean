import Mathlib
import Foliation.AllRanks.Global.Stages.RootChartEtaleStatements
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitNormal

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Polynomial

universe u

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_adjoin_over_of_mem_adjoin_union (R : Subalgebra k E) (l : E) :
    ∀ x ∈ Algebra.adjoin k ((R : Set E) ∪ {l}), x ∈ Algebra.adjoin R ({l} : Set E) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · have h := (Algebra.adjoin R ({l} : Set E)).algebraMap_mem (⟨x, hx⟩ : R)
      simpa using h
    · rw [Set.mem_singleton_iff.mp hx]; exact Algebra.subset_adjoin rfl
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply k R E]
    exact (Algebra.adjoin R ({l} : Set E)).algebraMap_mem (algebraMap k R r)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mem_adjoin_union_of_mem_adjoin_over (R : Subalgebra k E) (l : E) :
    ∀ x ∈ Algebra.adjoin R ({l} : Set E), x ∈ Algebra.adjoin k ((R : Set E) ∪ {l}) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
  | algebraMap r => exact Algebra.subset_adjoin (Or.inl r.2)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

def ringEquivOfSameElements {R : Subalgebra k E} (S : Subalgebra k E) (T : Subalgebra R E) (h : ∀ x, x ∈ S ↔ x ∈ T) : S ≃+* T where
  toFun x := ⟨x.1, (h x.1).mp x.2⟩
  invFun x := ⟨x.1, (h x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem base_le_of_same_elements {R : Subalgebra k E} (S : Subalgebra k E) (T : Subalgebra R E) (h : ∀ x, x ∈ S ↔ x ∈ T) :
    R ≤ S := fun x hx => (h x).mpr (T.algebraMap_mem (⟨x, hx⟩ : R))

theorem isEtaleOver_of_same_elements {R : Subalgebra k E} (S : Subalgebra k E) (T : Subalgebra R E) (h : ∀ x, x ∈ S ↔ x ∈ T)
    (hT : Algebra.Etale R T) : IsEtaleOver R S := by
  refine ⟨base_le_of_same_elements S T h, ?_⟩
  letI : Algebra R S := (Subalgebra.inclusion (base_le_of_same_elements S T h)).toRingHom.toAlgebra
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := (ringEquivOfSameElements S T h).symm) (fun r => rfl))

theorem isIntegral_of_same_elements {R : Subalgebra k E} (S : Subalgebra k E) (T : Subalgebra R E) (h : ∀ x, x ∈ S ↔ x ∈ T)
    (z : E) (hzi : IsIntegral S z) : IsIntegral T z := by
  obtain ⟨p, hpm, hp⟩ := hzi
  have hc : (algebraMap T E).comp (ringEquivOfSameElements S T h).toRingHom = algebraMap S E := RingHom.ext fun _ => rfl
  refine ⟨p.map (ringEquivOfSameElements S T h).toRingHom, hpm.map _, ?_⟩
  rw [eval₂_map, hc]
  exact hp

theorem fg_adjoin_union_singleton (R : Subalgebra k E) (l : E) (hR : R.FG) : (Algebra.adjoin k ((R : Set E) ∪ {l})).FG := by
  classical
  obtain ⟨t, ht⟩ := hR
  refine ⟨insert l t, ?_⟩
  rw [Finset.coe_insert]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro y (hy | hy)
    · rw [hy]; exact Algebra.subset_adjoin (Or.inr rfl)
    · have hy' : y ∈ R := ht ▸ Algebra.subset_adjoin hy
      exact Algebra.subset_adjoin (Or.inl hy')
  · apply Algebra.adjoin_le
    rintro y (hy | hy)
    · have hy' : y ∈ Algebra.adjoin k (t : Set E) := by rw [ht]; exact hy
      exact Algebra.adjoin_mono (Set.subset_insert _ _) hy'
    · rw [Set.mem_singleton_iff.mp hy]; exact Algebra.subset_adjoin (Set.mem_insert _ _)

end

theorem adjoinUnitRootEtaleNormal : AdjoinUnitRootEtaleNormal.{u} := by
  intro k E _ _ _ _ R uu l e hR hu hu' he hl
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have hiff : ∀ x, x ∈ Algebra.adjoin k ((R : Set E) ∪ {l}) ↔ x ∈ Algebra.adjoin R ({l} : Set E) :=
    fun x => ⟨mem_adjoin_over_of_mem_adjoin_union R l x, mem_adjoin_union_of_mem_adjoin_over R l x⟩
  refine ⟨isEtaleOver_of_same_elements _ _ hiff (etale_adjoin_root_unit R hR uu l n hu hu' hl), fg_adjoin_union_singleton R l hR.1, ?_⟩
  intro z hz hzi
  obtain ⟨a, ha, b, hb, _, hzab⟩ := hz
  have hzT := isIntegral_of_same_elements _ _ hiff z hzi
  have hint := isIntegral_of_pow_succ_mem R uu l n hu hl
  let T := Algebra.adjoin R ({l} : Set E)
  letI aRT : Algebra R T := T.algebra
  letI aTE : Algebra T E := T.toAlgebra
  letI aRE : Algebra R E := R.toAlgebra
  letI : @IsScalarTower R T E aRT.toSMul aTE.toSMul aRE.toSMul :=
    @IsScalarTower.of_algebraMap_eq R T E R.toCommSemiring T.toCommSemiring inferInstance
      aRT aTE aRE (fun _ => rfl)
  haveI : Algebra.IsIntegral R T :=
    Algebra.IsIntegral.adjoin (fun x hx => (Set.mem_singleton_iff.mp hx) ▸ hint)
  have hzR : IsIntegral R z := isIntegral_trans (R := R) (A := T) z hzT
  exact (hiff z).mpr (mem_adjoin_root_unit_of_isIntegral R hR uu l n hu hu' hl z a b
    ((hiff a).mp ha) ((hiff b).mp hb) hzab hzR)

end Foliation.AllRanks.Global.Stages
