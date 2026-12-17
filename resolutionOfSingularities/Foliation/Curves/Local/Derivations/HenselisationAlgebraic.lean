import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.Curves.Local.Derivations.MonomialNormHenselRoot

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem norm_algebraMap_le_one_of_isStandardSetup {K : IntermediateField k Ω} (h : IsStandardSetup K) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h.2.2.norm_algebraMap_eq_one c hc).le

section U
variable [IsUltrametricDist Ω]

theorem henselizationIn_henselizationIn_union (hac : IsAlgClosed Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    {S U : Set Ω} (hS : ∀ s ∈ S, ‖s‖ ≤ 1) (hU : ∀ v ∈ U, ‖v‖ < 1) :
    henselizationIn k ((henselizationIn k S : Set Ω) ∪ U) = henselizationIn k (S ∪ U) := by
  apply le_antisymm
  · apply henselizationIn_le
    · exact Set.union_subset (SetLike.coe_subset_coe.2 (henselizationIn_mono Set.subset_union_left))
        (Set.subset_union_right.trans (subset_henselizationIn' _))
    · exact isDominatedHenselianSubring_henselizationIn_of_norm_le_one hac htriv _ (fun c hc => hc.elim (hS c) (fun h => (hU c h).le))
  · exact henselizationIn_mono (Set.union_subset_union_left U (subset_henselizationIn' S))

def boundedAlgebraicOver (S : Subalgebra k Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : Subalgebra k Ω where
  carrier := {x | IsAlgebraic S x ∧ ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1, by
    rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1,
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha.2 hb.2)⟩
  algebraMap_mem' c := ⟨by
    rw [IsScalarTower.algebraMap_apply k S Ω]; exact isAlgebraic_algebraMap _, htriv c⟩

theorem mem_boundedAlgebraicOver {S : Subalgebra k Ω} {htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1} {x : Ω} :
    x ∈ boundedAlgebraicOver S htriv ↔ IsAlgebraic S x ∧ ‖x‖ ≤ 1 := Iff.rfl

theorem exists_root_norm_lt_one_of_monic (hac : IsAlgClosed Ω) (F : Polynomial Ω) (hF : F.Monic)
    (h0 : ‖F.coeff 0‖ < 1) : ∃ η, F.IsRoot η ∧ ‖η‖ < 1 := by
  have hF0 : F ≠ 0 := hF.ne_zero
  have hprod := (IsAlgClosed.splits F).coeff_zero_eq_prod_roots_of_monic hF
  obtain ⟨η, hηr, hηs⟩ : ∃ η ∈ F.roots, ‖η‖ < 1 := by
    by_contra hne
    push Not at hne
    have := one_le_norm_multiset_prod F.roots hne
    rw [hprod, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h0
    linarith
  exact ⟨η, (mem_roots hF0).1 hηr, hηs⟩

theorem isDominatedHenselianSubring_boundedAlgebraicOver (hac : IsAlgClosed Ω) (S : Subalgebra k Ω)
    (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) : IsDominatedHenselianSubring (boundedAlgebraicOver S htriv) := by
  refine ⟨⟨fun h hh => hh.2, fun h hh h1 => ⟨hh.1.inv, by rw [norm_inv, h1, inv_one]⟩⟩, ?_⟩
  intro F hF hcoef h0 h1
  obtain ⟨η, hroot, hsmall⟩ := exists_root_norm_lt_one_of_monic hac F hF h0
  refine ⟨η, ⟨?_, hsmall.le⟩, hroot, hsmall⟩
  set A' := Subalgebra.algebraicClosure S Ω
  have hl : F ∈ lifts (algebraMap A' Ω) :=
    (lifts_iff_coeff_lifts F).2 fun n =>
      ⟨⟨F.coeff n, (Subalgebra.mem_algebraicClosure _ _).2 (hcoef n).1⟩, rfl⟩
  obtain ⟨p, hp⟩ := mem_lifts F |>.1 hl
  have hp0 : p ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hp, Polynomial.map_zero])
  have halg : IsAlgebraic A' η := ⟨p, hp0, by rw [aeval_def, ← eval_map, hp]; exact hroot⟩
  exact halg.restrictScalars S

theorem henselizationIn_le_boundedAlgebraicOver (hac : IsAlgClosed Ω) (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    (S : Subalgebra k Ω) (hS : ∀ s ∈ S, ‖s‖ ≤ 1) : henselizationIn k (S : Set Ω) ≤ boundedAlgebraicOver S htriv :=
  henselizationIn_le (fun s hs => ⟨isAlgebraic_algebraMap (⟨s, hs⟩ : S), hS s hs⟩)
    (isDominatedHenselianSubring_boundedAlgebraicOver hac S htriv)

end U

end

end Foliation.Curves.Local.Derivations

namespace Foliation.Curves.Local.Derivations

open Derivations

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem henselizationInUnionAbsorbs (K : IntermediateField k Ω) : HenselizationInUnionAbsorbs K := by
  intro h S U hS hU
  have := h.2.1
  exact henselizationIn_henselizationIn_union h.2.2.isAlgClosed (norm_algebraMap_le_one_of_isStandardSetup h) hS hU

theorem henselizationInIsAlgebraic (K : IntermediateField k Ω) : HenselizationInIsAlgebraic K := by
  intro h S hS x hx
  have := h.2.1
  exact (henselizationIn_le_boundedAlgebraicOver h.2.2.isAlgClosed (norm_algebraMap_le_one_of_isStandardSetup h) S hS hx).1

end

end Foliation.Curves.Local.Derivations
