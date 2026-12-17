import Foliation.AllRanks.Global.Stages.NextPrimesOverPoint

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section

theorem le_rootChart_self (B : Subalgebra k E) (J : Set E) (ph s : E) : B ≤ rootChart B J ph s := by
  intro x hx
  refine ⟨?_, ?_⟩
  · show x ∈ integralClosure (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) E
    exact isIntegral_algebraMap (R := Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J))
      (x := (⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)))
  · exact IntermediateField.subset_adjoin k _ (Or.inl hx)

theorem mem_adjoin_of_mem_rootChart (B : Subalgebra k E) (J : Set E) (ph s : E) :
    ∀ x ∈ rootChart B J ph s, x ∈ IntermediateField.adjoin k ((B : Set E) ∪ {s}) := fun _ hx => hx.2

theorem finiteDimensional_rootChart_fraction (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E) (B : Subalgebra k E) (hB : B.FG)
    (hKB : ∀ a : K, (a : E) ∈ fracE B) (J : Set E) (ph s : E) :
    (∀ x : K, (x : E) ∈ IntermediateField.adjoin k (rootChart B J ph s : Set E)) ∧
      FiniteDimensional K (IntermediateField.adjoin K (rootChart B J ph s : Set E)) := by
  have hle := le_rootChart_self B J ph s
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, -, hx⟩ := hKB x
    rw [hx]
    exact div_mem (IntermediateField.subset_adjoin k _ (hle ha)) (IntermediateField.subset_adjoin k _ (hle hb))
  · obtain ⟨T, hT⟩ := hB
    set L := IntermediateField.adjoin K ((T : Set E) ∪ {s}) with hL
    have : Finite ((T : Set E) ∪ {s} : Set E) := ((T.finite_toSet).union (Set.finite_singleton s)).to_subtype
    have hLfin : FiniteDimensional K L :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => (hKE.isAlgebraic x).isIntegral)
    have hBL : ∀ y ∈ B, y ∈ L := by
      intro y hy
      rw [← hT] at hy
      have hsub : Algebra.adjoin k (T : Set E) ≤ (L.restrictScalars k).toSubalgebra :=
        Algebra.adjoin_le (fun x hx => IntermediateField.subset_adjoin K _ (Or.inl hx))
      exact hsub hy
    have hFL : IntermediateField.adjoin k ((B : Set E) ∪ {s}) ≤ L.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact hBL x hx
      · rw [Set.mem_singleton_iff.1 hx]
        exact IntermediateField.subset_adjoin K _ (Or.inr rfl)
    have hAL : IntermediateField.adjoin K (rootChart B J ph s : Set E) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact hFL (mem_adjoin_of_mem_rootChart B J ph s x hx)
    exact Module.Finite.of_injective (IntermediateField.inclusion hAL).toLinearMap
      (IntermediateField.inclusion hAL).injective

end

theorem newChartFractionFieldFinite_holds (Good : CoverGoodness k E) : NewChartFractionFieldFinite Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb a'
  obtain ⟨a, g, -, -, hEt, -, ph, -, -, s, -, heq⟩ := hb.1 a'
  rw [heq]
  exact finiteDimensional_rootChart_fraction K hctx.2.2.2.1 _ hEt.1.1 hEt.2.1 _ ph s

end Foliation.AllRanks.Global.Stages

end
