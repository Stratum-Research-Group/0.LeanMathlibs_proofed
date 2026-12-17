import Foliation.Curves.Local.Derivations.HenselisedBlockRing

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem eval_mem_of_coeff_mem {H : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ H)
    {η : Ω} (hη : η ∈ H) : P.eval η ∈ H := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hP i) (Subalgebra.pow_mem _ hη _)

theorem c1L5 (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hE2a : HenselizationInIsHenselizationOfNormal K)
    (hE2b : HenselizationInNormalForm K) : BlockRingHenselisationOverHenselianBase K F := by
  classical
  have hL4p := blockRingHenselisationAndEvaluation K F h hE2a
  obtain ⟨⟨hc, hU, hS⟩, hF⟩ := h
  have := hc; have := hU; have := hS.isAlgClosed
  have hk := norm_algebraMap_le_one_of_isCompletedAlgClosureSetup hS
  intro L hL q y hy d hd
  obtain ⟨hind, hnorm, hHenOf, -, hev, -⟩ := hL4p L hL y hy d hd
  have hu1 : ∀ t, ‖d.normalizedCoord F y t‖ < 1 := fun t => norm_u_lt_one hF hd t
  have huL' : ∀ t, d.normalizedCoord F y t ∈ relAlgClosureAdjoin L (Set.range y) := fun t => u_mem_relAlgClosureAdjoin hF hL.2.1 hd t
  have hHens' : IsDominatedHenselianSubring (integerSubalgebra (relAlgClosureAdjoin L (Set.range y)) hk) :=
    isDominatedHenselianSubring_integerSubalgebra (relAlgClosure_relAlgClosure _) hk
  have hHensL : IsDominatedHenselianSubring (integerSubalgebra L hk) := isDominatedHenselianSubring_integerSubalgebra hL.1 hk

  have hsubL' : ∀ B : Set Ω, B ⊆ normLeOneIn L →
      B ∪ Set.range (d.normalizedCoord F y) ⊆ (integerSubalgebra (relAlgClosureAdjoin L (Set.range y)) hk : Set Ω) := by
    intro B hB x hx
    rcases hx with hx | ⟨t, rfl⟩
    · exact ⟨le_relAlgClosureAdjoin _ _ (hB hx).1, (hB hx).2⟩
    · exact ⟨huL' t, (hu1 t).le⟩
  have hHB : ∀ B : Set Ω, B ⊆ normLeOneIn L → IsDominatedHenselianSubring (henselizationIn k (B ∪ Set.range (d.normalizedCoord F y))) :=
    fun B hB => isDominatedHenselianSubring_henselizationIn (hsubL' B hB) hHens'
  refine ⟨?_, ?_⟩
  · intro B hBL hB hIC
    have hA : henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)) ≤ blockHenselization F L y d :=
      henselizationIn_mono (Set.union_subset_union_left _ hBL)
    have hindB : AlgebraicIndependent B (d.normalizedCoord F y) :=
      algebraicIndependent_of_coe_subset (B := B) (L := L) (fun x hx => (hBL hx).1) hind
    have hnormB : ∀ s ∈ Algebra.adjoin k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)), ‖s‖ ≤ 1 :=
      fun s hs => (Algebra.adjoin_le (hsubL' _ hBL) hs).2
    have hICB : IsIntegrallyClosed (Algebra.adjoin k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) :=
      isIntegrallyClosed_adjoin_union_algebraicIndependent (B := B) hindB
    have hHenB : IsHenselizationOf (Algebra.adjoin k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)))
        (henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) := by
      have h1 := hE2a ⟨hc, hU, hS⟩ _ hnormB hICB
      have h2 : henselizationIn k ((Algebra.adjoin k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)) :
          Subalgebra k Ω) : Set Ω) = henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)) :=
        henselizationIn_adjoin _
      rw [h2] at h1
      exact h1
    obtain ⟨fB, hfB⟩ := exists_isLocalEvaluation_of_henselisation (B := B) hB hindB hu1 hHenB
    have hWf : ∀ f, IsLocalEvaluation (henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) (B : Set Ω)
        (Set.range (d.normalizedCoord F y)) f →
        IsEvaluationInto (henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) (integerSubalgebra L hk) (B : Set Ω)
          (Set.range (d.normalizedCoord F y)) f :=
      fun f hf => ⟨fun a ha => hBL (hf.1 a ha), hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
    have hWe : IsEvaluationInto (henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) (integerSubalgebra L hk) (B : Set Ω)
        (Set.range (d.normalizedCoord F y)) (blockEvaluation F L y d) :=
      ⟨fun a ha => hev.1 a (hA ha), fun b hb hbH => hev.2.1 b (hBL hb) (hA hbH), hev.2.2.1,
        fun a ha a' ha' => hev.2.2.2.1 a (hA ha) a' (hA ha'), fun a ha => hev.2.2.2.2 a (hA ha)⟩
    have hagree : ∀ a ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)), fB a = blockEvaluation F L y d a :=
      isEvaluationInto_unique (B := B) (T := integerSubalgebra L hk) hHensL hHenB (hWf fB hfB) hWe
    refine ⟨hA, hHenB, ?_, ?_⟩
    · refine ⟨fun a ha => (hagree a ha) ▸ hfB.1 a ha, hWe.2.1, hWe.2.2.1, hWe.2.2.2.1,
        hWe.2.2.2.2⟩
    · intro f hf a ha
      exact isEvaluationInto_unique (B := B) (T := integerSubalgebra L hk) hHensL hHenB (hWf f hf) hWe a ha
  ·
    intro z hz

    let Good : Ω → Prop := fun w => ∃ T : Finset Ω, (T : Set Ω) ⊆ normLeOneIn L ∧
      ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn L → (T : Set Ω) ⊆ B →
        w ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))
    have G1 : ∀ w ∈ Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)), Good w := by
      intro w hw
      obtain ⟨T, hT, hwT⟩ := exists_finset_mem_adjoin_union_range hw
      refine ⟨T, hT, fun B _ hTB => ?_⟩
      apply adjoin_le_henselizationIn
      exact Algebra.adjoin_mono (Set.union_subset_union_left _ hTB) hwT
    have G2 : ∀ a s : Ω, Good a → Good s → ‖s‖ = 1 → Good (a / s) := by
      rintro a s ⟨Ta, hTa, ha⟩ ⟨Ts, hTs, hs⟩ hs1
      refine ⟨Ta ∪ Ts, by rw [Finset.coe_union]; exact Set.union_subset hTa hTs,
        fun B hBL hTB => ?_⟩
      rw [Finset.coe_union] at hTB
      have haB := ha B hBL (Set.subset_union_left.trans hTB)
      have hsB := hs B hBL (Set.subset_union_right.trans hTB)
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ haB ((hHB _ hBL).1.2 s hsB hs1)
    have G3 : ∀ (s : Finset ℕ) (w : ℕ → Ω), (∀ i ∈ s, Good (w i)) →
        ∃ T : Finset Ω, (T : Set Ω) ⊆ normLeOneIn L ∧ ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn L →
          (T : Set Ω) ⊆ B → ∀ i ∈ s, w i ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)) := by
      intro s w hw
      induction s using Finset.induction_on with
      | empty => exact ⟨∅, by simp, fun _ _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
      | insert j s hj ih =>
        obtain ⟨T, hT, hTs⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
        obtain ⟨Tj, hTj, hTjs⟩ := hw j (Finset.mem_insert_self j s)
        refine ⟨T ∪ Tj, by rw [Finset.coe_union]; exact Set.union_subset hT hTj,
          fun B hBL hTB i hi => ?_⟩
        rw [Finset.coe_union] at hTB
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hTjs B hBL (Set.subset_union_right.trans hTB)
        · exact hTs B hBL (Set.subset_union_left.trans hTB) i hi
    have GP : ∀ P : Polynomial Ω, (∀ i, ∃ a ∈ Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)),
        ∃ s ∈ Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)), ‖s‖ = 1 ∧ P.coeff i = a / s) →
        ∃ T : Finset Ω, (T : Set Ω) ⊆ normLeOneIn L ∧ ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn L →
          (T : Set Ω) ⊆ B → ∀ i, P.coeff i ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)) := by
      intro P hP
      obtain ⟨T, hT, hTs⟩ := G3 P.support (fun i => P.coeff i) (fun i _ => by
        obtain ⟨a, ha, s, hs, hs1, he⟩ := hP i
        rw [he]
        exact G2 a s (G1 a ha) (G1 s hs) hs1)
      refine ⟨T, hT, fun B hBL hTB i => ?_⟩
      by_cases hi : i ∈ P.support
      · exact hTs B hBL hTB i hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        exact Subalgebra.zero_mem _

    have hindB : AlgebraicIndependent (integerSubalgebra L hk) (d.normalizedCoord F y) :=
      algebraicIndependent_of_coe_subset (B := integerSubalgebra L hk) (L := L) (fun x hx => hx.1) hind
    have := isIntegrallyClosed_integerSubalgebra L hk
    have hIC0 : IsIntegrallyClosed (Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y))) :=
      isIntegrallyClosed_adjoin_union_algebraicIndependent (B := integerSubalgebra L hk) hindB
    have hz' : z ∈ henselizationIn k ((Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)) :
        Subalgebra k Ω) : Set Ω) := by
      rw [henselizationIn_adjoin]; exact hz
    obtain ⟨P, Q, G, η, hcoef, hGm, hG0, hG1, hGη, hη, hQη, hzPQ⟩ :=
      hE2b ⟨hc, hU, hS⟩ _ hnorm hIC0 z hz'
    obtain ⟨TP, hTP, hP⟩ := GP P (fun i => (hcoef i).1)
    obtain ⟨TQ, hTQ, hQ⟩ := GP Q (fun i => (hcoef i).2.1)
    obtain ⟨TG, hTG, hG⟩ := GP G (fun i => (hcoef i).2.2)
    refine ⟨TP ∪ TQ ∪ TG, by
      simp only [Finset.coe_union]; exact Set.union_subset (Set.union_subset hTP hTQ) hTG,
      fun B hBL _ _ hTB => ?_⟩
    simp only [Finset.coe_union] at hTB
    have hPB := hP B hBL ((Set.subset_union_left.trans Set.subset_union_left).trans hTB)
    have hQB := hQ B hBL ((Set.subset_union_right.trans Set.subset_union_left).trans hTB)
    have hGB := hG B hBL (Set.subset_union_right.trans hTB)
    have hH := hHB _ hBL
    obtain ⟨η', hη'H, hη'r, hη'1⟩ := hH.2 G hGm hGB hG0 hG1
    have hGc : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => hH.1.1 _ (hGB i)
    have heq : η' = η := eq_of_isRoot_of_norm_lt_one G hGc hG1 hη'r hGη hη'1 hη
    rw [heq] at hη'H
    have hPe := eval_mem_of_coeff_mem hPB hη'H
    have hQe := eval_mem_of_coeff_mem hQB hη'H
    rw [hzPQ, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ hPe (hH.1.2 _ hQe hQη)

end Foliation.Curves.Local.Derivations
