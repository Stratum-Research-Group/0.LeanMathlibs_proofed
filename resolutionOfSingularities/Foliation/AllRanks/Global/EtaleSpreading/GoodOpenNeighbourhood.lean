import Foliation.AllRanks.Global.EtaleSpreading.FreeStronglyGoodSpreadsToBasicOpen
import Foliation.AllRanks.Global.EtaleSpreading.GoodLocusRegularity

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts IsLocalRing Classical

section Drop

variable {k : Type*} [Field k]

theorem logDer_drop_units {O : Type*} [CommRing O] [Algebra k O] {ι κ : Type*} (x : ι → O) (inc : κ → ι)
    (hinc : ∀ i, (∃ j, inc j = i) ∨ IsUnit (x i)) :
    CodimOne.PowerSeries.logDerivations k O (x ∘ inc) = CodimOne.PowerSeries.logDerivations k O x := by
  ext D
  rw [mem_logDer_iff, mem_logDer_iff]
  constructor
  · intro h i
    rcases hinc i with ⟨j, rfl⟩ | hu
    · exact h j
    · rw [Ideal.span_singleton_eq_top.2 hu]; exact Submodule.mem_top
  · intro h j
    exact h (inc j)

end Drop

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ggAt_drop_units (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E)
    {ι κ : Type*} (x : ι → O) (inc : κ → ι) (hinc : ∀ i, (∃ j, inc j = i) ∨ IsUnit (x i)) :
    IsFreeStronglyGoodAt K F O (x ∘ inc) ↔ IsFreeStronglyGoodAt K F O x := by
  unfold IsFreeStronglyGoodAt logFoliationOn
  rw [logDer_drop_units (k := k) x inc hinc]

theorem goodLocusOpen_holds : GoodLocusOpen.{u} := by
  intro k E _ _ _ _ _ K hEc hAlg F hinv B hfg hfr r n hnB P hP hgood
  haveI := hP
  haveI := hAlg
  obtain ⟨hreg, nb, hnb, hbd, hgg⟩ := hgood
  haveI := hreg
  obtain ⟨f1, hf1P, hA⟩ := exists_basicOpen_regular_boundary K B hfg hfr n hnB P hP nb hnb hbd
  let I := {i : Fin r // (n i)⁻¹ ∉ localizationAt B P}
  let x : I → E := fun i => n i.1
  have hxB : ∀ i, x i ∈ B := fun i => hnB i.1
  have hnbe : nb = fun i => (⟨x i, Local.Slicing.le_localizationAt B P hP (hxB i)⟩ : localizationAt B P) :=
    funext fun i => Subtype.ext (hnb i)
  rw [hnbe] at hgg
  have hregf : ∀ Q : Ideal B, Q.IsPrime → f1 ∉ Q → IsRegularLocalRing (localizationAt B Q) := fun Q hQ hfQ =>
    (hA Q hQ hfQ).2.1
  obtain ⟨f2, hf2P, hB⟩ := exists_basicOpen_isFreeStronglyGoodAt K F hinv B hfg hfr x hxB P f1 hf1P hregf hgg
  refine ⟨f1 * f2, fun hm => (hP.mem_or_mem hm).elim hf1P hf2P, fun Q hQ hfQ => ?_⟩
  have hf1Q : f1 ∉ Q := fun hm => hfQ (Q.mul_mem_right _ hm)
  have hf2Q : f2 ∉ Q := fun hm => hfQ (Q.mul_mem_left _ hm)
  obtain ⟨hsub, hregQ, nbQ, hnbQ, hbdQ⟩ := hA Q hQ hf1Q
  have hggI := hB Q hQ hf2Q
  refine ⟨hregQ, nbQ, hnbQ, hbdQ, ?_⟩
  let inc : {i : Fin r // (n i)⁻¹ ∉ localizationAt B Q} → I := fun j => ⟨j.1, hsub j.1 j.2⟩
  have hBQ := Local.Slicing.le_localizationAt B Q hQ
  have he : nbQ = (fun i : I => (⟨x i, hBQ (hxB i)⟩ : localizationAt B Q)) ∘ inc :=
    funext fun j => Subtype.ext (hnbQ j)
  rw [he, ggAt_drop_units K F _ _ inc]
  · exact hggI
  · intro i
    by_cases hi : (n i.1)⁻¹ ∉ localizationAt B Q
    · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
    · refine Or.inr (Local.Slicing.isUnit_of_inv_mem _ ?_ (not_not.1 hi))
      exact ((inv_not_mem_locAt_iff B P hP ⟨n i.1, hnB i.1⟩).1 i.2).1

theorem normalisationGoodSpreads_holds (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) : NormalisationGoodSpreads K F X π :=
  normalisationGoodSpreads_of_goodLocusOpen K F X π goodLocusOpen_holds

end Foliation.AllRanks.Global.EtaleSpreading
