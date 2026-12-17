import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.RegularParametersHeight
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

theorem chartIsRegularLocalRing_of_coordinateIdealsPrime {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hC : CoordinateIdealsPrime k Ω w) : ChartIsRegularLocalRing k Ω w := by
  classical
  intro K C
  have h1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have h2 : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := fun f hf h => C.inv_mem hf h
  have : IsLocalRing C.R := RegularChartDimension.isLocalRing_of_le_one_of_inv_mem C.R h1 h2
  have : IsNoetherianRing C.R := C.isNoetherianRing_localRing
  have hmem := RegularChartDimension.mem_maximalIdeal_iff_valuation_lt_one C.R h1 h2
  have hz : ∀ i, C.params i ∈ C.R := fun i => (C.params_mem_and_valuation_lt_one i).1
  have hzw : ∀ i, w (C.params i) < 1 := fun i => (C.params_mem_and_valuation_lt_one i).2
  let g : Fin C.r ⊕ Fin C.c → C.R := fun i => ⟨C.params i, hz i⟩
  have hspan : IsLocalRing.maximalIdeal C.R = Ideal.span (Set.range g) := by
    ext f
    rw [hmem]
    constructor
    · intro h
      exact (memIdealSpan_iff_mem_span hz f).1 (C.memIdealSpan_params f.2 h)
    · intro h
      exact ((memIdealSpan_iff_mem_span hz f).2 h).valuation_lt_one h1 hzw
  have hle : ((IsLocalRing.maximalIdeal C.R).spanFinrank : WithBot ℕ∞) ≤ ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
    have a := Submodule.spanFinrank_span_le_ncard_of_finite (R := C.R) (Set.finite_range g)
    have b : (Set.range g).ncard ≤ C.r + C.c := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    rw [hspan]
    exact_mod_cast a.trans b
  have hge : ((C.r + C.c : ℕ) : WithBot ℕ∞) ≤ ringKrullDim C.R := by
    set n := C.r + C.c with hn
    let e : Fin n ≃ Fin C.r ⊕ Fin C.c := finSumFinEquiv.symm
    let J : Fin (n + 1) → Finset (Fin C.r ⊕ Fin C.c) := fun j =>
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).map e.toEmbedding
    have hJ : ∀ j a, a ∈ J j ↔ (e.symm a).val < j.val := by
      intro j a
      simp only [J, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    let I : Fin (n + 1) → Ideal C.R := fun j =>
      Ideal.span (Set.range fun i : J j => (⟨C.params i, hz i⟩ : C.R))
    have hIm : ∀ j (f : C.R), f ∈ I j ↔ MemIdealSpan C.R (fun i : J j => C.params i) f := fun j f =>
      (memIdealSpan_iff_mem_span (R := C.R) (z := fun i : J j => C.params i) (fun i => hz i) f).symm
    have hI : ∀ j, (I j).IsPrime := by
      intro j
      refine { ne_top' := ?_, mem_or_mem' := ?_ }
      · intro htop
        have h1' : (1 : C.R) ∈ I j := htop ▸ Submodule.mem_top
        have := MemIdealSpan.valuation_lt_one (z := fun i : J j => C.params i) h1 (fun i => hzw i) ((hIm j 1).1 h1')
        simp at this
      · intro a b hab
        rw [hIm, hIm]
        exact (hC K C (J j)).1 a a.2 b b.2 ((hIm j _).1 hab)
    have hs : ∀ j : Fin n, I j.castSucc < I j.succ := by
      intro j
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, ⟨C.params (e j), hz _⟩, ?_, ?_⟩
      · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨⟨i, ?_⟩, rfl⟩)
        have := (hJ _ _).1 i.2
        rw [hJ]
        simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢
        omega
      · exact Ideal.subset_span ⟨⟨e j, by rw [hJ]; simp⟩, rfl⟩
      · rw [hIm]
        refine (hC K C (J j.castSucc)).2 (e j) ?_
        rw [hJ]; simp
    have := RegularChartDimension.le_height_of_chain n I hI hs (I (Fin.last n)) le_rfl
    have h3 := Ideal.height_le_ringKrullDim_of_isPrime (I := I (Fin.last n))
    exact (WithBot.coe_le_coe.2 this).trans h3
  have hdim : ringKrullDim C.R = ((C.r + C.c : ℕ) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal (R := C.R)).trans hle) hge
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle.trans hge), hdim, hmem⟩

end Desingularization.SemistableReduction.Charts
