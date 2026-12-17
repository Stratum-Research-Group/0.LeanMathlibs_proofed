import Foliation.AllRanks.Global.Stages.CoarseIdealDenominators
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CoarseIdeal

open Desingularization.LogRegularModels Compat.Torification Stages Polynomial Pointwise

universe u

section G

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_span_of_le_of_mem_span {B O : Subalgebra k E} (hBO : B ≤ O) {X : Set E} {z : E} (hz : z ∈ Submodule.span B X) :
    z ∈ Submodule.span O X := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul b x _ hx =>
    have h : b • x = (⟨(b : E), hBO b.2⟩ : O) • x := rfl
    rw [h]
    exact Submodule.smul_mem _ _ hx

theorem span_spanIn_eq_of_le {B O : Subalgebra k E} (hBO : B ≤ O) (X : Set E) :
    Submodule.span O (spanIn B X) = Submodule.span O X := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z hz
    exact mem_span_of_le_of_mem_span hBO hz
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_of_isIntegral_of_isValuationSubalgebra {S O : Subalgebra k E} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) (hSO : S ≤ O) {x : E}
    (hx : IsIntegral S x) : x ∈ O := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_mem _
  obtain ⟨q, hqm, hq⟩ := hx
  have hpm : (q.map (algebraMap S E)).Monic := hqm.map _
  have hroot : (q.map (algebraMap S E)).eval x = 0 := by rw [eval_map]; exact hq
  have hpos : 0 < (q.map (algebraMap S E)).natDegree := by
    rcases Nat.eq_zero_or_pos (q.map (algebraMap S E)).natDegree with h | h
    · exfalso
      rw [(Polynomial.Monic.natDegree_eq_zero hpm).1 h, eval_one] at hroot
      exact one_ne_zero hroot
    · exact h
  obtain ⟨i, hi1, -, hxi⟩ := exists_pow_mem_span_singleton_of_monic_root hO _ hpm hx0 hroot hpos
  have hc : (q.map (algebraMap S E)).coeff ((q.map (algebraMap S E)).natDegree - i) ∈ O := by
    rw [coeff_map]
    exact hSO (q.coeff _).2
  obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 hxi
  have hxiO : x ^ i ∈ O := by
    rw [← ho]
    exact mul_mem o.2 hc
  by_contra hxO
  have hinv : x⁻¹ ∈ O := (hO x).resolve_left hxO
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have e : x ^ (i' + 1) * x⁻¹ ^ i' = x := by
    rw [pow_succ, mul_comm (x ^ i') x, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
  exact hxO (e ▸ mul_mem hxiO (pow_mem hinv _))

theorem exists_finite_subset_span_of_finite {R : Subalgebra k E} {J S : Set E} (hS : S.Finite) (hSJ : S ⊆ Submodule.span R J) :
    ∃ T : Set E, T.Finite ∧ T ⊆ J ∧ S ⊆ Submodule.span R T := by
  choose! Tf hTf1 hTf2 using fun y (hy : y ∈ S) => Submodule.mem_span_finite_of_mem_span (hSJ hy)
  refine ⟨⋃ y ∈ S, (Tf y : Set E), hS.biUnion (fun y _ => (Tf y).finite_toSet),
    Set.iUnion₂_subset (fun y hy => hTf1 y hy), fun y hy => ?_⟩
  exact Submodule.span_mono (Set.subset_biUnion_of_mem (u := fun y => (Tf y : Set E)) hy) (hTf2 y hy)

def basicOpenClosureIdeal (At : Subalgebra k E) (h : E) (X : Set E) : Set E :=
  integralClosureIdeal (awayE At h) (spanIn (awayE At h) X) ∩ (awayE At h : Set E)

theorem mem_basicOpenClosureIdeal {At : Subalgebra k E} {h : E} {X : Set E} {x : E} :
    x ∈ basicOpenClosureIdeal At h X ↔ x ∈ integralClosureIdeal (awayE At h) (spanIn (awayE At h) X) ∧ x ∈ awayE At h := Iff.rfl

def gluedIdeal (At : Subalgebra k E) {ι : Type} (H : ι → E) (X : ι → Set E) : Set E :=
  {x | x ∈ At ∧ ∀ i, x ∈ basicOpenClosureIdeal At (H i) (X i)}

theorem mem_gluedIdeal {At : Subalgebra k E} {ι : Type} {H : ι → E} {X : ι → Set E} {x : E} :
    x ∈ gluedIdeal At H X ↔ x ∈ At ∧ ∀ i, x ∈ basicOpenClosureIdeal At (H i) (X i) := Iff.rfl

theorem gluedIdeal_of_valuative_agreement [CharZero k] (hGlue : IdealGluing.{u}) (At : Subalgebra k E) {ι : Type} [Fintype ι] (H : ι → E)
    (hH : ∀ i, H i ∈ At) (hH0 : ∀ i, H i ≠ 0) (h1 : (1 : E) ∈ spanIn At (Set.range H)) (X : ι → Set E)
    (hXR : ∀ i, X i ⊆ awayE At (H i))
    (hOVX : ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → ∀ i i', awayE At (H i) ≤ O → awayE At (H i') ≤ O →
      Submodule.span O (X i) = Submodule.span O (X i')) :
    (∀ i, X i ⊆ spanIn (awayE At (H i)) (gluedIdeal At H X)) ∧
    (∀ x ∈ gluedIdeal At H X, ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → ∀ i, awayE At (H i) ≤ O →
      x ∈ Submodule.span O (X i)) := by
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hRij : ∀ i j, awayE At (H i) ≤ awayE At (H i * H j) := by
    intro i j
    apply CoarseIdeal.awayE_le_of_inv_mem (le_awayE At _)
    have e : (H i)⁻¹ = H j * (H i * H j)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (hH0 j), mul_one]
    rw [e]
    exact mul_mem (le_awayE At _ (hH j)) (inv_mem_awayE At _)
  have hRji : ∀ i j, awayE At (H j) ≤ awayE At (H i * H j) := by
    intro i j
    apply CoarseIdeal.awayE_le_of_inv_mem (le_awayE At _)
    have e : (H j)⁻¹ = H i * (H i * H j)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (hH0 i), one_mul]
    rw [e]
    exact mul_mem (le_awayE At _ (hH i)) (inv_mem_awayE At _)
  have hIdeal : ∀ i, ∃ I' : Ideal (awayE At (H i)), basicOpenClosureIdeal At (H i) (X i) = idealSet I' := by
    intro i
    refine exists_ideal_eq_idealSet_of_span_subset (fun z hz => (mem_basicOpenClosureIdeal.1 hz).2)
      (fun z hz => mem_basicOpenClosureIdeal.2 ⟨?_, mem_of_mem_span_of_subset (fun y hy => (mem_basicOpenClosureIdeal.1 hy).2) hz⟩)
    have h2 : z ∈ spanIn (awayE At (H i)) (integralClosureIdeal (awayE At (H i)) (spanIn (awayE At (H i)) (X i))) :=
      Submodule.span_mono (fun y hy => (mem_basicOpenClosureIdeal.1 hy).1) hz
    rwa [hI.span.1] at h2
  have hloc : ∀ i j, spanIn (awayE At (H i * H j)) (basicOpenClosureIdeal At (H i) (X i)) =
      integralClosureIdeal (awayE At (H i * H j)) (spanIn (awayE At (H i)) (X i)) ∩ (awayE At (H i * H j) : Set E) := by
    intro i j
    apply Set.Subset.antisymm
    · intro z hz
      refine ⟨?_, mem_of_mem_span_of_subset (fun y hy => hRij i j (mem_basicOpenClosureIdeal.1 hy).2) hz⟩
      have h2 : z ∈ spanIn (awayE At (H i * H j))
          (integralClosureIdeal (awayE At (H i * H j)) (spanIn (awayE At (H i)) (X i))) :=
        Submodule.span_mono (fun y hy => hI.mono (hRij i j)
          (fun w hw => hI.span.2.2.1 (Submodule.subset_span hw)) (mem_basicOpenClosureIdeal.1 hy).1) hz
      rwa [hI.span.1] at h2
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨N, hN⟩ := exists_pow_mul_mem_icl_of_clear_denominators (le_awayE At (H i) (hH j)) (exists_pow_mul_mem_awayE_of_mem_awayE_mul At (hH j)) _ hx1
      obtain ⟨t, ht⟩ := exists_pow_mul_mem_awayE_of_mem_awayE_mul At (hH j) x hx2
      have hHj : H j ∈ awayE At (H i) := le_awayE At (H i) (hH j)
      have hy1 : H j ^ (t + N) * x ∈ integralClosureIdeal (awayE At (H i)) (spanIn (awayE At (H i)) (X i)) := by
        have e : H j ^ (t + N) * x = (⟨H j ^ t, pow_mem hHj _⟩ : awayE At (H i)) • (H j ^ N * x) := by
          show H j ^ (t + N) * x = H j ^ t * (H j ^ N * x)
          ring
        rw [e, ← hI.span.1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hN)
      have hy2 : H j ^ (t + N) * x ∈ awayE At (H i) := by
        have e : H j ^ (t + N) * x = H j ^ N * (H j ^ t * x) := by ring
        rw [e]
        exact mul_mem (pow_mem hHj _) ht
      have hinv : (H j)⁻¹ ∈ awayE At (H i * H j) := hRji i j (inv_mem_awayE At _)
      have hx : x = (⟨((H j)⁻¹) ^ (t + N), pow_mem hinv _⟩ : awayE At (H i * H j)) • (H j ^ (t + N) * x) := by
        show x = (H j)⁻¹ ^ (t + N) * (H j ^ (t + N) * x)
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hH0 j), one_pow, one_mul]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_basicOpenClosureIdeal.2 ⟨hy1, hy2⟩))
  have hicl : ∀ i j (g : E), awayE At (H i) ≤ awayE At g → awayE At (H j) ≤ awayE At g →
      integralClosureIdeal (awayE At g) (spanIn (awayE At (H i)) (X i)) = integralClosureIdeal (awayE At g) (spanIn (awayE At (H j)) (X j)) := by
    intro i j g hi hj
    ext f
    rw [hI.val, hI.val]
    refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hgO => ?_
    have e1 := span_spanIn_eq_of_le (hi.trans hgO) (X i)
    have e2 := span_spanIn_eq_of_le (hj.trans hgO) (X j)
    have e3 := hOVX O hO i j (hi.trans hgO) (hj.trans hgO)
    show f ∈ ((Submodule.span O (spanIn (awayE At (H i)) (X i)) : Submodule O E) : Set E) ↔
      f ∈ ((Submodule.span O (spanIn (awayE At (H j)) (X j)) : Submodule O E) : Set E)
    rw [e1, e2, e3]
  have hcomp : ∀ i j, spanIn (awayE At (H i * H j)) (basicOpenClosureIdeal At (H i) (X i)) =
      spanIn (awayE At (H i * H j)) (basicOpenClosureIdeal At (H j) (X j)) := by
    intro i j
    have h2 := hloc j i
    rw [mul_comm (H j) (H i)] at h2
    rw [hloc i j, h2, hicl i j _ (hRij i j) (hRji i j)]
  have hg : ∀ i, spanIn (awayE At (H i)) (gluedIdeal At H X) = basicOpenClosureIdeal At (H i) (X i) :=
    hGlue At H hH hH0 h1 (fun i => basicOpenClosureIdeal At (H i) (X i)) hIdeal hcomp
  refine ⟨fun i y hy => ?_, fun x hx O hO i hiO => ?_⟩
  · rw [hg i]
    exact mem_basicOpenClosureIdeal.2 ⟨hI.span.2.2.1 (Submodule.subset_span (Submodule.subset_span hy)), hXR i hy⟩
  · have h2 := (mem_basicOpenClosureIdeal.1 ((mem_gluedIdeal.1 hx).2 i)).1
    rw [hI.val] at h2
    have h3 := h2 O hO hiO
    rw [← span_spanIn_eq_of_le hiO (X i)]
    exact h3

end G

section J

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem exists_autStable_finite_generators_of_basicOpenPieces [CharZero k] [IsAlgClosed E] [Algebra.IsAlgebraic K E] (hGlue : IdealGluing.{u})
    {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (j : Subalgebra k E → Set E)
    (hOV : ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → ∀ a b (σ τ : E ≃ₐ[K] E),
      autImage K σ (sys.chart K a) ≤ O → autImage K τ (sys.chart K b) ≤ O →
        Submodule.span O (σ '' j (sys.chart K a)) = Submodule.span O (τ '' j (sys.chart K b)))
    (hJg : ∀ a, j (sys.chart K a) ⊆ sys.chart K a ∧ (∃ f ∈ j (sys.chart K a), f ≠ 0) ∧
      ∃ G : Set E, G.Finite ∧ G ⊆ j (sys.chart K a) ∧ j (sys.chart K a) ⊆ spanIn (sys.chart K a) G)
    (At : Subalgebra k E) (hAtσ : ∀ τ : E ≃ₐ[K] E, ∀ x ∈ At, τ x ∈ At)
    {ι : Type} [Fintype ι] (a : ι → sys.ι) (σ : ι → E ≃ₐ[K] E) (H : ι → E)
    (hH : ∀ i, H i ∈ At) (hH0 : ∀ i, H i ≠ 0)
    (hHc : ∀ i, autImage K (σ i) (sys.chart K (a i)) ≤ awayE At (H i))
    (h1 : (1 : E) ∈ spanIn At (Set.range H)) :
    ∃ JJ : Set E, JJ.Finite ∧ (∃ f ∈ JJ, f ≠ 0) ∧ JJ ⊆ At ∧ (∀ τ : E ≃ₐ[K] E, ∀ f ∈ JJ, τ f ∈ JJ) ∧
      (∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → At ≤ O → ∃ b, ∃ τ : E ≃ₐ[K] E, autImage K τ (sys.chart K b) ≤ O) ∧
      ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → At ≤ O → ∀ b (τ : E ≃ₐ[K] E), autImage K τ (sys.chart K b) ≤ O →
        Submodule.span O JJ = Submodule.span O (τ '' j (sys.chart K b)) := by
  have hXR : ∀ i, (fun i => (σ i : E → E) '' j (sys.chart K (a i))) i ⊆ awayE At (H i) := by
    intro i
    rintro _ ⟨f, hf, rfl⟩
    apply hHc i
    rw [mem_autImage_iff K]
    simpa using (hJg (a i)).1 hf
  have hOVX : ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O → ∀ i i', awayE At (H i) ≤ O → awayE At (H i') ≤ O →
      Submodule.span O ((fun i => (σ i : E → E) '' j (sys.chart K (a i))) i) =
        Submodule.span O ((fun i => (σ i : E → E) '' j (sys.chart K (a i))) i') :=
    fun O hO i i' hi hi' => hOV O hO (a i) (a i') (σ i) (σ i') ((hHc i).trans hi) ((hHc i').trans hi')
  obtain ⟨hsub, hval⟩ := gluedIdeal_of_valuative_agreement hGlue At H hH hH0 h1 _ hXR hOVX
  choose G hGfin hGj hGspan using fun b => (hJg b).2.2
  have hT : ∀ i, ∃ T : Set E, T.Finite ∧ T ⊆ gluedIdeal At H (fun i => (σ i : E → E) '' j (sys.chart K (a i))) ∧
      (σ i : E → E) '' G (a i) ⊆ Submodule.span (awayE At (H i)) T :=
    fun i => exists_finite_subset_span_of_finite ((hGfin _).image _) (fun y hy => hsub i (Set.image_mono (hGj _) hy))
  choose T hTfin hTJ hTspan using hT
  have hint : ∀ x : E, IsIntegral K x := fun x => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨⋃ x ∈ ⋃ i, T i, {y | ∃ τ : E ≃ₐ[K] E, τ x = y},
    (Set.finite_iUnion hTfin).biUnion (fun x _ => aut_orbit_finite_of_isIntegral K (hint x)), ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hne : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h2 : (1 : E) ∈ Submodule.span At (Set.range H) := h1
      rw [Set.range_eq_empty H, Submodule.span_empty, Submodule.mem_bot] at h2
      exact one_ne_zero h2
    obtain ⟨i0⟩ := hne
    obtain ⟨f, hf, hf0⟩ := (hJg (a i0)).2.1
    have hg : ∃ g ∈ G (a i0), g ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hf' : f ∈ Submodule.span (sys.chart K (a i0)) (G (a i0)) := hGspan _ hf
      rw [(Submodule.span_eq_bot).2 hcon, Submodule.mem_bot] at hf'
      exact hf0 hf'
    obtain ⟨g, hgG, hg0⟩ := hg
    have hσg : σ i0 g ∈ Submodule.span (awayE At (H i0)) (T i0) := hTspan i0 ⟨g, hgG, rfl⟩
    have ht : ∃ t ∈ T i0, t ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [(Submodule.span_eq_bot).2 hcon, Submodule.mem_bot] at hσg
      exact hg0 ((_root_.map_eq_zero_iff (σ i0) (σ i0).injective).1 hσg)
    obtain ⟨t, htT, ht0⟩ := ht
    exact ⟨t, Set.mem_biUnion (Set.mem_iUnion.2 ⟨i0, htT⟩) ⟨1, rfl⟩, ht0⟩
  · intro y hy
    obtain ⟨x, hx, τ, rfl⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact hAtσ τ x (mem_gluedIdeal.1 (hTJ i hi)).1
  · intro τ y hy
    obtain ⟨x, hx, τ', rfl⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_biUnion hx ⟨τ'.trans τ, rfl⟩
  · intro O hO hAtO
    obtain ⟨i, hi⟩ := exists_inv_mem_of_one_mem_spanIn hO hAtO H h1
    exact ⟨a i, σ i, (hHc i).trans (CoarseIdeal.awayE_le_of_inv_mem hAtO hi)⟩
  · intro O hO hAtO b τ hbO
    obtain ⟨i, hi⟩ := exists_inv_mem_of_one_mem_spanIn hO hAtO H h1
    have hRi : awayE At (H i) ≤ O := CoarseIdeal.awayE_le_of_inv_mem hAtO hi
    rw [hOV O hO b (a i) τ (σ i) hbO ((hHc i).trans hRi)]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      obtain ⟨x, hx, τ', rfl⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨i1, hi1⟩ := Set.mem_iUnion.1 hx
      have hxJ := hTJ i1 hi1
      have hO' : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra (autImage K τ'.symm O) := isValuationSubalgebra_autImage K hO τ'.symm
      have hAtO' : At ≤ autImage K τ'.symm O := fun z hz => (mem_autImage_iff K).2 (by simpa using hAtO (hAtσ τ' z hz))
      obtain ⟨i', hi'⟩ := exists_inv_mem_of_one_mem_spanIn hO' hAtO' H h1
      have hRi' : awayE At (H i') ≤ autImage K τ'.symm O := CoarseIdeal.awayE_le_of_inv_mem hAtO' hi'
      have h2 : x ∈ Submodule.span (autImage K τ'.symm O) ((σ i' : E → E) '' j (sys.chart K (a i'))) :=
        hval x hxJ _ hO' i' hRi'
      have h3 : τ' x ∈ Submodule.span O ((τ' : E → E) '' ((σ i' : E → E) '' j (sys.chart K (a i')))) :=
        apply_mem_span_image_of_mem_span K τ' (fun r hr => by simpa using (mem_autImage_iff K).1 hr) h2
      have e4 : (τ' : E → E) '' ((σ i' : E → E) '' j (sys.chart K (a i'))) =
          (((σ i').trans τ' : E ≃ₐ[K] E) : E → E) '' j (sys.chart K (a i')) := by
        ext w
        simp
      rw [e4] at h3
      have hsm : autImage K ((σ i').trans τ') (sys.chart K (a i')) ≤ O := by
        intro z hz
        rw [mem_autImage_iff K] at hz
        have h6 : (σ i') (((σ i').trans τ').symm z) ∈ autImage K τ'.symm O :=
          hRi' (hHc i' ((mem_autImage_iff K).2 (by simpa using hz)))
        rw [mem_autImage_iff K] at h6
        simpa using h6
      rw [hOV O hO (a i') (a i) ((σ i').trans τ') (σ i) hsm ((hHc i).trans hRi)] at h3
      exact h3
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have h2 : f ∈ Submodule.span (sys.chart K (a i)) (G (a i)) := hGspan _ hf
      have h3 : σ i f ∈ Submodule.span (autImage K (σ i) (sys.chart K (a i))) ((σ i : E → E) '' G (a i)) :=
        apply_mem_span_image_of_mem_span K (σ i) (fun r hr => (mem_autImage_iff K).2 (by simpa using hr)) h2
      have h4 : σ i f ∈ Submodule.span O ((σ i : E → E) '' G (a i)) := mem_span_of_le_of_mem_span ((hHc i).trans hRi) h3
      have h5 : Submodule.span O ((σ i : E → E) '' G (a i)) ≤
          Submodule.span O (⋃ x ∈ ⋃ i, T i, {y | ∃ τ : E ≃ₐ[K] E, τ x = y}) := by
        rw [Submodule.span_le]
        intro w hw
        have hw2 : w ∈ Submodule.span O (T i) := mem_span_of_le_of_mem_span hRi (hTspan i hw)
        exact Submodule.span_mono (show T i ⊆ ⋃ x ∈ ⋃ i, T i, {y | ∃ τ : E ≃ₐ[K] E, τ x = y} from
          fun t ht => Set.mem_biUnion (Set.mem_iUnion.2 ⟨i, ht⟩) ⟨1, rfl⟩) hw2
      exact h5 h4

end J

end Foliation.AllRanks.Global.Stages.CoarseIdeal

end
