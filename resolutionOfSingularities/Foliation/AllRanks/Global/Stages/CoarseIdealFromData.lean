import Foliation.AllRanks.Global.Stages.CoarseIdealData
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

noncomputable section

namespace Foliation.AllRanks.Global.Stages.CoarseIdeal

open Desingularization.LogRegularModels Compat.Torification Stages Polynomial Pointwise

universe u

section T

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem mem_span_image_toE_iff {R : Subalgebra k K} {U : Set K} {z : E} :
    z ∈ Submodule.span (Statement.mapToExtension K R) ((fun x : K => (x : E)) '' U) ↔
      ∃ z' ∈ Submodule.span R U, (z' : E) = z := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u, Submodule.subset_span hu, rfl⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', by simp⟩
    | smul r x _ hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨r0, hr0, hr0e⟩ := Subalgebra.mem_map.1 r.2
      refine ⟨(⟨r0, hr0⟩ : R) • x', Submodule.smul_mem _ _ hx', ?_⟩
      show ((r0 * x' : K) : E) = (r : E) * (x' : E)
      rw [← hr0e]
      simp
  · rintro ⟨z', hz', rfl⟩
    induction hz' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r x _ hx =>
      have hr : ((r : K) : E) ∈ Statement.mapToExtension K R := Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩
      have h : ((r • x : K) : E) = (⟨((r : K) : E), hr⟩ : Statement.mapToExtension K R) • (x : E) := rfl
      rw [h]
      exact Submodule.smul_mem _ _ hx

theorem image_coe_pow (U : Set K) (i : ℕ) :
    ((fun x : K => (x : E)) '' U) ^ i = (fun x : K => (x : E)) '' (U ^ i) := by
  have h := Set.image_pow K.val U i
  simpa using h.symm

theorem mem_span_image_pow_toE_iff {R : Subalgebra k K} {U : Set K} (i : ℕ) {z : E} :
    z ∈ (Submodule.span (Statement.mapToExtension K R) ((fun x : K => (x : E)) '' U)) ^ i ↔
      ∃ z' ∈ (Submodule.span R U) ^ i, (z' : E) = z := by
  rw [Submodule.span_pow (R := Statement.mapToExtension K R), Submodule.span_pow (R := R), image_coe_pow K U i]
  exact mem_span_image_toE_iff K

theorem mem_icl_toE_iff {R : Subalgebra k K} {U : Set K} {x : K} :
    (x : E) ∈ integralClosureIdeal (Statement.mapToExtension K R) ((fun y : K => (y : E)) '' U) ↔ x ∈ integralClosureIdeal R U := by
  constructor
  · rintro ⟨m, c, hm, hc, heq⟩
    have hc' : ∀ i, ∃ z' ∈ (Submodule.span R U) ^ i, (z' : E) = c i := fun i => (mem_span_image_pow_toE_iff K i).1 (hc i)
    choose c' hc'm hc'e using hc'
    refine ⟨m, c', hm, hc'm, ?_⟩
    apply Subtype.ext
    push_cast
    simp only [hc'e]
    simpa using heq
  · rintro ⟨m, c, hm, hc, heq⟩
    refine ⟨m, fun i => (c i : E), hm, fun i => (mem_span_image_pow_toE_iff K i).2 ⟨c i, hc i, rfl⟩, ?_⟩
    have h := congrArg (fun y : K => (y : E)) heq
    push_cast at h
    exact h

theorem span_span_pow_of_le {B O : Subalgebra k E} (hBO : B ≤ O) (M : Set E) (n : ℕ) :
    Submodule.span O (((Submodule.span B M) ^ n : Submodule B E) : Set E) = (Submodule.span O M) ^ n := by
  rw [Submodule.span_pow (R := B) M n, Submodule.span_pow (R := O) M n]
  apply le_antisymm
  · rw [Submodule.span_le]
    intro z (hz : z ∈ Submodule.span B (M ^ n))
    show z ∈ Submodule.span O (M ^ n)
    induction hz using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul b x _ hx =>
      have h : b • x = (⟨(b : E), hBO b.2⟩ : O) • x := rfl
      rw [h]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

end T

open Classical in

theorem exists_coarseIdeal_of_isCoarseIdealData {k E : Type u} [Field k] [Field E] [Algebra k E] [CharZero k]
    [IsAlgClosed E] (K : IntermediateField k E) [Algebra.IsAlgebraic K E] {CS : ChartSystem k E K} {n : ℕ}
    (Yi : Model k K) (sys : StageSystem K CS n) (j : Subalgebra k E → Set E)
    (hYi : ∀ R ∈ Yi, ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ Yi)
    (d : ℕ) (JJ : Subalgebra k K → Set E) (hJ : IsCoarseIdealData K Yi sys j d JJ) :
    ∃ (N' : ℕ) (c : IdealSheaf k K), IsCoherentIdeal Yi c ∧ 0 < N' ∧
      ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (sys.chart K a) Q R →
        integralClosureIdeal (locE (sys.chart K a) Q) (idealStalkE K c R) =
          integralClosureIdeal (locE (sys.chart K a) Q)
            (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E) := by
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  let S : Subalgebra k K → Set K := fun A => coarseGenerators K (JJ A) d.factorial
  let Ach : Subalgebra k K → Subalgebra k K := fun R =>
    if h : ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ Yi then h.choose else ⊥
  have hAch : ∀ R ∈ Yi, IsAffineChart (Ach R) ∧ R ∈ spec (Ach R) ∧ spec (Ach R) ⊆ Yi := by
    intro R hR
    have h := hYi R hR
    simp only [Ach, dif_pos h]
    exact h.choose_spec
  let c : IdealSheaf k K := fun R => integralClosureIdeal R (S (Ach R))
  have key : ∀ A, IsAffineChart A → spec A ⊆ Yi → ∀ O : Subalgebra k E, Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O →
      Submodule.span O ((fun x : K => (x : E)) '' S A) = Submodule.span O (JJ A) ^ d.factorial := by
    intro A hA hAY O hO
    obtain ⟨hfin, -, hdeg, hσ, -, -⟩ := hJ A hA hAY
    exact span_coarseGenerators_eq_pow K O hO (JJ A) hfin hσ d (fun f hf => (hdeg f hf).1)
  have compat : ∀ A A', IsAffineChart A → spec A ⊆ Yi → IsAffineChart A' → spec A' ⊆ Yi → ∀ R ∈ spec A, R ∈ spec A' →
      integralClosureIdeal R (S A) ⊆ integralClosureIdeal R (S A') := by
    intro A A' hA hAY hA' hA'Y R hRA hRA' x hx
    rw [← mem_icl_toE_iff K] at hx ⊢
    rw [hI.val] at hx ⊢
    intro O hO hRO
    have h1 := hx O hO hRO
    have e1 := key A hA hAY O hO
    have e2 := key A' hA' hA'Y O hO
    have e3 := (hJ A hA hAY).2.2.2.2.2 A' hA' hA'Y R hRA hRA' O hO hRO
    show (x : E) ∈ ((Submodule.span O _ : Submodule O E) : Set E)
    rw [e2, ← e3, ← e1]
    exact h1
  refine ⟨d.factorial, c, ?_, Nat.factorial_pos d, ?_⟩
  · apply (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).loc
    intro R hR
    obtain ⟨hA, hRA, hAY⟩ := hAch R hR
    obtain ⟨hfin, ⟨f, hfJ, hf0⟩, hdeg, hσ, -, -⟩ := hJ (Ach R) hA hAY
    have hSA : S (Ach R) ⊆ Ach R := by
      rintro _ ⟨g, hg, i, -, -, rfl⟩
      exact Subalgebra.pow_mem _ ((hdeg g hg).2 _) _
    have hSnz : ∃ x ∈ S (Ach R), x ≠ 0 := by
      have hint : IsIntegral K f := (Algebra.IsAlgebraic.isAlgebraic f).isIntegral
      refine ⟨_, ⟨f, hfJ, (minpoly K f).natDegree, minpoly.natDegree_pos hint, le_rfl, rfl⟩, ?_⟩
      rw [Nat.sub_self]
      exact pow_ne_zero _ (minpoly.coeff_zero_ne_zero hint hf0)
    let c0 : IdealSheaf k K := fun R' => spanIn R' (S (Ach R))
    have hc0 : IsCoherentIdeal (spec (Ach R)) c0 :=
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).loc fun R' hR' =>
        ⟨Ach R, S (Ach R), hA, hR', And.intro hSA (fun R'' _ => rfl), hSnz⟩
    obtain ⟨T, -, hTA, hTnz, hT⟩ := hI.idl hc0 (Ach R) hA subset_rfl
    refine ⟨Ach R, T, hA, hRA, And.intro hTA (fun R' hR' => ?_), hTnz⟩
    rw [← hT R' hR']
    show integralClosureIdeal R' (S (Ach R')) = integralClosureIdeal R' (spanIn R' (S (Ach R)))
    rw [hI.span.2.1]
    obtain ⟨hA', hRA', hA'Y⟩ := hAch R' (hAY hR')
    exact Set.Subset.antisymm (compat _ _ hA' hA'Y hA hAY R' hRA' hR') (compat _ _ hA hAY hA' hA'Y R' hR' hRA')
  · intro a Q hQ R hR hlies
    obtain ⟨hA, hRA, hAY⟩ := hAch R hR
    have hRL : Statement.mapToExtension K R ≤ locE (sys.chart K a) Q := by
      unfold LiesOverPoint Dominates at hlies
      exact hlies.1
    have hBL : sys.chart K a ≤ locE (sys.chart K a) Q := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ Q
    have st1 : integralClosureIdeal (locE (sys.chart K a) Q) (idealStalkE K c R) =
        integralClosureIdeal (locE (sys.chart K a) Q) ((fun x : K => (x : E)) '' S (Ach R)) := by
      apply Set.Subset.antisymm
      · apply hI.mono le_rfl
        rintro _ ⟨x, hx, rfl⟩
        have h1 : (x : E) ∈ integralClosureIdeal (Statement.mapToExtension K R) ((fun y : K => (y : E)) '' S (Ach R)) :=
          (mem_icl_toE_iff K).2 hx
        exact hI.mono hRL (fun y hy => hI.span.2.2.1 (Submodule.subset_span hy)) h1
      · apply hI.mono le_rfl
        rintro _ ⟨x, hx, rfl⟩
        apply hI.span.2.2.1
        apply Submodule.subset_span
        exact ⟨x, hI.span.2.2.1 (Submodule.subset_span hx), rfl⟩
    rw [st1]
    ext f
    rw [hI.val, hI.val]
    apply forall_congr'
    intro O
    apply forall_congr'
    intro hO
    apply forall_congr'
    intro hLO
    have e1 := key (Ach R) hA hAY O hO
    have e2 := (hJ (Ach R) hA hAY).2.2.2.2.1 R hRA a Q hQ hlies O hO hLO
    have e3 := span_span_pow_of_le (hBL.trans hLO) (j (sys.chart K a)) d.factorial
    show f ∈ ((Submodule.span O _ : Submodule O E) : Set E) ↔ f ∈ ((Submodule.span O _ : Submodule O E) : Set E)
    rw [e1, e2, e3]

end Foliation.AllRanks.Global.Stages.CoarseIdeal

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification

universe u

theorem coarseIdealAtConstructedCharts_of_coarseIdealDataExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hJ : CoarseIdealDataExists Good) : CoarseIdealAtConstructedCharts Good := by
  intro hk h0 hE K halg F X π V Y CS hCP ρ n P hP Yi sys hsys hopen v hmax hfin j e hj hjz
  obtain ⟨d, JJ, hJJ⟩ := hJ hk h0 hE K halg F X π V Y CS hCP P hP Yi sys hsys hopen v hmax hfin j e hj hjz
  haveI := h0
  haveI := hE
  haveI := halg
  obtain ⟨W, -, hYW⟩ := hopen
  unfold IsOpenSubspace at hYW
  exact CoarseIdeal.exists_coarseIdeal_of_isCoarseIdealData K Yi sys j hYW.2 d JJ hJJ

end Foliation.AllRanks.Global.Stages

end
