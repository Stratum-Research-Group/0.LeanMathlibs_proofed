import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinRootFieldInvariants
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerLemma
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RefinedChartWithMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ThickInvariantsOfAdjoinNearestRoot : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    letI : Algebra σ.κ (adjoinRootField p σ rc.c) := (adjoinRootField p σ rc.c).toSubalgebra.algebra
    letI : Algebra σ.κ ↥(adjoinRootField p σ rc.c ⊔ σ.κ⟮σ.U - rc.c⟯) :=
      (adjoinRootField p σ rc.c ⊔ σ.κ⟮σ.U - rc.c⟯).toSubalgebra.algebra
    RecentreStepData p w σ rc →
    Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w (adjoinRootField p σ rc.c)) ∧ ThickLocalUniformization.IsThick p (Desingularization.restrict w (adjoinRootField p σ rc.c)) ∧
    Algebra.trdeg σ.κ (adjoinRootField p σ rc.c) = n ∧ ThickLocalUniformization.InValuationClosure w (adjoinRootField p σ rc.c : Set Ω) K₀ ∧
    Desingularization.rationalRank (Desingularization.restrict w (adjoinRootField p σ rc.c)) = r₀ ∧ Desingularization.residueTrdeg σ.κ (Desingularization.restrict w (adjoinRootField p σ rc.c)) = d₀ ∧
    ThickLocalUniformization.IsThick p (Desingularization.restrict w (adjoinRootField p σ rc.c ⊔ σ.κ⟮σ.U - rc.c⟯)) ∧
    Desingularization.rationalRank (Desingularization.restrict w (adjoinRootField p σ rc.c ⊔ σ.κ⟮σ.U - rc.c⟯)) = r₀ ∧
    Desingularization.residueTrdeg σ.κ (Desingularization.restrict w (adjoinRootField p σ rc.c ⊔ σ.κ⟮σ.U - rc.c⟯)) = d₀ ∧
    Transcendental (adjoinRootField p σ rc.c) (σ.U - rc.c)

namespace TaylorCoeffCompletion
variable {p}
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_spanValuationLtOne_le_closedBallIdeal {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l)
    (hw : ∀ x : C.ambientSubring, w (x : Ω) ≤ 1) :
    ∃ c0 : ℝ≥0, c0 < 1 ∧ ClosedBallIdeal.spanValuationLtOne w C.ambientSubring ≤ ClosedBallIdeal.closedBallIdeal w C.ambientSubring hw c0 := by
  obtain ⟨hreg, -, -, hle, hmax, hspan, -⟩ := C.regm
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ≥0,
      c0 = Finset.univ.sup (fun k => w ((((Fin.append C.x C.y k : C.S) : l)) : Ω)) := ⟨_, rfl⟩
  have key : ∀ t : C.S, t ∈ Ideal.span (Set.range (Fin.append C.x C.y)) → w (((t : l)) : Ω) ≤ c0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [hc0]
      exact Finset.le_sup (f := fun k => w ((((Fin.append C.x C.y k : C.S) : l)) : Ω)) (Finset.mem_univ k)
    | zero => simp
    | add x y _ _ hx hy =>
      show w ((((x + y : C.S) : l)) : Ω) ≤ c0
      push_cast
      exact (w.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      show w ((((a * x : C.S) : l)) : Ω) ≤ c0
      push_cast
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hle a)).trans hx
  refine ⟨c0, ?_, ?_⟩
  · rw [hc0, Finset.sup_lt_iff zero_lt_one]
    intro k _
    have hk : Fin.append C.x C.y k ∈ Ideal.span (Set.range (Fin.append C.x C.y)) := Ideal.subset_span ⟨k, rfl⟩
    rw [hspan] at hk
    exact (hmax _).1 hk
  · rw [Ideal.span_le]
    intro z hz
    obtain ⟨s, hs, hse⟩ := Subalgebra.mem_map.1 z.2
    have hsm := (hmax ⟨s, hs⟩).2 (by
      show w ((s : l) : Ω) < 1
      have : ((s : l) : Ω) = (z : Ω) := hse
      rw [this]; exact hz)
    rw [← hspan] at hsm
    show w (z : Ω) ≤ c0
    have := key _ hsm
    rw [← hse]; exact this

theorem taylorCoeff_mem_adicCompletion {R : Subring Ω} (hw : ∀ x : R, w (x : Ω) ≤ 1) {c0 : ℝ≥0} (hc0 : c0 < 1)
    (hI : ClosedBallIdeal.spanValuationLtOne w R ≤ ClosedBallIdeal.closedBallIdeal w R hw c0) (Ψ : ℕ → Ω) (hΨ : ∀ j, Ψ j ∈ adicCompletion w R)
    (c : Ω) (hcR : c ∈ R) (hc : w c < 1) (k : ℕ) (s : Ω)
    (hs : ValuationHasSum w (fun j => (j.choose k : Ω) * Ψ j * c ^ (j - k)) s) : s ∈ adicCompletion w R := by
  refine AdicCompletionSeries.series_mem_adicCompletion w R hw hc0 hI ⟨c, hcR⟩ (Ideal.subset_span (show w c < 1 from hc))
    (fun i => (((k + i).choose k : ℕ) : Ω) * Ψ (k + i))
    (fun i => AdicCompletionMembership.mul_mem_adicCompletion w R hw (AdicCompletionMembership.mem_adicCompletion_of_mem w R (natCast_mem R _)) (hΨ _)) s ?_
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  refine ⟨N, fun M hM => ?_⟩
  have h := hN (k + M) (by omega)
  rw [Finset.sum_range_add] at h
  have h0 : ∑ j ∈ Finset.range k, (j.choose k : Ω) * Ψ j * c ^ (j - k) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj)]; simp
  rw [h0, zero_add] at h
  have e : ∑ i ∈ Finset.range M, ((⟨c, hcR⟩ : R) : Ω) ^ i * ((((k + i).choose k : ℕ) : Ω) * Ψ (k + i)) =
      ∑ i ∈ Finset.range M, (((k + i).choose k : ℕ) : Ω) * Ψ (k + i) * c ^ (k + i - k) :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]; ring
  rw [e]; exact h

end TaylorCoeffCompletion
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
variable {p : ℕ} [Fact p.Prime]

theorem existsRecentreStep_of_thickInvariants_of_chart (hF : ThickInvariantsOfAdjoinNearestRoot.{u} p) (hN : ExistsChartOverAlgebraWithMonomials.{u} p) (hY : ChartParameterNeZero.{u} p) :
    ExistsRecentreStep.{u} p := by
  classical
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hKF σ rc hpos hns hStepHyp
  have hFF := hF Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hKF σ rc hStepHyp
  set L := adjoinRootField p σ rc.c with hLdef
  have hlL : (σ.l : Set Ω) ⊆ (L : Set Ω) := fun x hx =>
    IntermediateField.subset_adjoin σ.κ _ (Set.mem_union_left _ hx)
  have hcL : rc.c ∈ L := IntermediateField.subset_adjoin σ.κ _ (Set.mem_union_right _ rfl)
  have hMonomialChartUniformization : Desingularization.MonomialChartUniformization σ.κ (Desingularization.restrict w L) := hE σ.κ σ.ffin (↥L) (Desingularization.restrict w L) hFF.1 hFF.2.1 hFF.2.2.1
  have hRef : RefinesMonomially p w σ.ch rc.Sp := hStepHyp.2.1
  have hSSp : (σ.ch.ambientSubring : Set Ω) ⊆ rc.Sp.ambientSubring := by
    intro g hg
    obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hg
    exact Subalgebra.mem_map.2 ⟨s, hRef.1.1 hs, rfl⟩
  have hdist1 : infDist w σ.U σ.l ≤ w σ.U := by
    have := ciInf_le (OrderBot.bddBelow (Set.range fun c : (σ.l : Set Ω) => w (σ.U - c))) (⟨0, σ.l.zero_mem⟩ : (σ.l : Set Ω))
    simpa [infDist] using this
  have hUc1 : w (σ.U - rc.c) < 1 := ((hStepHyp.2.2.2.2.2.2.2).trans_le hdist1).trans σ.hU
  have hc1 : w rc.c < 1 := by
    have h4 := w.map_sub σ.U (σ.U - rc.c)
    rw [sub_sub_cancel] at h4
    exact h4.trans_lt (max_lt σ.hU hUc1)
  obtain ⟨C, hDen, hMono, hSpC, hcC⟩ : ∃ C : CoordinateChart p w σ.κ L,
      BaseLeMonomialFractionRing p w (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.c}) C ∧
      ((∀ i, IsMonomialInChart p w C (rc.Sp.boundary p w i)) ∧ (∀ i, IsMonomialInChart p w C ((rc.Sp.y i : rc.Sp.S) : Ω)) ∧
        (rc.c ≠ 0 → IsMonomialInChart p w C rc.c) ∧
        (∀ i, 2 ≤ i → (hasseDeriv i rc.f).eval rc.c ≠ 0 → IsMonomialInChart p w C ((hasseDeriv i rc.f).eval rc.c)) ∧
        IsMonomialInChart p w C ((derivative rc.f).eval rc.c)) ∧
      (rc.Sp.ambientSubring : Set Ω) ⊆ C.ambientSubring ∧ rc.c ∈ C.ambientSubring
    := by
    have hBS : ∀ b ∈ rc.Sp.B, b ∈ rc.Sp.S := fun b hb =>
      (rc.Sp.loc b).2 ⟨b, hb, 1, rc.Sp.B.one_mem, map_one _, (div_one _).symm⟩
    have hSpl : ∀ g ∈ rc.Sp.ambientSubring, g ∈ σ.l := by
      intro g hg
      obtain ⟨s, -, rfl⟩ := Subalgebra.mem_map.1 hg
      exact s.2
    have hw1 : ∀ g ∈ rc.Sp.ambientSubring, w g ≤ 1 := fun g hg => AdjoinUnionIntegral.valuation_le_one_of_mem_ambientSubring rc.Sp hg
    have hBmSp : ∀ x ∈ rc.Sp.B.map σ.l.val, x ∈ rc.Sp.ambientSubring := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hx
      exact Subalgebra.mem_map.2 ⟨b, hBS b hb, rfl⟩
    let A : Subalgebra σ.κ Ω := Algebra.adjoin σ.κ (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.c})
    have hBmA : ∀ x ∈ rc.Sp.B.map σ.l.val, x ∈ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hcA : rc.c ∈ A := Algebra.subset_adjoin (Or.inr rfl)
    have hAle : ∀ x ∈ A, x ∈ L ∧ w x ≤ 1 := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · exact ⟨hlL (hSpl _ (hBmSp x hx)), hw1 _ (hBmSp x hx)⟩
        · rw [Set.mem_singleton_iff.1 hx]; exact ⟨hcL, hc1.le⟩
      | algebraMap r =>
        refine ⟨L.algebraMap_mem r, ?_⟩
        by_cases hr : (r : Ω) = 0
        · show w (r : Ω) ≤ 1
          rw [hr, map_zero]; exact zero_le
        · show w (r : Ω) ≤ 1
          rw [σ.triv r hr]
      | add x y _ _ hx hy => exact ⟨L.add_mem hx.1 hy.1, (w.map_add x y).trans (max_le hx.2 hy.2)⟩
      | mul x y _ _ hx hy => exact ⟨L.mul_mem hx.1 hy.1, by rw [map_mul]; exact mul_le_one' hx.2 hy.2⟩
    have hAfg : A.FG := by
      obtain ⟨t, ht⟩ := rc.Sp.fg.map σ.l.val
      have : A = Algebra.adjoin σ.κ ((insert rc.c t : Finset Ω) : Set Ω) := by
        apply le_antisymm
        · apply Algebra.adjoin_le
          rintro x (hx | hx)
          · rw [← ht] at hx
            exact Algebra.adjoin_mono (by intro y hy; simp [hy]) hx
          · rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin (by simp)
        · apply Algebra.adjoin_le
          intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
          rcases hx with rfl | hx
          · exact hcA
          · exact hBmA x (ht ▸ Algebra.subset_adjoin hx)
      rw [this]; exact Subalgebra.fg_adjoin_finset _
    have hSfrac : ∀ s : rc.Sp.S, ∃ g ∈ A, ∃ h ∈ A, h ≠ 0 ∧ ((s : σ.l) : Ω) = g / h := by
      intro s
      obtain ⟨g, hg, h, hh, hw, he⟩ := (rc.Sp.loc s).1 s.2
      refine ⟨g, hBmA _ (Subalgebra.mem_map.2 ⟨g, hg, rfl⟩), h, hBmA _ (Subalgebra.mem_map.2 ⟨h, hh, rfl⟩), ?_, ?_⟩
      · intro h0
        have : Desingularization.restrict w σ.l h = 0 := by
          show w (h : Ω) = 0
          rw [h0, map_zero]
        rw [this] at hw; exact zero_ne_one hw
      · rw [he]; push_cast; rfl
    have hkey : ∀ z ∈ Algebra.adjoin σ.κ ((σ.l : Set Ω) ∪ {rc.c}), ∃ x ∈ A, ∃ y ∈ A, y ≠ 0 ∧ z = x / y := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        rcases hz with hz | hz
        · obtain ⟨_, -, hfr, -⟩ := rc.Sp.regm
          obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := rc.Sp.S) (⟨z, hz⟩ : σ.l)
          obtain ⟨g1, hg1, h1, hh1, hh10, he1⟩ := hSfrac x
          obtain ⟨g2, hg2, h2, hh2, hh20, he2⟩ := hSfrac y
          have hy0 : ((y : σ.l) : Ω) ≠ 0 := by
            intro h0
            exact nonZeroDivisors.ne_zero hy (Subtype.ext (Subtype.ext h0))
          have hg20 : g2 ≠ 0 := by
            intro h0; rw [he2, h0, zero_div] at hy0; exact hy0 rfl
          refine ⟨g1 * h2, A.mul_mem hg1 hh2, h1 * g2, A.mul_mem hh1 hg2, mul_ne_zero hh10 hg20, ?_⟩
          have hz' : z = ((x : σ.l) : Ω) / ((y : σ.l) : Ω) := by
            have := congrArg (fun t : σ.l => (t : Ω)) hxy
            simp only at this
            rw [← this]; push_cast; rfl
          rw [hz', he1, he2, div_div_div_eq]
        · rw [Set.mem_singleton_iff.1 hz]
          exact ⟨rc.c, hcA, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
      | algebraMap r => exact ⟨_, A.algebraMap_mem r, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨x1, hx1, y1, hy1, hy10, rfl⟩ := hx
        obtain ⟨x2, hx2, y2, hy2, hy20, rfl⟩ := hy
        exact ⟨x1 * y2 + y1 * x2, A.add_mem (A.mul_mem hx1 hy2) (A.mul_mem hy1 hx2), y1 * y2, A.mul_mem hy1 hy2,
          mul_ne_zero hy10 hy20, div_add_div _ _ hy10 hy20⟩
      | mul x y _ _ hx hy =>
        obtain ⟨x1, hx1, y1, hy1, hy10, rfl⟩ := hx
        obtain ⟨x2, hx2, y2, hy2, hy20, rfl⟩ := hy
        exact ⟨x1 * x2, A.mul_mem hx1 hx2, y1 * y2, A.mul_mem hy1 hy2, mul_ne_zero hy10 hy20, div_mul_div_comm _ _ _ _⟩
    have hfrac : ∀ f ∈ L, ∃ x ∈ A, ∃ y ∈ A, f = x / y := by
      intro f hf
      obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
      obtain ⟨x1, hx1, y1, hy1, -, rfl⟩ := hkey r hr
      obtain ⟨x2, hx2, y2, hy2, -, rfl⟩ := hkey s hs
      exact ⟨x1 * y2, A.mul_mem hx1 hy2, y1 * x2, A.mul_mem hy1 hx2, div_div_div_eq _ _ _ _⟩
    let Ψs : Finset Ω := (Finset.univ.image (fun i => rc.Sp.boundary p w i)) ∪
      (Finset.univ.image (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ∪ ({rc.c} : Finset Ω).filter (fun z => z ≠ 0) ∪
      (((Finset.range (rc.f.natDegree + 1)).filter (fun i => (hasseDeriv i rc.f).eval rc.c ≠ 0)).image
        (fun i => (hasseDeriv i rc.f).eval rc.c)) ∪ {(derivative rc.f).eval rc.c}
    have hfL : ∀ i, rc.f.coeff i ∈ L := fun i => hlL (hSpl _ (hStepHyp.2.2.1 i))
    have hΨs : ∀ g ∈ Ψs, g ∈ L ∧ g ≠ 0 := by
      intro g hg
      simp only [Ψs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_range] at hg
      rcases hg with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨rfl, hc0⟩) | ⟨i, ⟨-, hi⟩, rfl⟩) | rfl
      · refine ⟨hlL ((rc.Sp.x i : rc.Sp.S) : σ.l).2, ?_⟩
        have := rc.Sp.chart.2.1.1 i
        intro h0; exact this (Subtype.ext h0)
      · exact ⟨hlL ((rc.Sp.y i : rc.Sp.S) : σ.l).2, hY Ω w σ.κ σ.l rc.Sp i⟩
      · exact ⟨hcL, hc0⟩
      · refine ⟨AdjoinUnionIntegral.eval_mem_of_coeff_mem L.toSubalgebra.toSubring _ (fun k => ?_) hcL, hi⟩
        rw [hasseDeriv_coeff]
        exact L.toSubalgebra.toSubring.mul_mem (natCast_mem _ _) (hfL _)
      · refine ⟨AdjoinUnionIntegral.eval_mem_of_coeff_mem L.toSubalgebra.toSubring _ (fun k => ?_) hcL, hStepHyp.2.2.2.2.2.1⟩
        rw [coeff_derivative]
        exact L.toSubalgebra.toSubring.mul_mem (hfL _) (L.toSubalgebra.toSubring.add_mem (natCast_mem _ _) (one_mem _))
    obtain ⟨C, hDen0, hAC, hMC⟩ := hN Ω w σ.κ L σ.ffin hFF.1 hFF.2.1 hMonomialChartUniformization A Ψs hAfg hAle hfrac hΨs
    have hcl : Subring.closure (A : Set Ω) =
        Subring.closure (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.c}) := by
      rw [show (A : Set Ω) = (A.toSubring : Set Ω) from rfl, Subring.closure_eq, Algebra.adjoin_eq_ring_closure]
      apply le_antisymm
      · refine Subring.closure_le.2 (Set.union_subset ?_ Subring.subset_closure)
        rintro x ⟨r, rfl⟩
        exact Subring.subset_closure (Or.inl ((rc.Sp.B.map σ.l.val).algebraMap_mem r))
      · exact Subring.closure_mono Set.subset_union_right
    refine ⟨C, ?_, ⟨fun i => hMC _ (by simp [Ψs]), fun i => hMC _ (by simp [Ψs]),
      fun hc0 => hMC _ (by simp [Ψs, hc0]), fun i hi2 hi => hMC _ ?_, hMC _ (by simp [Ψs])⟩, ?_, hAC _ hcA⟩
    · obtain ⟨s, b, hs, hb, hbm, hB⟩ := hDen0
      refine ⟨s, b, fun x hx => by rw [← hcl]; exact hs x hx, by rw [← hcl]; exact hb, hbm, ?_⟩
      rw [Subring.closure_union] at hB ⊢
      rwa [hcl] at hB
    · have hin : i < rc.f.natDegree + 1 := by
        by_contra hc'
        exact hi (by rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega), eval_zero])
      simp only [Ψs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact Or.inl (Or.inr ⟨i, ⟨hin, hi⟩, rfl⟩)
    · intro g hg
      obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.1 hg
      obtain ⟨g1, hg1, h1, hh1, hw, he⟩ := (rc.Sp.loc s).1 hs
      have : σ.l.val s = ((g1 : σ.l) : Ω) / ((h1 : σ.l) : Ω) := by
        show (s : Ω) = _
        rw [he]; push_cast; rfl
      rw [this]
      exact AdjoinUnionIntegral.div_mem_ambientSubring_of_valuation_eq_one C (hAC _ (hBmA _ (Subalgebra.mem_map.2 ⟨g1, hg1, rfl⟩)))
        (hAC _ (hBmA _ (Subalgebra.mem_map.2 ⟨h1, hh1, rfl⟩))) hw
  have hΨle : ∀ j, w (σ.Ψ j) ≤ 1 := fun j =>
    AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w σ.ch.ambientSubring (fun x => AdjoinUnionIntegral.valuation_le_one_of_mem_ambientSubring σ.ch x.2) (σ.hΨ j)
  obtain ⟨Ψ', hΨ', hψ'⟩ := exists_valuationHasSum_taylor_shift hc σ.Ψ rc.c σ.U ψ hΨle hc1 σ.hU σ.hψ
  have hwC : ∀ x : C.ambientSubring, w (x : Ω) ≤ 1 := fun x => AdjoinUnionIntegral.valuation_le_one_of_mem_ambientSubring C x.2
  obtain ⟨c0, hc0, hI⟩ := TaylorCoeffCompletion.exists_spanValuationLtOne_le_closedBallIdeal C hwC
  have hΨC : ∀ j, σ.Ψ j ∈ adicCompletion w C.ambientSubring := fun j =>
    ClosedBallIdeal.adicCompletion_mono w (fun g hg => hSpC (hSSp hg)) (σ.hΨ j)
  have hΨ'C : ∀ k, Ψ' k ∈ adicCompletion w C.ambientSubring := fun k =>
    TaylorCoeffCompletion.taylorCoeff_mem_adicCompletion hwC hc0 hI σ.Ψ hΨC rc.c hcC hc1 k _ (hΨ' k)
  have hUL : σ.l ⊔ σ.κ⟮σ.U⟯ ≤ L ⊔ σ.κ⟮σ.U - rc.c⟯ := by
    refine sup_le (fun x hx => (le_sup_left : L ≤ L ⊔ σ.κ⟮σ.U - rc.c⟯) (hlL hx)) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    have h1 : σ.U - rc.c ∈ L ⊔ σ.κ⟮σ.U - rc.c⟯ :=
      (le_sup_right : σ.κ⟮σ.U - rc.c⟯ ≤ L ⊔ σ.κ⟮σ.U - rc.c⟯) (IntermediateField.mem_adjoin_simple_self σ.κ _)
    have h2 : rc.c ∈ L ⊔ σ.κ⟮σ.U - rc.c⟯ := (le_sup_left : L ≤ L ⊔ σ.κ⟮σ.U - rc.c⟯) hcL
    have := (L ⊔ σ.κ⟮σ.U - rc.c⟯).add_mem h1 h2
    rwa [sub_add_cancel] at this
  have hUin : ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K₀, w (σ.U - rc.c - g) < ε := by
    intro ε hε
    obtain ⟨g, hg, hg'⟩ := σ.Uin ε hε
    obtain ⟨b, hb, hb'⟩ := hFF.2.2.2.1 rc.c hcL ε hε
    obtain ⟨F, hFK⟩ := hKF
    refine ⟨g - b, ?_, ?_⟩
    · rw [← hFK] at hg hb ⊢; exact F.sub_mem hg hb
    · have e : σ.U - rc.c - (g - b) = (σ.U - g) - (rc.c - b) := by ring
      rw [e]; exact (w.map_sub _ _).trans_lt (max_lt hg' hb')
  let σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ :=
    { κ := σ.κ, ι := σ.ι, ρ := σ.ρ, hρ := σ.hρ, hι := σ.hι, triv := σ.triv, ffin := σ.ffin, l := L,
      vff := hFF.1, thick := hFF.2.1, trdeg := by rw [hFF.2.2.1]; push_cast; rfl,
      inF := hFF.2.2.2.1, rr := hFF.2.2.2.2.1, dd := hFF.2.2.2.2.2.1,
      U := σ.U - rc.c, Uin := hUin,
      dense := fun x hx ε hε => by
        obtain ⟨b, hb, hb'⟩ := σ.dense x hx ε hε
        exact ⟨b, hUL hb, hb'⟩
      hU := hUc1, ch := C, Ψ := Ψ',
      hΨ := hΨ'C,
      hψ := hψ',
      thickU := hFF.2.2.2.2.2.2.1, rrU := hFF.2.2.2.2.2.2.2.1, ddU := hFF.2.2.2.2.2.2.2.2.1,
      Utr := hFF.2.2.2.2.2.2.2.2.2 }
  exact ⟨σ', ⟨hStepHyp.1, hRef, rfl, hStepHyp.2.2.1, hStepHyp.2.2.2.1, hStepHyp.2.2.2.2.1, hStepHyp.2.2.2.2.2.1,
      hStepHyp.2.2.2.2.2.2.1, hStepHyp.2.2.2.2.2.2.2, rfl, rfl, hSpC, hcC, hDen, hMono⟩, hΨ'⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
variable (p : ℕ) [Fact p.Prime]

theorem chartParameterNeZero : ChartParameterNeZero.{u} p := by
  intro Ω _ _ w κ l S i h0
  have h := UnitTimesMonomialCharts.ne_zero_of_isRegularLocalModel S.regm (Fin.natAdd _ i)
  rw [Fin.append_right] at h
  exact h (Subtype.ext (Subtype.ext h0))

theorem existsRecentreStep_of_thickInvariants (hF : ThickInvariantsOfAdjoinNearestRoot.{u} p) : ExistsRecentreStep.{u} p :=
  existsRecentreStep_of_thickInvariants_of_chart hF (existsChartOverAlgebraWithMonomials p) (chartParameterNeZero p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
