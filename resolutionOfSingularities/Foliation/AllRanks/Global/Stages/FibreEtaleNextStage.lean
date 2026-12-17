import Foliation.AllRanks.Global.Stages.FibreEtaleLocalization
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChange
import Foliation.AllRanks.Global.Stages.AdjoinRootUnitEtale
import Foliation.AllRanks.Global.Stages.NextSystemAssembly
import Foliation.AllRanks.Global.Stages.BlowupPointsNormal
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

def NormalizationFiniteType : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (C : Subalgebra k E), C.FG → (normE C).FG

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section

theorem adjoin_union_fg {A B : Subalgebra k E} (hA : A.FG) (hB : B.FG) :
    (Algebra.adjoin k ((A : Set E) ∪ B)).FG := by
  classical
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  refine ⟨s ∪ t, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_union]
    exact Algebra.adjoin_le (Set.union_subset
      (fun x hx => Algebra.subset_adjoin (Or.inl (hs ▸ Algebra.subset_adjoin hx)))
      (fun x hx => Algebra.subset_adjoin (Or.inr (ht ▸ Algebra.subset_adjoin hx))))
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rw [← hs]
      exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
    · rw [← ht]
      exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)

theorem spanIn_le_spanIn_locE {D : Subalgebra k E} {M : Ideal D} {S : Set E} {x : E} (hx : x ∈ spanIn D S) :
    x ∈ spanIn (locE D M) S := by
  have hx' : x ∈ Submodule.span D S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span (locE D M) S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span (locE D M) S).add_mem ha hb
  | smul c a _ ha =>
    have e1 : c • a = (⟨c, Algebra.subset_adjoin (Or.inl c.2)⟩ : locE D M) • a := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e1]; exact Submodule.smul_mem _ _ ha

theorem exists_mul_mem_spanIn_of_locE {D : Subalgebra k E} {M : Ideal D} (hM : M.IsPrime) {S : Set E} {y : E}
    (hy : y ∈ spanIn (locE D M) S) : ∃ u : D, u ∉ M ∧ (u : E) * y ∈ spanIn D S := by
  have hy' : y ∈ Submodule.span (locE D M) S := hy
  clear hy
  have h1M : (1 : D) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one M).2 h)
  induction hy' using Submodule.span_induction with
  | mem x hx => exact ⟨1, h1M, by rw [Subalgebra.coe_one, one_mul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨1, h1M, by rw [mul_zero]; exact (Submodule.span D S).zero_mem⟩
  | add a b _ _ ha hb =>
    obtain ⟨u1, hu1, h1⟩ := ha
    obtain ⟨u2, hu2, h2⟩ := hb
    refine ⟨u1 * u2, fun h => (hM.mem_or_mem h).elim hu1 hu2, ?_⟩
    have e1 : ((u1 * u2 : D) : E) * (a + b) = u2 • ((u1 : E) * a) + u1 • ((u2 : E) * b) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, Subalgebra.coe_mul]; ring
    rw [e1]
    exact (Submodule.span D S).add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul c a _ ha =>
    obtain ⟨u, hu, h1⟩ := ha
    have hc : (c : E) ∈ Statement.RationalCharts.localizationAt D M := by rw [← localizationAt_inverses_eq_localizationAt_fractions D M hM]; exact c.2
    obtain ⟨p, q, hq, hpq⟩ := (Local.Slicing.mem_localizationAt_iff D M hM _).1 hc
    have hq0 : (q : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime D M hM hq
    refine ⟨u * q, fun h => (hM.mem_or_mem h).elim hu hq, ?_⟩
    have e1 : ((u * q : D) : E) * (c • a) = p • ((u : E) * a) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, hpq, Subalgebra.coe_mul]
      simp only [smul_eq_mul]
      field_simp
    rw [e1]
    exact Submodule.smul_mem _ _ h1

theorem spanIn_eq_of_locE_maximal {D : Subalgebra k E} {S1 S2 : Set E}
    (hloc : ∀ M : Ideal D, M.IsMaximal → spanIn (locE D M) S1 = spanIn (locE D M) S2) :
    spanIn D S1 = spanIn D S2 := by
  have key : ∀ {T1 T2 : Set E}, (∀ M : Ideal D, M.IsMaximal → spanIn (locE D M) T1 = spanIn (locE D M) T2) →
      spanIn D T1 ⊆ spanIn D T2 := by
    intro T1 T2 hl x hx
    let I : Ideal D :=
      { carrier := {d | (d : E) * x ∈ Submodule.span D T2}
        add_mem' := fun {a b} ha hb => by
          show ((a + b : D) : E) * x ∈ Submodule.span D T2
          rw [Subalgebra.coe_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show ((0 : D) : E) * x ∈ Submodule.span D T2
          rw [Subalgebra.coe_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c d hd => by
          show ((c • d : D) : E) * x ∈ Submodule.span D T2
          have h2 := Submodule.smul_mem (Submodule.span D T2) c hd
          rw [Subalgebra.smul_def] at h2
          rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]; exact h2 }
    have hI : I = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
      have h1 : x ∈ spanIn (locE D M) T2 := hl M hM ▸ spanIn_le_spanIn_locE hx
      obtain ⟨u, hu, hux⟩ := exists_mul_mem_spanIn_of_locE hM.isPrime h1
      exact hu (hIM hux)
    have h1 : (1 : D) ∈ I := hI ▸ Submodule.mem_top
    have h2 : ((1 : D) : E) * x ∈ Submodule.span D T2 := h1
    rw [Subalgebra.coe_one, one_mul] at h2
    exact h2
  exact Set.Subset.antisymm (key hloc) (key fun M hM => (hloc M hM).symm)

theorem fibreProductNormalization_isNormalDomE (hN : NormalizationFiniteType.{u}) [CharZero k] (K : IntermediateField k E) {B B' : Subalgebra k E}
    (σ : E ≃ₐ[K] E) (hB : B.FG) (hB' : B'.FG) : IsNormalDomE (fibreProductNormalization K B B' σ) :=
  ⟨hN k E _ (adjoin_union_fg hB (hB'.map _)), isIntClosedInFracE_normE _⟩

end

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem nextFibreProductEtale_of_rootChartsAreEtaleCharts_of_normalizationFiniteType (Good : CoverGoodness k E) (hR : RootChartsAreEtaleCharts Good) (hN : NormalizationFiniteType.{u}) : NextFibreProductEtale Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb a a' σ
  obtain ⟨-, h0, -, -, -, -, hsys, -, -, -, hj, -, -, -⟩ := id hctx
  have : CharZero k := h0
  obtain ⟨a1, g1, hg1, hg10, hEt1, hSy1, ph, hph, hph0, s, hs, heq1⟩ := hb.1 a
  obtain ⟨a2, g2, hg2, hg20, hEt2, hSy2, ph', hph', hph'0, s', hs', heq2⟩ := hb.1 a'
  have he : 0 < e := by
    obtain ⟨w, N, hw, hN1, -, he, -⟩ := hj.2
    rw [he]
    exact Nat.mul_pos hw hN1
  have hIdl := hj.1
  have hR1 := hR K F X π V Y CS P Yi sys v j e N' c hctx sys' hb _ hEt1 hSy1 ph hph hph0 s hs
  have hR2 := hR K F X π V Y CS P Yi sys v j e N' c hctx sys' hb _ hEt2 hSy2 ph' hph' hph'0 s' hs'
  have hIH : ∀ P : Ideal (fibreProductNormalization K (awayE (sys.chart K a1) g1) (awayE (sys.chart K a2) g2) σ), P.IsPrime →
      IsEtaleOverAt (awayE (sys.chart K a1) g1) (fibreProductNormalization K (awayE (sys.chart K a1) g1) (awayE (sys.chart K a2) g2) σ)
        (idealSet P) ∧
      IsEtaleOverAt (autImage K σ (awayE (sys.chart K a2) g2))
        (fibreProductNormalization K (awayE (sys.chart K a1) g1) (awayE (sys.chart K a2) g2) σ) (idealSet P) :=
    fun P hP => isEtaleOverAt_fibreProductNormalization_awayE K _ _ σ hg1 hg2 hg10 hg20
      (fun P0 hP0 => ⟨(hsys.2.2.2.2.1 a1 a2 σ P0 hP0).1, (hsys.2.2.2.2.1 a1 a2 σ P0 hP0).2.1⟩) P hP
  have hspan : spanIn (fibreProductNormalization K (awayE (sys.chart K a1) g1) (awayE (sys.chart K a2) g2) σ)
      (j (awayE (sys.chart K a1) g1)) =
      spanIn (fibreProductNormalization K (awayE (sys.chart K a1) g1) (awayE (sys.chart K a2) g2) σ)
      (σ '' j (awayE (sys.chart K a2) g2)) := by
    apply spanIn_eq_of_locE_maximal
    intro M hMx
    obtain ⟨hE1, hE2⟩ := hIH M hMx.isPrime
    have hσB2 : IsEtaleChart K (sys.charts K) (autImage K σ (awayE (sys.chart K a2) g2)) := by
      refine isEtaleChart_of_isEtaleOver K (sys.charts K) (isNormalDomE_autImage K σ hEt2.1)
        (field_mem_fracE_autImage K σ hEt2.2.1) a2 σ ?_
      rw [autImage_awayE_eq]
      exact isEtaleOver_awayE _ _ (apply_mem_autImage_of_mem K σ hg2) ((map_ne_zero σ).2 hg20)
    rw [← hIdl.2.2 σ _ hEt2 hSy2]
    exact hIdl.2.1.2 _ _ hEt1 hσB2 hSy1 (IsSystemChart.autImage K hSy2 σ) _ M hMx.isPrime
      (fibreProductNormalization_isNormalDomE hN K σ hEt1.1.1 hEt2.1.1) hE1 hE2
  rw [heq1, heq2]
  exact rootChartFibreEtale_of_rootChartEtaleBaseChange rootChartEtaleBaseChange adjoinUnitRootEtaleNormal k E K _ _ σ _ _ ph ph' s s' e
    hEt1.1 hEt2.1 (hIdl.1 _ hEt1 hSy1).1 (hIdl.1 _ hEt2 hSy2).1 hph hph0 hph' hph'0 he hs hs'
    (fibreProductNormalization_isNormalDomE hN K σ hEt1.1.1 hEt2.1.1) hR1.1 hR2.1 hIH hspan

end Foliation.AllRanks.Global.Stages

end
