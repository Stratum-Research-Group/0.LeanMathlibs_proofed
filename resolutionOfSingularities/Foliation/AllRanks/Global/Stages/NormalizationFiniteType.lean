import Foliation.AllRanks.Global.Stages.EtaleOffZFromStageCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 800000 in
theorem normE_fg [Desingularization.PerfectBaseField k] (D : Subalgebra k E) (hD : D.FG) : (normE D).FG := by
  set L := IntermediateField.adjoin k (D : Set E) with hL
  let D' : Subalgebra k L := D.comap L.val
  have hDL : ∀ x ∈ D, x ∈ L := fun x hx => IntermediateField.subset_adjoin k _ hx
  have hmapD : D'.map L.val = D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hDL x hx⟩, hx, rfl⟩
  have hFG' : D'.FG := Subalgebra.fg_of_fg_map D' L.val Subtype.val_injective (by rw [hmapD]; exact hD)
  have hFrac' : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField D' := by
    intro x
    have hx : (x : E) ∈ IntermediateField.adjoin k (D : Set E) := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨r, hr, s, hs, hxe⟩ := hx
    rw [Algebra.adjoin_eq] at hr hs
    by_cases h0 : s = 0
    · refine ⟨0, D'.zero_mem, 1, D'.one_mem, one_ne_zero, ?_⟩
      apply Subtype.ext
      rw [zero_div]
      show (x : E) = 0
      rw [hxe, h0, div_zero]
    · refine ⟨⟨r, hDL r hr⟩, hr, ⟨s, hDL s hs⟩, hs, fun h => h0 (congrArg Subtype.val h), ?_⟩
      apply Subtype.ext
      show (x : E) = r / s
      exact hxe
  have hN := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k hFG' hFrac').1.1
  have heq : (normalization D').map L.val = normE D := by
    apply le_antisymm
    · unfold normalization
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, y.2⟩
      let φ : D' →+* D :=
        { toFun := fun d => ⟨(d : L), d.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      exact IsIntegral.map_of_comp_eq φ (L.val : L →+* E) (RingHom.ext fun _ => rfl) hy
    · rintro x ⟨hxi, hxL⟩
      let y : L := ⟨x, hxL⟩
      have hy : IsIntegral D' y := by
        let φ' : D →+* D' :=
          { toFun := fun d => ⟨⟨d, hDL d d.2⟩, d.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        obtain ⟨p, hpm, hp⟩ := hxi
        refine ⟨p.map φ', hpm.map φ', ?_⟩
        apply Subtype.val_injective
        have h1 : (L.val : L →+* E).comp ((algebraMap D' L).comp φ') = algebraMap D E := RingHom.ext fun _ => rfl
        have h2 := Polynomial.hom_eval₂ p ((algebraMap D' L).comp φ') (L.val : L →+* E) y
        rw [h1] at h2
        rw [Polynomial.eval₂_map]
        show (L.val : L →+* E) _ = (0 : E)
        rw [h2]
        exact hp
      exact ⟨y, Algebra.subset_adjoin hy, rfl⟩
  rw [← heq]
  exact Subalgebra.FG.map _ hN

theorem isEtaleChart_self (K : IntermediateField k E) (CS : ChartFamily k E) (c : CS.ι)
    (hN : IsNormalDomE (CS.chart c)) (hK : ∀ a : K, (a : E) ∈ fracE (CS.chart c)) : IsEtaleChart K CS (CS.chart c) := by
  have hEt : ∀ Q : Ideal (CS.chart c), Q.IsPrime → IsEtaleOverAt (CS.chart c) (CS.chart c) (idealSet Q) := by
    intro Q hQ
    refine ⟨le_rfl, 1, (CS.chart c).one_mem, ?_, isEtaleOver_awayE _ 1 (CS.chart c).one_mem one_ne_zero⟩
    rintro ⟨x, hx, hx1⟩
    have : x = 1 := Subtype.ext hx1
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ hx))
  refine ⟨hN, hK, fun Q hQ => ⟨c, 1, CS.chart c, Q, hQ, le_rfl, by rw [autImage_one], hN, ?_, hEt Q hQ, ?_⟩⟩
  · apply Set.inter_eq_left.2
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  · rw [autImage_one]; exact hEt Q hQ

set_option maxHeartbeats 1600000 in

theorem stageCharts_isEtaleChart (Good : CoverGoodness k E) : StageChartsAreEtaleCharts Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx a
  obtain ⟨hk, -, -, -, hCP, hP, hsys, -⟩ := hctx
  haveI := hk
  letI := algebraOfLe (P.base_le (sys.pair a))
  have hSt := hsys.1 a
  obtain ⟨-, -, hFT, -, -, hcomp, -⟩ := hSt
  have hpi : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a)),
      (sys.datum a).π ((sys.datum a).σ0 f) = ((MvPolynomial.aeval (P.generators (sys.pair a)) f : CS.chart (sys.pair a)) : E) :=
    fun f => congrArg (fun φ => φ f) hcomp

  have hAfg : (CS.admissibleCover (sys.pair a)).FG := by
    obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hCP
    exact (hc (sys.pair a)).2.2.1.2.1.1
  obtain ⟨gA, hgAfin, hgA⟩ := Subalgebra.fg_def.1 hAfg
  letI : Algebra (MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a))) (sys.datum a).M := (sys.datum a).σ0.toAlgebra
  obtain ⟨s, hs⟩ := hFT.out
  set T' : Set E := gA ∪ Set.range (fun i => ((P.generators (sys.pair a) i : CS.chart (sys.pair a)) : E)) ∪
    (sys.datum a).π '' (s : Set (sys.datum a).M) with hT'
  have hT'fin : T'.Finite :=
    (hgAfin.union (Set.finite_range _)).union ((s.finite_toSet).image _)
  have hAT : ((CS.admissibleCover (sys.pair a) : Subalgebra k E) : Set E) ⊆ Algebra.adjoin k T' := by
    rw [← hgA]
    exact Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl hx))
  have haev : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a)),
      ((MvPolynomial.aeval (P.generators (sys.pair a)) f : CS.chart (sys.pair a)) : E) ∈ Algebra.adjoin k T' := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C x =>
      rw [MvPolynomial.aeval_C]
      exact hAT x.2
    | add p q hp hq =>
      rw [map_add, Subalgebra.coe_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, Subalgebra.coe_mul, MvPolynomial.aeval_X]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hD0 : Algebra.adjoin k (Set.range (sys.datum a).π) = Algebra.adjoin k T' := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨m, rfl⟩
      have hm : m ∈ Algebra.adjoin (MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a))) (s : Set (sys.datum a).M) := by
        rw [hs]; trivial
      induction hm using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
      | algebraMap f =>
        show (sys.datum a).π ((sys.datum a).σ0 f) ∈ _
        rw [hpi]; exact haev f
      | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    · refine Algebra.adjoin_le ?_
      rintro x ((hx | ⟨i, rfl⟩) | ⟨m, -, rfl⟩)
      · have hxA : x ∈ CS.admissibleCover (sys.pair a) := by rw [← hgA]; exact Algebra.subset_adjoin hx
        refine Algebra.subset_adjoin ⟨(sys.datum a).σ0 (MvPolynomial.C ⟨x, hxA⟩), ?_⟩
        rw [hpi, MvPolynomial.aeval_C]; rfl
      · refine Algebra.subset_adjoin ⟨(sys.datum a).σ0 (MvPolynomial.X i), ?_⟩
        rw [hpi, MvPolynomial.aeval_X]
      · exact Algebra.subset_adjoin ⟨m, rfl⟩
  have hD0fg : (Algebra.adjoin k (Set.range (sys.datum a).π)).FG := by
    rw [hD0]; exact Subalgebra.fg_def.2 ⟨T', hT'fin, rfl⟩
  have hN : IsNormalDomE (sys.chart K a) := ⟨normE_fg _ hD0fg, isIntClosedInFracE_normE _⟩
  have hBle : ∀ y ∈ CS.chart (sys.pair a), y ∈ sys.chart K a := by
    intro y hy
    have hgen := ((hP (sys.pair a)).1).adjoin_eq_top
    have hy' : (⟨y, hy⟩ : CS.chart (sys.pair a)) ∈ Algebra.adjoin (CS.admissibleCover (sys.pair a))
        (Set.range (P.generators (sys.pair a))) := by rw [hgen]; trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at hy'
    obtain ⟨f, hf⟩ := hy'
    have : y = (sys.datum a).π ((sys.datum a).σ0 f) := by
      rw [hpi]
      exact (congrArg Subtype.val hf).symm
    rw [this]
    exact self_le_normE _ (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hK : ∀ x : K, (x : E) ∈ fracE (sys.chart K a) := by
    intro x
    obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hCP
    obtain ⟨hch, -, hadm, -, -, hAB, -, -⟩ := hc (sys.pair a)
    obtain ⟨p, hp, q, hq, hq0, hpq⟩ := hch.2.1 x
    have hle : Statement.mapToExtension K (CS.base (sys.pair a)) ≤ CS.chart (sys.pair a) := hadm.1.trans hAB
    refine ⟨(p : E), hBle _ (hle ⟨p, hp, rfl⟩), (q : E), hBle _ (hle ⟨q, hq, rfl⟩), ?_, ?_⟩
    · intro h; exact hq0 (Subtype.ext h)
    · rw [hpq]; simp
  exact isEtaleChart_self K (sys.charts K) a hN hK

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

universe u

theorem stageChartsAreEtaleCharts {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : StageChartsAreEtaleCharts Good :=
  stageCharts_isEtaleChart Good

theorem nextChartsEtaleOffZ {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : NextChartsEtaleOffZ Good :=
  nextChartsEtaleOffZ_of_stageChartsAreEtaleCharts Good (stageChartsAreEtaleCharts Good)

end Foliation.AllRanks.Global.Stages

end
