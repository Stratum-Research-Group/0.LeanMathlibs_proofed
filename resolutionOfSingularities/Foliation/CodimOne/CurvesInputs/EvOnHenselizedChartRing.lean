import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.CurvesLemmasWhenSharpRingIsO
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_mem_chart_R_of_mem_R (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice)
    (x : S.chartScaledHenselization c M) : S.residueEval x ∈ c.stageRing S.extendedTower.numBlocks := by
  classical
  obtain ⟨hle, ⟨hH, hmax⟩, huniv⟩ := (hD5 c hc M hM).2.1
  letI := hH
  haveI hLR : IsLocalRing (S.chartScaledHenselization c M) := hH.toIsLocalRing
  have hMQ : ∀ i, M i ∈ divisibleValueGroup S.residueField := fun i => (hM i).1
  have hOsh : ∀ y ∈ S.chartScaledHenselization c M, y ∈ S.strictHenselization := fun y hy => CodimOne.CurvesInputs.R_le_Osh hS hL2 hD5 hc hM hy
  have hevω := CodimOne.CurvesInputs.ev_omega_eq_zero hL2 hMQ
  have hIm : S.scaledParamIdeal (S.chartScaledHenselization c M) M ≤ IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) := by
    refine Ideal.span_le.2 ?_
    rintro a ⟨i, hi⟩
    refine (hmax a).2 ?_
    show ‖S.residueEval (a : E)‖ < 1
    rw [hi, hevω]; simp
  have hInt : S.scaledParamIdeal (S.chartScaledHenselization c M) M ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal (S.chartScaledHenselization c M)).ne_top (top_le_iff.1 (h ▸ hIm))
  haveI : Nontrivial (S.chartScaledHenselization c M ⧸ S.scaledParamIdeal (S.chartScaledHenselization c M) M) := Ideal.Quotient.nontrivial_iff.2 hInt
  haveI : HenselianLocalRing (S.chartScaledHenselization c M ⧸ S.scaledParamIdeal (S.chartScaledHenselization c M) M) :=
    CodimOne.CurvesInputs.henselianLocalRing_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hevI : ∀ a ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M, S.residueEval (a : E) = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro a ⟨i, hi⟩; rw [hi, hevω]
    · exact ev_zero_of_isStdRg' hS
    · intro a b _ _ ha hb
      show S.residueEval ((a : E) + b) = 0
      rw [hS.residueEval_add _ (hOsh _ a.2) _ (hOsh _ b.2), ha, hb, add_zero]
    · intro r a _ ha
      show S.residueEval ((r : E) * a) = 0
      rw [hS.residueEval_mul _ (hOsh _ r.2) _ (hOsh _ a.2), ha, mul_zero]
  have key : ∀ s ∈ Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M)),
      S.residueEval s ∈ c.stageRing S.extendedTower.numBlocks ∧ ∃ a : S.chartScaledHenselization c M, (a : E) = s - S.residueEvalInv (S.residueEval s) ∧ a ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem s hs =>
      rcases hs with hs | ⟨i, rfl⟩
      · refine ⟨hs.2, ⟨0, ?_, Ideal.zero_mem _⟩⟩
        rw [up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS hs.1]; simp
      · refine ⟨by rw [hevω]; exact (c.stageRing _).zero_mem, ⟨⟨_, CodimOne.CurvesInputs.omega_mem_R' c M i⟩, ?_, Ideal.subset_span ⟨i, rfl⟩⟩⟩
        rw [hevω, up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS, sub_zero]
    | algebraMap r =>
      refine ⟨by rw [hS.residueEval_algebraMap]; exact (c.stageRing _).algebraMap_mem r, ⟨0, ?_, Ideal.zero_mem _⟩⟩
      rw [hS.residueEval_algebraMap, CodimOne.CurvesInputs.up_algebraMap_of_coefficientFieldLifts h1 hS]; simp
    | add a b ha' hb' iha ihb =>
      obtain ⟨ha, a', ha1, ha2⟩ := iha
      obtain ⟨hb, b', hb1, hb2⟩ := ihb
      have hA := hOsh a (hle ha'); have hB := hOsh b (hle hb')
      refine ⟨by rw [hS.residueEval_add _ hA _ hB]; exact (c.stageRing _).add_mem ha hb, ⟨a' + b', ?_, Ideal.add_mem _ ha2 hb2⟩⟩
      rw [Subalgebra.coe_add, ha1, hb1, hS.residueEval_add _ hA _ hB,
        up_add_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc ha) (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc hb)]
      ring
    | mul a b ha' hb' iha ihb =>
      obtain ⟨ha, a', ha1, ha2⟩ := iha
      obtain ⟨hb, b', hb1, hb2⟩ := ihb
      have hA := hOsh a (hle ha'); have hB := hOsh b (hle hb')
      refine ⟨by rw [hS.residueEval_mul _ hA _ hB]; exact (c.stageRing _).mul_mem ha hb, ?_⟩
      refine ⟨⟨a, hle ha'⟩ * b' + ⟨S.residueEvalInv (S.residueEval b), CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M hb⟩ * a', ?_,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb2) (Ideal.mul_mem_left _ _ ha2)⟩
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, ha1, hb1, hS.residueEval_mul _ hA _ hB,
        up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc ha) (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc hb)]
      ring
  have hRJ := CodimOne.CurvesInputs.chart_topRing_subset_normLeOneIn_isDominatedHenselianSubring_isIntegrallyClosed hS h7 c hc
  letI hHJ : HenselianLocalRing (c.stageRing S.extendedTower.numBlocks) := henselianLocalRing_of_isDominatedHenselianSubring hRJ.2.1
  let φ : Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M)) →ₐ[k] c.stageRing S.extendedTower.numBlocks :=
    { toFun := fun s => ⟨S.residueEval s, (key s s.2).1⟩
      map_one' := Subtype.ext (ev_one_of_isStdRg' hS)
      map_mul' := fun a b => Subtype.ext (hS.residueEval_mul _ (hOsh _ (hle a.2)) _ (hOsh _ (hle b.2)))
      map_zero' := Subtype.ext (ev_zero_of_isStdRg' hS)
      map_add' := fun a b => Subtype.ext (hS.residueEval_add _ (hOsh _ (hle a.2)) _ (hOsh _ (hle b.2)))
      commutes' := fun r => Subtype.ext (hS.residueEval_algebraMap r) }
  have hφ : ∀ s : Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M)),
      ((s : E) ∈ S.positiveValuationSet → φ s ∈ IsLocalRing.maximalIdeal (c.stageRing S.extendedTower.numBlocks)) ∧ ((s : E) ∉ S.positiveValuationSet → IsUnit (φ s)) := by
    intro s
    constructor
    · intro hs
      rw [mem_maximalIdeal_iff_norm_lt_one hRJ.2.1.1]
      exact hs
    · intro hs
      rw [isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hRJ.2.1.1]
      exact le_antisymm ((hRJ.1 (key s s.2).1).2) (not_lt.1 hs)
  obtain ⟨χ, ⟨hχ1, hχ2⟩, -⟩ := huniv (c.stageRing S.extendedTower.numBlocks) φ hφ
  let upH : c.stageRing S.extendedTower.numBlocks →ₐ[k] S.chartScaledHenselization c M :=
    { toFun := fun a => ⟨S.residueEvalInv a, CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M a.2⟩
      map_one' := Subtype.ext (up_one_of_coefficientFieldLifts_of_isStdRg h1 hS)
      map_mul' := fun a b => Subtype.ext (up_mul_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc a.2) (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc b.2))
      map_zero' := Subtype.ext (up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS)
      map_add' := fun a b => Subtype.ext (up_add_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc a.2) (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc b.2))
      commutes' := fun r => Subtype.ext (CodimOne.CurvesInputs.up_algebraMap_of_coefficientFieldLifts h1 hS r) }
  let mk := Ideal.Quotient.mkₐ k (S.scaledParamIdeal (S.chartScaledHenselization c M) M)
  have hmkeq : ∀ y, mk y = Ideal.Quotient.mk (S.scaledParamIdeal (S.chartScaledHenselization c M) M) y := fun y => rfl
  have hmax' : ∀ y : S.chartScaledHenselization c M, (y : E) ∈ S.positiveValuationSet → mk y ∈ IsLocalRing.maximalIdeal _ := fun y hy => by
    rw [hmkeq]
    exact CodimOne.CurvesInputs.map_mem_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective ((hmax y).2 hy)
  let φ0 := mk.comp (Subalgebra.inclusion hle)
  have hφ0 : ∀ s : Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M)),
      ((s : E) ∈ S.positiveValuationSet → φ0 s ∈ IsLocalRing.maximalIdeal _) ∧ ((s : E) ∉ S.positiveValuationSet → IsUnit (φ0 s)) := by
    intro s
    constructor
    · intro hs
      exact hmax' (Subalgebra.inclusion hle s) hs
    · intro hs
      have : IsUnit (Subalgebra.inclusion hle s) := by
        by_contra hn
        exact hs ((hmax _).1 ((IsLocalRing.mem_maximalIdeal _).2 hn))
      exact this.map mk
  have hu := huniv (S.chartScaledHenselization c M ⧸ S.scaledParamIdeal (S.chartScaledHenselization c M) M) φ0 hφ0
  have heq : mk = mk.comp (upH.comp χ) := by
    refine hu.unique ⟨fun h hh => hmax' h hh, ?_⟩
      ⟨fun h hh => ?_, ?_⟩
    · intro s h e
      show mk h = mk (Subalgebra.inclusion hle s)
      congr 1
      exact Subtype.ext e.symm
    · refine hmax' _ ?_
      have hχ := hχ1 h hh
      rw [mem_maximalIdeal_iff_norm_lt_one hRJ.2.1.1] at hχ
      show ‖S.residueEval (S.residueEvalInv (χ h))‖ < 1
      rw [(up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc (χ h).2)).2]
      exact hχ
    · intro s h e
      show mk (upH (χ h)) = mk (Subalgebra.inclusion hle s)
      rw [hχ2 s h e]
      obtain ⟨a, ha1, ha2⟩ := (key s s.2).2
      refine Eq.symm ((Ideal.Quotient.eq).2 ?_)
      have : Subalgebra.inclusion hle s - upH (φ s) = a := by
        apply Subtype.ext
        rw [ha1]; rfl
      rw [this]; exact ha2
  have hx := congrArg (fun f => f x) heq
  simp only [AlgHom.comp_apply] at hx
  have hdiff := (Ideal.Quotient.eq).1 hx
  have hev := hevI _ hdiff
  have hmem := (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7 hc (χ x).2))
  have e : S.residueEval ((x : E) - S.residueEvalInv (χ x)) = 0 := hev
  rw [ev_sub_of_isStdRg' hS (hOsh _ x.2) hmem.1.1, hmem.2, sub_eq_zero] at e
  rw [e]; exact (χ x).2

end

end Foliation.Curves.LocalToGlobal

namespace Foliation.CodimOne.CurvesInputs

open Curves.LocalToGlobal StrictHenselianSetting Statement Curves.Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem ev_maps_R_onto_chart_R_of_isStandardLocalSetting : TowerChartEvaluationKernel (k := k) (Ω := Ω) (E := E) := by
  intro S hS h1C h7 h10 c hc M hM
  have hS' := hS.isStdRg
  have h1 := coefficientFieldLifts_of_isStandardLocalSetting' S hS
  have hL2 := valuationRingPreimageHenselian_of_isStandardLocalSetting S hS
  have hD5 := chartScaledHenselizationIsRegular_of_isStandardLocalSetting S hS h1C h7 h10
  refine ⟨fun x hx => ⟨R_le_Osh hS' hL2 hD5 hc hM hx,
    ev_mem_chart_R_of_mem_R h1 hS' hL2 hD5 h7 hc hM ⟨x, hx⟩⟩, fun a ha => ?_, fun x => ?_⟩
  · refine ⟨S.residueEvalInv a, up_mem_R h1 hS' h7 hc M ha, ?_⟩
    exact (up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (mem_Ka_of_mem_chart_topRing hS' h7 hc ha)).2
  · constructor
    · exact mem_scaledParamIdeal_of_mem_R_of_ev_eq_zero h1 hS' hL2 hD5 h7 hc hM x
    · intro hx
      exact ev_eq_zero_of_mem_scaledParamIdeal_of_isStdRg hS' (fun i => (hM i).1)
        (fun y hy => R_le_Osh hS' hL2 hD5 hc hM hy) hx

end Foliation.CodimOne.CurvesInputs
