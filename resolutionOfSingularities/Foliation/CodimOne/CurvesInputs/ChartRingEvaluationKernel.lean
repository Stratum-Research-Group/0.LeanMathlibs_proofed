import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

section Hens
variable {A B : Type*} [CommRing A] [CommRing B]

theorem _root_.Foliation.CodimOne.CurvesInputs.isUnit_of_isUnit_map_of_surjective [IsLocalRing A] [Nontrivial B] (f : A →+* B) (hf : Function.Surjective f)
    {a : A} (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨b, hb⟩ := hf (↑u⁻¹ : B)
  have h1 : f (a * b) = 1 := by rw [map_mul, ← hu, hb, Units.mul_inv]
  have hk : 1 - a * b ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, map_one, h1, sub_self]
  have hker : RingHom.ker f ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f)
  have hnm : a * b ∉ IsLocalRing.maximalIdeal A := by
    intro hm
    have := (IsLocalRing.maximalIdeal A).add_mem (hker hk) hm
    rw [sub_add_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hu' : IsUnit (a * b) := by
    by_contra h
    exact hnm ((IsLocalRing.mem_maximalIdeal _).2 h)
  exact isUnit_of_mul_isUnit_left hu'

theorem _root_.Foliation.CodimOne.CurvesInputs.map_mem_maximalIdeal_of_surjective [IsLocalRing A] [IsLocalRing B] (f : A →+* B) (hf : Function.Surjective f) {a : A}
    (ha : a ∈ IsLocalRing.maximalIdeal A) : f a ∈ IsLocalRing.maximalIdeal B := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at *
  exact fun h => ha (CodimOne.CurvesInputs.isUnit_of_isUnit_map_of_surjective f hf h)

theorem _root_.Foliation.CodimOne.CurvesInputs.henselianLocalRing_of_surjective [HenselianLocalRing A] [Nontrivial B] (f : A →+* B) (hf : Function.Surjective f) :
    HenselianLocalRing B := by
  letI hl : IsLocalRing B := IsLocalRing.of_surjective' f hf
  refine { toIsLocalRing := hl, is_henselian := ?_ }
  intro g hg b0 hb0 hd
  obtain ⟨G, hGmap, -, hGm⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective hf g) hg
  obtain ⟨a0, rfl⟩ := hf b0
  have e1 : f (G.eval a0) = g.eval (f a0) := by rw [← hGmap, Polynomial.eval_map_apply]
  have e2 : f (G.derivative.eval a0) = g.derivative.eval (f a0) := by
    rw [← hGmap, Polynomial.derivative_map, Polynomial.eval_map_apply]
  have h1 : G.eval a0 ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← e1] at hb0
    exact hb0 (hu.map f)
  have h2 : IsUnit (G.derivative.eval a0) := CodimOne.CurvesInputs.isUnit_of_isUnit_map_of_surjective f hf (by rw [e2]; exact hd)
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian G hGm a0 h1 h2
  refine ⟨f a, ?_, ?_⟩
  · show g.eval (f a) = 0
    rw [← hGmap, Polynomial.eval_map_apply, Polynomial.IsRoot.eq_zero ha, map_zero]
  · rw [← map_sub]; exact CodimOne.CurvesInputs.map_mem_maximalIdeal_of_surjective f hf ha'

end Hens

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure_of_coefficientFieldLifts' (h1 : CoefficientFieldLifts S) (r : k) : algebraMap k E r ∈ S.liftFieldAlgClosure := by
  obtain ⟨L, hL⟩ := exists_intermediateField_mem_iff_mem_liftFieldAlgClosure_of_coefficientFieldLifts_ringPart h1
  rw [hL]; exact L.algebraMap_mem r

theorem _root_.Foliation.CodimOne.CurvesInputs.up_algebraMap_of_coefficientFieldLifts (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (r : k) : S.residueEvalInv (algebraMap k Ω r) = algebraMap k E r := by
  rw [← hS.residueEval_algebraMap r]; exact up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS (CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure_of_coefficientFieldLifts' h1 r)

theorem _root_.Foliation.CodimOne.CurvesInputs.ev_omega_eq_zero (hL2 : ValuationRingPreimageHenselian S) {M : Fin S.dim → ℝ} (hMQ : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.residueEval (S.scaledParam M i) = 0 := by
  have hA : S.scaledParam M i ∈ S.valuationRingScaledHenselization M := subset_henselizationIn_ringPart _ _ _ (Or.inr ⟨i, rfl⟩)
  exact ((hL2.2.2.2.2.2.2 M hMQ).2.2.2.1 ⟨_, hA⟩).1 (Ideal.subset_span ⟨i, rfl⟩)

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_scaledParamIdeal_of_mem_R_of_ev_eq_zero (h1 : CoefficientFieldLifts S) (hS : S.IsStandardRings) (hL2 : ValuationRingPreimageHenselian S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice)
    (x : S.chartScaledHenselization c M) (hx0 : S.residueEval x = 0) : x ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M := by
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
  have hχx : ((χ x : c.stageRing S.extendedTower.numBlocks) : Ω) = 0 := by
    have e : S.residueEval ((x : E) - S.residueEvalInv (χ x)) = 0 := hev
    rw [ev_sub_of_isStdRg' hS (hOsh _ x.2) hmem.1.1, hmem.2, hx0] at e
    simpa using e.symm
  have hup : upH (χ x) = 0 := Subtype.ext (by show S.residueEvalInv (χ x) = 0; rw [hχx, up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS])
  rw [hup, map_zero, hmkeq, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact hx

end

end Foliation.Curves.LocalToGlobal
