import Foliation.AllRanks.Global.Stages.InitialStageSystem
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra
import Foliation.Compat.Algebra.ValuativeBlowupProperties
namespace Foliation.AllRanks.Global.Stages end Foliation.AllRanks.Global.Stages

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Stages.InitialCharts

open Desingularization.LogRegularModels Compat.Torification Stages

section gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem dominates_of_dominates_of_dominates {R S T : Subalgebra k E} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem le_localizationAt (A : Subalgebra k E) (p : Ideal A) : A ≤ localizationAt A p :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt {A : Subalgebra k E} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : E)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem localizationAt_le_of_inv_mem {A T : Subalgebra k E} {p : Ideal A} (hA : A ≤ T) (hinv : ∀ b : A, b ∉ p → (b : E)⁻¹ ∈ T) :
    localizationAt A p ≤ T := by
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro y (hy | ⟨b, hb, rfl⟩)
  · exact hA hy
  · exact hinv b hb

theorem not_mem_of_isUnitIn_localizationAt {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {y : B} (hy : IsUnitIn (localizationAt B Q) (y : E)) :
    y ∉ Q := fun h => (Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties.mem_nonUnits_localization_of_mem hQ h).2 hy

theorem awayE_le_of_le_inv_mem {C D : Subalgebra k E} {f : E} (hC : C ≤ D) (hf : f⁻¹ ∈ D) : awayE C f ≤ D := by
  unfold awayE
  rw [Algebra.adjoin_le_iff]
  rintro y (hy | hy)
  · exact hC hy
  · rw [Set.mem_singleton_iff] at hy
    rw [hy]; exact hf

theorem awayE_le_awayE_of_le {C D : Subalgebra k E} (h : C ≤ D) (f : E) : awayE C f ≤ awayE D f :=
  awayE_le_of_le_inv_mem (h.trans (subalgebra_le_awayE D f)) (inv_mem_awayE_self D f)

theorem awayE_mul_eq_awayE_awayE (D : Subalgebra k E) {a b : E} (haD : a ∈ D) (hbD : b ∈ D) (ha : a ≠ 0) (hb : b ≠ 0) :
    awayE D (a * b) = awayE (awayE D a) b := by
  apply le_antisymm
  · refine awayE_le_of_le_inv_mem ((subalgebra_le_awayE D a).trans (subalgebra_le_awayE _ b)) ?_
    rw [mul_inv]
    exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ b (inv_mem_awayE_self D a)) (inv_mem_awayE_self _ b)
  · have hD : D ≤ awayE D (a * b) := subalgebra_le_awayE D (a * b)
    have hab : (a * b)⁻¹ ∈ awayE D (a * b) := inv_mem_awayE_self D (a * b)
    have ha' : a⁻¹ ∈ awayE D (a * b) := by
      have : a⁻¹ = b * (a * b)⁻¹ := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ (hD hbD) hab
    have hb' : b⁻¹ ∈ awayE D (a * b) := by
      have : b⁻¹ = a * (a * b)⁻¹ := by field_simp
      rw [this]; exact Subalgebra.mul_mem _ (hD haD) hab
    exact awayE_le_of_le_inv_mem (awayE_le_of_le_inv_mem hD ha') hb'

theorem isEtaleOver_cancel {R A B : Subalgebra k E} (h1 : IsEtaleOver R A) (h2 : IsEtaleOver R B) (hAB : A ≤ B) :
    IsEtaleOver A B := by
  obtain ⟨hRA, e1⟩ := h1
  obtain ⟨hRB, e2⟩ := h2
  refine ⟨hAB, ?_⟩
  letI iRA : Algebra R A := (Subalgebra.inclusion hRA).toRingHom.toAlgebra
  letI iAB : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  letI iRB : Algebra R B := (Subalgebra.inclusion hRB).toRingHom.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale R A := e1
  haveI : Algebra.Etale R B := e2
  exact Algebra.Etale.of_restrictScalars R A B

theorem isEtaleOver_awayE_of_isEtaleOver {C C' : Subalgebra k E} (h : IsEtaleOver C C') {f : E} (hf : f ∈ C) (hf0 : f ≠ 0) :
    IsEtaleOver (awayE C f) (awayE C' f) := by
  have hfC' : f ∈ C' := h.1 hf
  exact InitialCharts.isEtaleOver_cancel (isEtaleOver_awayE C f hf hf0)
    (isEtaleOver_trans h (isEtaleOver_awayE C' f hfC' hf0)) (awayE_le_awayE_of_le h.1 f)

theorem isEtaleOverAt_trans_of_trace {A C D : Subalgebra k E} {Q' : Ideal D} (hQ' : Q'.IsPrime) {P : Set E}
    (htr : idealSet Q' ∩ (C : Set E) = P) (h1 : IsEtaleOverAt A C P) (h2 : IsEtaleOverAt C D (idealSet Q')) :
    IsEtaleOverAt A D (idealSet Q') := by
  obtain ⟨hAC, g, hgC, hgP, e1⟩ := h1
  obtain ⟨hCD, g', hg'D, hg'P, e2⟩ := h2
  have hgQ : g ∉ idealSet Q' := fun h => hgP (htr ▸ ⟨h, hgC⟩)
  have hg0 : g ≠ 0 := by rintro rfl; exact hgQ (zero_mem_idealSet Q')
  have hg'0 : g' ≠ 0 := by rintro rfl; exact hg'P (zero_mem_idealSet Q')
  refine ⟨hAC.trans hCD, g' * g, D.mul_mem hg'D (hCD hgC), ?_, ?_⟩
  · rintro ⟨y, hy, hyE⟩
    have hy' : y = (⟨g', hg'D⟩ : D) * ⟨g, hCD hgC⟩ := Subtype.ext hyE
    rw [hy'] at hy
    rcases hQ'.mem_or_mem hy with h | h
    · exact hg'P ⟨_, h, rfl⟩
    · exact hgQ ⟨_, h, rfl⟩
  · rw [awayE_mul_eq_awayE_awayE D hg'D (hCD hgC) hg'0 hg0]
    exact isEtaleOver_trans e1 (isEtaleOver_awayE_of_isEtaleOver e2 hgC hg0)

end gen

section withK

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem coe_mem_toE_iff {S : Subalgebra k K} {x : K} : (x : E) ∈ Statement.mapToExtension K S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem isUnitIn_toE_iff {S : Subalgebra k K} {x : K} : IsUnitIn (Statement.mapToExtension K S) (x : E) ↔ IsUnitIn S x := by
  unfold IsUnitIn
  rw [coe_mem_toE_iff, ← IntermediateField.coe_inv, coe_mem_toE_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 (by rw [h]; rfl), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 (Subtype.ext h), h3⟩

def _root_.Foliation.AllRanks.Global.Stages.interIntermediateField (T : Subalgebra k E) : Subalgebra k K := T.comap K.val

theorem mem_interIntermediateField {T : Subalgebra k E} {x : K} : x ∈ interIntermediateField K T ↔ (x : E) ∈ T := Iff.rfl

theorem isUnitIn_interIntermediateField {T : Subalgebra k E} {x : K} : IsUnitIn (interIntermediateField K T) x ↔ IsUnitIn T (x : E) := by
  unfold IsUnitIn
  rw [mem_interIntermediateField, mem_interIntermediateField, IntermediateField.coe_inv]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 (Subtype.ext h), h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h2 (by rw [h]; rfl), h3⟩

theorem isLocalSubalgebra_interIntermediateField {T : Subalgebra k E} (hT : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (interIntermediateField K T) := by
  intro x hx
  rcases hT (x : E) hx with h | h
  · exact Or.inl ((isUnitIn_interIntermediateField K).2 h)
  · right
    refine (isUnitIn_interIntermediateField K).2 ?_
    have : ((1 - x : K) : E) = 1 - (x : E) := by push_cast; rfl
    rw [this]; exact h

end withK

end Foliation.AllRanks.Global.Stages.InitialCharts

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification InitialCharts

universe v

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coveredPairChartEtaleOffZ_holds (Good : CoverGoodness k E) : CoveredPairChartEtaleOffZ Good := by
  intro hk hc hE K halg F X π V Y CS hcov c Q hQ hoff
  haveI := hk
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hv := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  obtain ⟨-, hXv, hπ, ⟨W, hWm, hVW⟩, -, -, -, hVY, hch, -⟩ := hcov
  obtain ⟨hbc, hbV, hadm, -, -, hAB, -, hBet⟩ := hch c
  have hoff' := hoff
  obtain ⟨R, hRX, hRl, hR1⟩ := hoff

  have hBQspec : locE (CS.chart c) Q ∈ spec (CS.chart c) := ⟨Q, hQ, rfl⟩
  have hBQloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (locE (CS.chart c) Q) := (hb.spec_iff.1 hBQspec).1
  have hSKloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (interIntermediateField K (locE (CS.chart c) Q)) := isLocalSubalgebra_interIntermediateField K hBQloc
  have hBle : (CS.chart c) ≤ locE (CS.chart c) Q := le_localizationAt (CS.chart c) Q
  have hbaseB : Statement.mapToExtension K (CS.base c) ≤ (CS.chart c) := hadm.1.trans hAB
  have hbaseSK : (CS.base c) ≤ interIntermediateField K (locE (CS.chart c) Q) := fun x hx => hBle (hbaseB ((coe_mem_toE_iff K).2 hx))

  have hSKR : Dominates (interIntermediateField K (locE (CS.chart c) Q)) R := by
    refine ⟨fun x hx => hRl.1 ((coe_mem_toE_iff K).2 hx), ?_⟩
    rintro x ⟨hxR, hxU⟩
    have hxE : (x : E) ∈ nonUnits (Statement.mapToExtension K R) := ⟨(coe_mem_toE_iff K).2 hxR, fun h => hxU ((isUnitIn_toE_iff K).1 h)⟩
    obtain ⟨hx1, hx2⟩ := hRl.2 hxE
    exact ⟨hx1, fun h => hx2 ((isUnitIn_interIntermediateField K).1 h)⟩

  obtain ⟨R1, ⟨hR1sp, hSKR1⟩, -⟩ := hb.centre hSKloc hbaseSK

  have hR1W : R1 ∈ W := hVW.1 (hbV hR1sp)
  obtain ⟨J, -, -, hWJ, -⟩ := hWm
  rw [hWJ] at hR1W
  obtain ⟨R₀, hR₀X, -, -, -, -, -, -, hdom₀⟩ := hR1W
  have hRR₀ : R = R₀ := hv.dom_eq hXv hRX hR₀X hSKloc hSKR (dominates_of_dominates_of_dominates hSKR1 hdom₀)
  subst hRR₀

  obtain ⟨AX, hAXc, hRAX, hAXX⟩ := hv.pt hXv hRX
  obtain ⟨S, -, hSAX, -, hπS⟩ := hπ AX hAXc hAXX
  have hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := (hb.spec_iff.1 hRAX).1
  have hAXR : AX ≤ R := (hb.spec_iff.1 hRAX).2.1
  have hf : ∃ f ∈ S, IsUnitIn R f := by
    by_contra hno
    push_neg at hno
    have hsub : S ⊆ nonUnits R := fun f hfS => ⟨hAXR (hSAX hfS), hno f hfS⟩
    have h1 : (1 : K) ∈ spanIn R S := by have h1' := hπS R hRAX ▸ hR1; exact h1'
    have h2 : (1 : K) ∈ nonUnits R := by
      rw [← hb.nonU_add hRloc]
      exact Submodule.span_mono hsub h1
    exact h2.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  obtain ⟨f, hfS, hfU⟩ := hf

  obtain ⟨t, ht⟩ := hAXc.1
  have hT'fin : ((t : Set K) ∪ {f⁻¹}).Finite := (t.finite_toSet).union (Set.finite_singleton _)
  have hT'sub : (t : Set K) ∪ {f⁻¹} ⊆ R1 := by
    rintro y (hy | hy)
    · exact hdom₀.1 (hAXR (ht ▸ Algebra.subset_adjoin hy))
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hdom₀.1 hfU.2.2
  obtain ⟨h, hhb, hhU, hT'h⟩ := hb.spread hR1sp hT'fin hT'sub
  have hAXh : AX ≤ Desingularization.SemistableReduction.BirationalAlgebra.away (CS.base c) h := by
    rw [← ht]; exact Algebra.adjoin_le (fun y hy => hT'h (Or.inl hy))
  have hfh : f⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (CS.base c) h := hT'h (Or.inr rfl)
  obtain ⟨hA0c, hA0sp⟩ := hb.away_chart hbc hhb hhU.2.1

  have hA0Y : spec (Desingularization.SemistableReduction.BirationalAlgebra.away (CS.base c) h) ⊆ Y := by
    intro R' hR'
    have hR'A0 := hR'
    rw [hA0sp] at hR'
    obtain ⟨hR'b, -⟩ := hR'
    have hR'loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := (hb.spec_iff.1 hR'b).1
    have hA0R' : Desingularization.SemistableReduction.BirationalAlgebra.away (CS.base c) h ≤ R' := (hb.spec_iff.1 hR'A0).2.1
    obtain ⟨R₀', ⟨hR₀'sp, hR'R₀'⟩, -⟩ := hb.centre hR'loc (hAXh.trans hA0R')
    have hAXR₀' : AX ≤ R₀' := (hb.spec_iff.1 hR₀'sp).2.1
    have hfR₀' : f ∈ R₀' := hAXR₀' (hSAX hfS)
    have hfUR' : IsUnitIn R' f := ⟨hA0R' (hAXh (hSAX hfS)), hfU.2.1, hA0R' hfh⟩
    have hfUR₀' : IsUnitIn R₀' f := by
      by_contra hn
      exact (hR'R₀'.2 ⟨hfR₀', hn⟩).2 hfUR'
    have h1 : (1 : K) ∈ π R₀' := by
      rw [hπS R₀' hR₀'sp]
      have : (1 : K) = (⟨f⁻¹, hfUR₀'.2.2⟩ : R₀') • f := by
        rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hfU.2.1).symm
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hfS)
    exact hVY R' (hbV hR'b) ⟨R₀', hAXX hR₀'sp, hR'R₀', h1⟩

  have hR1le : Statement.mapToExtension K R1 ≤ locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB).toRingHom) := by
    obtain ⟨p, hp, hpU, hR1p, -⟩ := hb.atPrime (hb.spec_iff.1 hR1sp).2.1 hR1sp
    rw [hR1p]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ interIntermediateField K (locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB).toRingHom)) := by
      refine (localizationAt_le_of_inv_mem (T := interIntermediateField K (locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB).toRingHom))) (p := p) (fun y hy => le_localizationAt _ _ (hadm.1 ((coe_mem_toE_iff K).2 hy))) ?_) hx
      intro b hbp
      have hbU : IsUnitIn R1 (b : K) := by
        by_contra hn; exact hbp ((hpU b).2 hn)
      have hbU' : IsUnitIn (interIntermediateField K (locE (CS.chart c) Q)) (b : K) := ⟨hSKR1.1 hbU.1, hbU.2.1, hSKR1.1 hbU.2.2⟩
      have hbQ := not_mem_of_isUnitIn_localizationAt (y := ⟨((b : K) : E), hbaseB ((coe_mem_toE_iff K).2 b.2)⟩) hQ ((isUnitIn_interIntermediateField K).1 hbU')
      have hbA : ((b : K) : E) ∈ (CS.admissibleCover c) := hadm.1 ((coe_mem_toE_iff K).2 b.2)
      have hnot : (⟨((b : K) : E), hbA⟩ : (CS.admissibleCover c)) ∉ Q.comap (Subalgebra.inclusion hAB).toRingHom := by
        intro hm; exact hbQ hm
      have := inv_mem_localizationAt hnot
      rw [mem_interIntermediateField, IntermediateField.coe_inv]; exact this
    exact hx'
  haveI := hQ
  have hqAp : (Q.comap (Subalgebra.inclusion hAB).toRingHom).IsPrime := Ideal.comap_isPrime _ _
  have hAQB : locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB).toRingHom) ≤ locE (CS.chart c) Q := by
    refine localizationAt_le_of_inv_mem (fun y hy => hBle (hAB hy)) ?_
    intro a ha
    exact inv_mem_localizationAt (b := ⟨(a : E), hAB a.2⟩) ha
  have hRle : Statement.mapToExtension K R ≤ locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB).toRingHom) :=
    (Subalgebra.map_mono hdom₀.1).trans hR1le
  have hoffA : PrimeOffZ K X π (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB).toRingHom) := by
    refine ⟨R, hRX, ⟨hRle, ?_⟩, hR1⟩
    intro y hy
    exact ⟨hRle hy.1, fun hU => (hRl.2 hy).2 ⟨hAQB hU.1, hU.2.1, hAQB hU.2.2⟩⟩
  have hEtA := hadm.2.2.2 _ hqAp hoffA
  have hEtB := hBet Q hQ hoff'
  have hEt := isEtaleOverAt_trans_of_trace hQ (idealSet_comap_inclusion hAB Q).symm hEtA hEtB
  obtain ⟨-, g, hgB, hgQ, hgEt⟩ := hEt
  have hhE : ((h : K) : E) ∈ Statement.mapToExtension K (CS.base c) := (coe_mem_toE_iff K).2 hhb
  have hh0 : ((h : K) : E) ≠ 0 := fun h0 => hhU.2.1 (Subtype.ext h0)
  have hg0 : g ≠ 0 := fun h0 => hgQ (h0 ▸ zero_mem_idealSet Q)
  have e1 := isEtaleOver_awayE_of_isEtaleOver hgEt hhE hh0
  rw [← awayE_mul_eq_awayE_awayE _ hgB (hbaseB hhE) hg0 hh0] at e1
  have htoE : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (CS.base c) h) =
      awayE (Statement.mapToExtension K (CS.base c)) ((h : K) : E) := by
    unfold Desingularization.SemistableReduction.BirationalAlgebra.away awayE Statement.mapToExtension
    rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, ← Subalgebra.coe_map, map_inv₀]
    rfl
  have hhU' : IsUnitIn (interIntermediateField K (locE (CS.chart c) Q)) h := ⟨hSKR1.1 hhU.1, hhU.2.1, hSKR1.1 hhU.2.2⟩
  have hhQ := not_mem_of_isUnitIn_localizationAt (y := ⟨((h : K) : E), hbaseB hhE⟩) hQ ((isUnitIn_interIntermediateField K).1 hhU')
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away (CS.base c) h, hA0c, hA0Y, g * ((h : K) : E), (CS.chart c).mul_mem hgB (hbaseB hhE), ?_, ?_, ?_⟩
  · rintro ⟨y, hy, hyE⟩
    have hy' : y = (⟨g, hgB⟩ : CS.chart c) * ⟨((h : K) : E), hbaseB hhE⟩ := Subtype.ext hyE
    rw [hy'] at hy
    rcases hQ.mem_or_mem hy with h1 | h1
    · exact hgQ ⟨_, h1, rfl⟩
    · exact hhQ h1
  · rw [htoE]; exact e1.1
  · rw [htoE]; exact e1

end Foliation.AllRanks.Global.Stages
