import Foliation.AllRanks.Global.FieldCriterion.InvariantBlowupFinalForms
import Foliation.AllRanks.Global.FieldCriterion.KummerSystemUnconditional
import Foliation.AllRanks.Global.FieldCriterion.KummerSystemCoveredPair
import Foliation.AllRanks.Global.FieldCriterion.ValuationRingsContainingNormalisations
import Foliation.AllRanks.Global.KummerCharts.KummerChartChangeOfTrivialization
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization
import Foliation.AllRanks.Global.LocalGoodness.KummerChartAway

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness FieldCriterion Classical

section GenP1

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnitIn_div_of_spanIn_eq {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : spanIn R {x} = spanIn R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ spanIn R {y} := by rw [← heq]; exact Submodule.subset_span rfl
  have h2 : y ∈ spanIn R {x} := by rw [heq]; exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h2
  rw [Algebra.smul_def] at hr hs
  have hr' : (r : K) * y = x := hr
  have hs' : (s : K) * x = y := hs
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have : x / y = (r : K) := by rw [← hr']; field_simp
    rw [this]; exact r.2
  · have : (x / y)⁻¹ = (s : K) := by rw [inv_div, ← hs']; field_simp
    rw [this]; exact s.2

theorem exists_valuationSubring_dominating_locAt_centred {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) :
    ∃ V : ValuationSubring E, (∀ x ∈ Desingularization.LogRegularModels.localizationAt B Q, x ∈ V) ∧ (∀ b ∈ B, b ∈ V) ∧
      ∀ b ∈ B, (b ∈ Stages.idealSet Q ↔ V.valuation b < 1) := by
  have : IsLocalRing (Desingularization.LogRegularModels.localizationAt B Q).toSubring := isLocalRing_localizationAt_toSubring hQ
  obtain ⟨V, hVle⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk (Desingularization.LogRegularModels.localizationAt B Q).toSubring)
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hVle
  have hmem : ∀ x : E, x ∈ Desingularization.LogRegularModels.localizationAt B Q → x ∈ V := fun x hx => hsub hx
  have hBV : ∀ b ∈ B, b ∈ V := fun b hb => hmem b (InvariantIdeals.self_le_localizationAt B Q hb)
  refine ⟨V, hmem, hBV, fun b hb => ?_⟩
  have hbV : b ∈ V := hBV b hb
  have hle : V.valuation b ≤ 1 := (V.valuation_le_one_iff b).2 hbV
  constructor
  · intro hbQ
    refine lt_of_le_of_ne hle (fun h1 => ?_)
    have hU : IsUnit (⟨b, hbV⟩ : V) := (V.valuation_eq_one_iff ⟨b, hbV⟩).2 h1
    have hbL : b ∈ Desingularization.LogRegularModels.localizationAt B Q := InvariantIdeals.self_le_localizationAt B Q hb
    have hU' : IsUnit (⟨b, hbL⟩ : (Desingularization.LogRegularModels.localizationAt B Q).toSubring) := hloc.map_nonunit ⟨b, hbL⟩ hU
    obtain ⟨h0, hi⟩ := (isUnit_subring_iff_inv_mem hbL).1 hU'
    have hbQ' : (⟨b, hb⟩ : B) ∈ Q := (mem_idealSet_iff_mem_ideal Q hb).1 hbQ
    have hN := quotient_mem_nonUnits_localizationAt hQ (a := ⟨b, hb⟩) hbQ'
      (show (1 : B) ∉ Q from fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h))
    simp only [OneMemClass.coe_one, div_one] at hN
    exact hN.2 ⟨hbL, h0, hi⟩
  · intro hlt
    by_contra hbQ
    have hbQ' : (⟨b, hb⟩ : B) ∉ Q := fun h => hbQ ((mem_idealSet_iff_mem_ideal Q hb).2 h)
    have hinv : b⁻¹ ∈ V := hmem _ (InvariantIdeals.inv_mem_localizationAt_of_not_mem ⟨b, hb⟩ hbQ')
    have hb0 : b ≠ 0 := fun h => hbQ' (by
      have : (⟨b, hb⟩ : B) = 0 := Subtype.ext h
      rw [this]; exact Q.zero_mem)
    have hU : IsUnit (⟨b, hbV⟩ : V) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨b⁻¹, hinv⟩, Subtype.ext ?_⟩
      show b * b⁻¹ = 1
      exact mul_inv_cancel₀ hb0
    rw [(V.valuation_eq_one_iff ⟨b, hbV⟩).1 hU] at hlt
    exact lt_irrefl _ hlt

theorem awayE_one_eq_self (B : Subalgebra k E) : Stages.awayE B 1 = B := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    rcases hx with hx | hx
    · exact hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, inv_one]
      exact B.one_mem
  · intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)

theorem autImage_refl_eq_self (K : IntermediateField k E) (B : Subalgebra k E) : Stages.autImage K (AlgEquiv.refl) B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

def toValuationSubringHom (V : ValuationSubring E) (B'' : Subalgebra k E) (hB : ∀ x ∈ B'', x ∈ V) : B'' →+* V where
  toFun x := ⟨(x : E), hB x x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def valuationCentreIdeal (V : ValuationSubring E) (B'' : Subalgebra k E) (hB : ∀ x ∈ B'', x ∈ V) : Ideal B'' :=
  Ideal.comap (toValuationSubringHom V B'' hB) (IsLocalRing.maximalIdeal V)

theorem valuationCentreIdeal_isPrime (V : ValuationSubring E) (B'' : Subalgebra k E) (hB : ∀ x ∈ B'', x ∈ V) :
    (valuationCentreIdeal V B'' hB).IsPrime :=
  Ideal.IsPrime.comap (toValuationSubringHom V B'' hB)

theorem mem_idealSet_valuationCentreIdeal_iff (V : ValuationSubring E) (B'' : Subalgebra k E) (hB : ∀ x ∈ B'', x ∈ V) {x : E}
    (hx : x ∈ B'') : x ∈ Stages.idealSet (valuationCentreIdeal V B'' hB) ↔ V.valuation x < 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : toValuationSubringHom V B'' hB y ∈ IsLocalRing.maximalIdeal V := Ideal.mem_comap.1 hy
    exact (ValuationSubring.valuation_lt_one_iff V _).1 hy'
  · intro h
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    show (⟨x, hx⟩ : B'') ∈ valuationCentreIdeal V B'' hB
    exact Ideal.mem_comap.2 ((ValuationSubring.valuation_lt_one_iff V ⟨x, hB x hx⟩).2 h)

end GenP1

section Main

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem kummerChart_away_eq_awayE_isEtaleOver [Desingularization.PerfectBaseField k] (A₀ : Subalgebra k K) (hch : IsAffineChart A₀) {f : K} (hf : f ∈ A₀) (hf0 : f ≠ 0)
    {piA : Ideal (Statement.mapToExtension K A₀)} {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (hh : Fin t → E) (e : Fin t → ℕ)
    (hKD : KummerCharts.IsKummerDatum K (Statement.mapToExtension K A₀) piA G m hh e) :
    IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) ∧
    (∃ piD : Ideal (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f)), KummerCharts.IsKummerDatum K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f)) piD G m hh e) ∧
    KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f)) G m hh e = InvariantIdeals.awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A₀) G m hh e) (f : E) ∧
    InvariantIdeals.IsEtaleOver (KummerCharts.kummerChart K (Statement.mapToExtension K A₀) G m hh e) (KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f)) G m hh e) := by
  have hchf := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hch hf hf0
  have hAle : A₀ ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle : Statement.mapToExtension K A₀ ≤ Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) := Subalgebra.map_mono hAle
  have k3 := KummerCharts.kummerChartBaseChangeOpen K (Statement.mapToExtension K A₀) piA G m hh e hKD (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f)) hle (mem_of_mem_toE K _)
    (hchf.1.1.map _) (fun P hP => localizationAt_away_eq hf hf0 hle P hP)
  have hfE0 : ((f : K) : E) ≠ 0 := fun h' => hf0 (by exact_mod_cast h')
  have hchart : KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f)) G m hh e =
      InvariantIdeals.awayIn (KummerCharts.kummerChart K (Statement.mapToExtension K A₀) G m hh e) (f : E) := by
    rw [toE_away]
    exact kummerChart_awayE K (Statement.mapToExtension K A₀) (mem_of_mem_toE K A₀) (mem_toE hf) hfE0 _ _ _ _
  refine ⟨hchf.1, ⟨_, k3.1⟩, hchart, ?_⟩
  rw [hchart]
  exact isEtaleOver_awayIn_self _ (KummerCharts.le_kummerChart K _ _ _ _ _ (mem_of_mem_toE K A₀) (mem_toE hf)) hfE0

theorem kummerChart_isEtaleChart_of_trivAffine : KummerChartIsEtaleChart K F X π := by
  intro h0 ff V La af Mb hD CS hK hCP U hU hLP A h hTA
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hKDall : TrivializedAffineKummerData K F X π := EtaleSpreading.isKummerDatum_of_trivAffine
  have hKDA := hKDall h0 ff U (listOnBlowup V La Mb) A h hLP.1 hTA
  have : IsAlgClosed E := hKDA.isAlgClosed_ambient
  have hAB : Statement.mapToExtension K A ≤ frameKummerChart ff A (listOnBlowup V La Mb) h := KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (mem_of_mem_toE K A)
  refine ⟨kummerChart_isNormalDomE K _ _ _ _ _ _ hKDA, ?_, ?_⟩
  · intro a
    obtain ⟨x, hx, y, hy, hy0, hxy⟩ := hKDA.exists_eq_div (a : E) a.2
    exact ⟨x, hAB hx, y, hAB hy, hy0, hxy⟩
  intro Q hQ
  obtain ⟨p, hp, hlies⟩ := exists_liesOver_localizationAt_of_toE_le K hAB hQ
  have hRA : Desingularization.LogRegularModels.localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hRY : Desingularization.LogRegularModels.localizationAt A p ∈ normalizedBlowup V af := hU.1 (hTA.2.1 hRA)
  obtain ⟨hYo, -, hLY⟩ := nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD
  have hYv : IsNormalVariety (normalizedBlowup V af) := isNormalVariety_of_isFrameOpen K F X π ff hYo ⟨_, hRY⟩
  obtain ⟨c, Qc, hQc, hliesc⟩ := (hCP.2.2.2.2.2.2.2.2.2.1).2 _ hRY
  obtain ⟨Ac, hc, A'c, mc, hTAc, -, hA'c, hA'sub, hAA', hm, -, -, hBc⟩ := hK c
  have hTc := isTrivializedAffine_listOnBlowup K F X π h0 ff hD hTAc hA'c hA'sub hAA' hm
  have hKDc := hKDall h0 ff (normalizedBlowup V af) (listOnBlowup V La Mb) A'c (Fin.append hc mc) hLY hTc
  have hA'B : Statement.mapToExtension K A'c ≤ CS.chart c := by
    rw [hBc]; exact KummerCharts.le_kummerChart K (Statement.mapToExtension K A'c) _ _ _ _ (mem_of_mem_toE K A'c)
  obtain ⟨p', hp', hl'⟩ := exists_liesOver_localizationAt_of_toE_le K hA'B hQc
  have hEq : Desingularization.LogRegularModels.localizationAt A'c p' = Desingularization.LogRegularModels.localizationAt A p :=
    eq_of_liesOver_of_liesOver K (normalizedBlowup V af) hYv _ (hA'sub ⟨p', hp', rfl⟩) _ hRY (CS.chart c) Qc hQc hl' hliesc
  have hRA' : Desingularization.LogRegularModels.localizationAt A p ∈ spec A'c := ⟨p', hp', hEq.symm⟩

  have hu : ∀ a, IsUnitIn (Desingularization.LogRegularModels.localizationAt A p) (Fin.append hc mc a / h a) := by
    intro a
    have e1 := (hTA.2.2 a).2 _ hRA
    have e2 := (hTc.2.2 a).2 _ hRA'
    exact isUnitIn_div_of_spanIn_eq (hTc.2.2 a).1 (hTA.2.2 a).1 (e2.symm.trans e1)
  obtain ⟨f, hf, g, hg, huf, hug, hfg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k hTA.1 hA'c hRA hRA'
  have hf0 : f ≠ 0 := huf.2.1
  have hg0 : g ≠ 0 := hug.2.1
  have hcf := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hTA.1 hf hf0
  have hRf : Desingularization.LogRegularModels.localizationAt A p ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A f) := by rw [hcf.2]; exact ⟨hRA, huf⟩
  have hTfin : (Set.range (fun a => Fin.append hc mc a / h a) ∪
      Set.range (fun a => (Fin.append hc mc a / h a)⁻¹)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  have hTsub : Set.range (fun a => Fin.append hc mc a / h a) ∪
      Set.range (fun a => (Fin.append hc mc a / h a)⁻¹) ⊆ (Desingularization.LogRegularModels.localizationAt A p : Set K) := by
    rintro x (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact (hu a).1
    · exact (hu a).2.2
  obtain ⟨f2, hf2, huf2, hT⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isUnitIn_subset_away k hRf hTfin hTsub
  have hf20 : f2 ≠ 0 := huf2.2.1
  obtain ⟨hch1, ⟨pi1, hKD1⟩, hc1, he1⟩ := kummerChart_away_eq_awayE_isEtaleOver K A hTA.1 hf hf0 _ _ _ _ hKDA
  obtain ⟨-, ⟨pi2, hKD2⟩, hc2, he2⟩ := kummerChart_away_eq_awayE_isEtaleOver K (Desingularization.SemistableReduction.BirationalAlgebra.away A f) hch1 hf2 hf20 _ _ _ _ hKD1
  have hf2' : f2 ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A'c g := hfg ▸ hf2
  obtain ⟨hch1c, ⟨pi1c, hKD1c⟩, hc1c, he1c⟩ := kummerChart_away_eq_awayE_isEtaleOver K A'c hA'c hg hg0 _ _ _ _ hKDc
  obtain ⟨-, -, hc2c, he2c⟩ := kummerChart_away_eq_awayE_isEtaleOver K (Desingularization.SemistableReduction.BirationalAlgebra.away A'c g) hch1c hf2' hf20 _ _ _ _ hKD1c
  have hDc : Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A'c g) f2) = Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2) := by
    rw [← hfg]
  rw [hDc] at he2c

  obtain ⟨u, hudef⟩ : ∃ u : Fin (listOnBlowup V La Mb).length → E, u = fun a => (((Fin.append hc mc a / h a : K) : K) : E) :=
    ⟨_, rfl⟩
  have huD : ∀ a, u a ≠ 0 ∧ u a ∈ (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) ∧ (u a)⁻¹ ∈ (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) := by
    intro a
    rw [hudef]
    dsimp only
    refine ⟨fun h' => (hu a).2.1 (by exact_mod_cast h'), mem_toE (hT (Or.inl ⟨a, rfl⟩)), ?_⟩
    have hinv : ((((Fin.append hc mc a / h a : K) : K) : E))⁻¹ = ((((Fin.append hc mc a / h a)⁻¹ : K) : K) : E) := by
      norm_cast
    rw [hinv]; exact mem_toE (hT (Or.inr ⟨a, rfl⟩))
  have k4 := KummerCharts.kummerChartChangeOfTrivialization K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) pi2 (toEFamily ff.equations) ff.rootDegree (toEFamily h) (listOnBlowup V La Mb).order hKD2 u huD
  dsimp only at k4
  obtain ⟨-, hle1, hle2, hfe1, hfe2⟩ := k4
  have hh' : (fun a => u a * toEFamily h a) = toEFamily (Fin.append hc mc) := by
    funext a
    have hha : ((h a : K) : E) ≠ 0 := fun h' => (hTA.2.2 a).1 (by exact_mod_cast h')
    simp only [hudef, toEFamily]
    push_cast
    field_simp
  have hkey2 : ∃ hle : KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) (toEFamily ff.equations) ff.rootDegree (toEFamily (Fin.append hc mc)) (listOnBlowup V La Mb).order ≤
      KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h) u) (Fin.append (listOnBlowup V La Mb).order (listOnBlowup V La Mb).order),
      KummerCharts.IsFiniteEtaleOver hle := by
    rw [← hh']; exact ⟨hle2, hfe2⟩
  obtain ⟨hle2', hfe2'⟩ := hkey2
  set B'' := KummerCharts.kummerChart K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h) u)
    (Fin.append (listOnBlowup V La Mb).order (listOnBlowup V La Mb).order) with hB''def

  have etB : InvariantIdeals.IsEtaleOver (frameKummerChart ff A (listOnBlowup V La Mb) h) B'' := by
    have e12 := isEtaleOver_trans he1 he2
    exact isEtaleOver_trans e12 ⟨hle1, hfe1.2⟩
  have etBc : InvariantIdeals.IsEtaleOver (CS.chart c) B'' := by
    rw [hBc]
    have e12 := isEtaleOver_trans he1c he2c
    exact isEtaleOver_trans e12 ⟨hle2', hfe2'.2⟩

  obtain ⟨Vv, hlocV, hBV, hiff⟩ := exists_valuationSubring_dominating_locAt_centred hQ
  have hDR : Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2 ≤ Desingularization.LogRegularModels.localizationAt A p :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec (by rw [(Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hch1 hf2 hf20).2]; exact ⟨hRf, huf2⟩)
  have hDV : ∀ x ∈ (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)), x ∈ Vv := fun x hx => hlocV x (hlies.1 (Subalgebra.map_mono hDR hx))
  have hB''V : ∀ x ∈ B'', x ∈ Vv := fun x hx => isIntegral_mem_valuationSubring Vv hDV hx.1
  have hQ''p := valuationCentreIdeal_isPrime Vv B'' hB''V
  have hBB'' : frameKummerChart ff A (listOnBlowup V La Mb) h ≤ B'' := etB.1
  have hone : (1 : E) ∉ Stages.idealSet (valuationCentreIdeal Vv B'' hB''V) := by
    rintro ⟨y, hy, hy1⟩
    have : y = 1 := Subtype.ext hy1
    rw [this] at hy
    exact hQ''p.ne_top ((Ideal.eq_top_iff_one _).2 hy)
  refine ⟨c, AlgEquiv.refl, B'', valuationCentreIdeal Vv B'' hB''V, hQ''p, hBB'', ?_, ?_, ?_, ?_, ?_⟩
  · show Stages.autImage K AlgEquiv.refl (CS.chart c) ≤ B''
    rw [autImage_refl_eq_self]; exact etBc.1
  ·
    have hKDbig : KummerCharts.IsKummerDatum K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) pi2 (toEFamily ff.equations) ff.rootDegree (Fin.append (toEFamily h) u)
        (Fin.append (listOnBlowup V La Mb).order (listOnBlowup V La Mb).order) :=
      { isAlgClosed_base := hKD2.isAlgClosed_base, charZero_base := hKD2.charZero_base, isAlgClosed_ambient := hKD2.isAlgClosed_ambient,
        fg := hKD2.fg, isIntegrallyClosed := hKD2.isIntegrallyClosed, mem_functionField := hKD2.mem_functionField, exists_eq_div := hKD2.exists_eq_div, rootDegree_pos := hKD2.rootDegree_pos,
        equationOrder_pos := fun a => by
          refine Fin.addCases (fun i => ?_) (fun j => ?_) a
          · rw [Fin.append_left]; exact hKD2.equationOrder_pos i
          · rw [Fin.append_right]; exact hKD2.equationOrder_pos j
        frame_mem_ne_zero := hKD2.frame_mem_ne_zero
        equation_mem_ne_zero := fun a => by
          refine Fin.addCases (fun i => ?_) (fun j => ?_) a
          · rw [Fin.append_left]; exact hKD2.equation_mem_ne_zero i
          · rw [Fin.append_right]; exact ⟨by rw [hudef]; exact (Fin.append hc mc j / h j : K).2, (huD j).1⟩
        isUnit_localizationAt_of_not_le := fun P hP hnP => by
          refine ⟨(hKD2.isUnit_localizationAt_of_not_le P hP hnP).1, fun a => ?_⟩
          refine Fin.addCases (fun i => ?_) (fun j => ?_) a
          · rw [Fin.append_left]; exact (hKD2.isUnit_localizationAt_of_not_le P hP hnP).2 i
          · rw [Fin.append_right]
            exact ⟨Statement.Restated.le_localizationAt (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) P hP.ne_top (huD j).2.1,
              Statement.Restated.le_localizationAt (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) P hP.ne_top (huD j).2.2⟩ }
    exact kummerChart_isNormalDomE K (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A f) f2)) pi2 _ _ _ _ hKDbig
  · ext x
    constructor
    · rintro ⟨hx, hxB⟩
      exact (hiff x hxB).2 ((mem_idealSet_valuationCentreIdeal_iff Vv B'' hB''V (hBB'' hxB)).1 hx)
    · intro hx
      have hxB : x ∈ frameKummerChart ff A (listOnBlowup V La Mb) h := by obtain ⟨y, -, rfl⟩ := hx; exact y.2
      exact ⟨(mem_idealSet_valuationCentreIdeal_iff Vv B'' hB''V (hBB'' hxB)).2 ((hiff x hxB).1 hx), hxB⟩
  · refine ⟨hBB'', 1, B''.one_mem, hone, ?_⟩
    rw [awayE_one_eq_self]
    obtain ⟨hh1, he⟩ := etB
    exact ⟨hh1, he⟩
  · refine ⟨etBc.1.trans le_rfl |> fun h' => by rw [autImage_refl_eq_self]; exact etBc.1, 1, B''.one_mem, hone, ?_⟩
    rw [awayE_one_eq_self, autImage_refl_eq_self]
    obtain ⟨hh1, he⟩ := etBc
    exact ⟨hh1, he⟩

end Main

end Foliation.AllRanks.Global.FieldCriterion
