import Mathlib
import Foliation.AllRanks.Global.Assembly.TopChartClauses
import Foliation.Compat.Algebra.LogChartMonomials

open Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Statement.RationalCharts

universe u

namespace Foliation.AllRanks.Global.Assembly

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coe_mem_integralClosureInField_of_mem {K : IntermediateField k E} {A : Subalgebra k K} {L : IntermediateField k E}
    (hKL : K ≤ L) {a : K} (ha : a ∈ A) : ((a : K) : E) ∈ integralClosureInField K A L := by
  refine ⟨?_, hKL a.2⟩
  show IsIntegral (Statement.mapToExtension K A) ((a : K) : E)
  exact (isIntegral_algebraMap (R := Statement.mapToExtension K A) (A := E) (x := ⟨(a : E), Subalgebra.mem_map.2 ⟨a, ha, rfl⟩⟩))

theorem le_away_self {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (f : K) : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isGoodKummerChart_of_trivAffine {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {sX s1 : ℕ}
    {AX : Fin sX → Subalgebra k K} {π : IdealSheaf k K} (hS : LocalGoodness.FoliationSetting K F (Curves.GlobalStep.spaceOfAffineCharts AX) π)
    (ff : LocalGoodness.FrameData K F (Curves.GlobalStep.spaceOfAffineCharts AX) π) (hr : ff.numEquations = 0) {W' : Model k K} {La : LocalGoodness.DivisorList k K}
    (hLP : LocalGoodness.IsListedPiece ff W' La) {A1 : Fin s1 → Subalgebra k K} (hsp : Curves.GlobalStep.spaceOfAffineCharts A1 = W')
    {A : Subalgebra k K} {h : Fin La.length → K} (hAh : LocalGoodness.IsTrivializedAffine W' La A h) {t : K} (htA : t ∈ A)
    (ht0 : t ≠ 0) (htπ : ∀ R ∈ spec A, pullback (Curves.GlobalStep.spaceOfAffineCharts AX) π R = spanIn R {t})
    (hgc : InvariantIdeals.IsGoodAdmissibleCover K F (Statement.mapToExtension K A) (LocalGoodness.frameKummerChart ff A La h) (LocalGoodness.piGens K (Curves.GlobalStep.spaceOfAffineCharts AX) π A)) :
    IsGoodKummerChart K F AX π A1 A t (LocalGoodness.frameKummerField ff La h) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hKD := EtaleSpreading.isKummerDatum_of_trivAffine (K := K) (F := F) (X := Curves.GlobalStep.spaceOfAffineCharts AX) (π := π) hS ff W' La A h hLP.1 hAh
  obtain ⟨hKL, hKum, hAb⟩ := frameKummerField_kummer_abelian ff hr La h hKD
  obtain ⟨-, ⟨s, hs, hspan⟩, -, -⟩ := KummerCharts.kummerChartNormalFiniteEtaleOff K (Statement.mapToExtension K A) _ (LocalGoodness.toEFamily ff.equations) ff.rootDegree (LocalGoodness.toEFamily h) La.order hKD
  have hle : Statement.mapToExtension K A ≤ integralClosureInField K A (LocalGoodness.frameKummerField ff La h) :=
    fun x hx => KummerCharts.le_kummerChart K (Statement.mapToExtension K A) _ _ _ _ (LocalGoodness.mem_of_mem_toE K A) hx
  have htE : ((t : K) : E) ∈ Statement.mapToExtension K A := Subalgebra.mem_map.2 ⟨t, htA, rfl⟩
  have htE0 : ((t : K) : E) ≠ 0 := fun h0 => ht0 (Subtype.ext h0)
  have htP : ((t : K) : E) ∈ LocalGoodness.piGens K (Curves.GlobalStep.spaceOfAffineCharts AX) π A :=
    ⟨t, htA, fun R hR => by rw [htπ R hR]; exact Submodule.subset_span rfl, rfl⟩
  refine ⟨hAh.1, hsp ▸ hAh.2.1, htA, ht0, htπ, hKL, hKum, hAb, coe_mem_integralClosureInField_of_mem hKL htA,
    KummerCharts.kummerChart_isIntegrallyClosed K (Statement.mapToExtension K A) _ _ _ _, fg_integralClosureInField_of_spanning hAh.1.1 hKL s hs hspan, ?_, ?_⟩
  · intro P hP hfP
    refine ⟨⟨_, htE⟩, hfP _ rfl, hle, ?_⟩
    obtain ⟨h0, hev⟩ := hgc.1.2.choose_spec.choose_spec.2.2 _ htP htE0
    refine awayMap_etale_of_inclusion_etale hle ⟨_, htE⟩ htE0 ?_
    refine etale_inclusion_congr (awayE_eq_awaySubalgebra _ _) (by rw [awayE_eq_awaySubalgebra]; rfl) h0 _ hev
  · exact LocalGoodness.isGood_congr (spanIn_piGens_eq_of_principal htA htπ _ hle) hgc.2

theorem exists_away_isGoodKummerChart {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {sX s1 : ℕ}
    {AX : Fin sX → Subalgebra k K} {π : IdealSheaf k K} (hS : LocalGoodness.FoliationSetting K F (Curves.GlobalStep.spaceOfAffineCharts AX) π)
    (ff : LocalGoodness.FrameData K F (Curves.GlobalStep.spaceOfAffineCharts AX) π) (hr : ff.numEquations = 0) {W' : Model k K} {La : LocalGoodness.DivisorList k K}
    (hOT : ff.IsFrameOpenIn W' W') (hLP : LocalGoodness.IsListedPiece ff W' La) {A1 : Fin s1 → Subalgebra k K}
    (hsp : Curves.GlobalStep.spaceOfAffineCharts A1 = W') {B : Subalgebra k K} (hBc : IsAffineChart B) (hBW : spec B ⊆ W')
    {R : Subalgebra k K} (hR : R ∈ spec B) :
    ∃ f ∈ B, IsUnitIn R f ∧ ∃ (t : K) (h : Fin La.length → K), LocalGoodness.IsTrivializedAffine W' La (Desingularization.SemistableReduction.BirationalAlgebra.away B f) h ∧
      IsGoodKummerChart K F AX π A1 (Desingularization.SemistableReduction.BirationalAlgebra.away B f) t (LocalGoodness.frameKummerField ff La h) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hV : ff.IsFrameOpen W' := ⟨W', hOT⟩
  obtain ⟨A', h, hA'h, hRA'⟩ := LocalGoodness.exists_trivialisedAffine (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k) ff hLP.1 (hBW hR)
  obtain ⟨f1, hf1B, c1, hc1A', hf1U, hc1U, heq1⟩ := hB.refine hBc hA'h.1 hR hRA'
  have ht1 := LocalGoodness.isTrivializedAffine_away hA'h hc1A' hc1U.2.1
  rw [← heq1] at ht1
  have hRA1 : R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away B f1) := by
    rw [(hB.away_chart hBc hf1B hf1U.2.1).2]; exact ⟨hR, hf1U⟩
  obtain ⟨b, hbA1, hbU, t, htA1, ht0, htπ⟩ := exists_away_principal_centre hS ff hV ht1.1 ht1.2.1 hRA1
  have ht2 := LocalGoodness.isTrivializedAffine_away ht1 hbA1 hbU.2.1
  have hRA2 : R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away B f1) b) := by
    rw [(hB.away_chart ht1.1 hbA1 hbU.2.1).2]; exact ⟨hRA1, hbU⟩
  obtain ⟨p, hp, hRp⟩ := hRA2
  obtain ⟨a, hap, ha0, ht3, hgc⟩ := exists_away_goodCover_trivAffine hS ff hLP ht2 hp
  have haU : IsUnitIn R (a : K) := by rw [hRp]; exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp a).2 hap
  have hRA2' : R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away B f1) b) := ⟨p, hp, hRp⟩
  have hRA3 : R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away B f1) b) (a : K)) := by
    rw [(hB.away_chart ht2.1 a.2 ha0).2]; exact ⟨hRA2', haU⟩

  have htA3 : t ∈ Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away B f1) b) (a : K) := le_away_self _ _ (le_away_self _ _ htA1)
  have htπ3 : ∀ R' ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away B f1) b) (a : K)), pullback (Curves.GlobalStep.spaceOfAffineCharts AX) π R' = spanIn R' {t} :=
    fun R' hR' => htπ R' (LocalGoodness.spec_away_le ht2.1 a.2 ha0 hR')
  have hTop := isGoodKummerChart_of_trivAffine hS ff hr hLP hsp ht3 htA3 ht0 htπ3 hgc

  obtain ⟨n, hn, heq2⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.exists_away_away_eq hB hf1B hf1U.2.1 hbA1 hbU.2.1
  set f2 := f1 * (f1 ^ n * b) with hf2
  have hf2B : f2 ∈ B := B.mul_mem hf1B hn
  have hf20 : f2 ≠ 0 := mul_ne_zero hf1U.2.1 (mul_ne_zero (pow_ne_zero _ hf1U.2.1) hbU.2.1)
  have haB2 : (a : K) ∈ Desingularization.SemistableReduction.BirationalAlgebra.away B f2 := by rw [← heq2]; exact a.2
  obtain ⟨n', hn', heq3⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.exists_away_away_eq hB hf2B hf20 haB2 ha0
  have heqA : Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away B f1) b) (a : K) =
      Desingularization.SemistableReduction.BirationalAlgebra.away B (f2 * (f2 ^ n' * (a : K))) :=
    (congrArg (fun Y => Desingularization.SemistableReduction.BirationalAlgebra.away Y (a : K)) heq2).trans heq3
  have hf3B : f2 * (f2 ^ n' * (a : K)) ∈ B := B.mul_mem hf2B hn'
  have hf30 : f2 * (f2 ^ n' * (a : K)) ≠ 0 := mul_ne_zero hf20 (mul_ne_zero (pow_ne_zero _ hf20) ha0)
  rw [heqA] at hRA3 ht3 hTop
  have hU3 : IsUnitIn R (f2 * (f2 ^ n' * (a : K))) := by
    rw [(hB.away_chart hBc hf3B hf30).2] at hRA3; exact hRA3.2
  exact ⟨_, hf3B, hU3, t, h, ht3, hTop⟩

end

open Assembly in

theorem exists_topChart_cover : TrivializedKummerCoverExists.{u} := by
  classical
  intro k E _ _ _ K F sX AX π hS ff hξ hr W' La hMod hOT hLP s1 A1 hsp
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hVar : IsNormalVariety W' := by
    obtain ⟨J, hJ, -, hWeq, -⟩ := hMod
    rw [hWeq]; exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hS.2.2.2.2.1 hJ).1
  obtain ⟨⟨sc, hscfin, -, hsc, hWsc⟩, -⟩ := hVar
  have hBW : ∀ B ∈ sc, spec B ⊆ W' := fun B hB' R hR => by
    rw [hWsc]; exact Set.mem_biUnion hB' hR
  let Good : Subalgebra k K → K → Prop := fun B f => f ∈ B ∧ ∃ (t : K) (h : Fin La.length → K),
    LocalGoodness.IsTrivializedAffine W' La (Desingularization.SemistableReduction.BirationalAlgebra.away B f) h ∧
      IsGoodKummerChart K F AX π A1 (Desingularization.SemistableReduction.BirationalAlgebra.away B f) t (LocalGoodness.frameKummerField ff La h)
  have hq : ∀ B : Subalgebra k K, ∃ T' : Set K, B ∈ sc → T' ⊆ {f | Good B f} ∧ T'.Finite ∧
      ∀ R ∈ spec B, ∃ f ∈ T', IsUnitIn R f := by
    intro B
    by_cases hBs : B ∈ sc
    · obtain ⟨T', hT'sub, hT'fin, hT'cov⟩ := hB.qc (T := {f | Good B f}) (hsc B hBs) (fun f hf => hf.1)
      refine ⟨T', fun _ => ⟨hT'sub, hT'fin, fun R hR => hT'cov R hR ?_⟩⟩
      obtain ⟨f, hfB, hfU, t, h, hth, htop⟩ := exists_away_isGoodKummerChart hS ff hr hOT hLP hsp (hsc B hBs) (hBW B hBs) hR
      exact ⟨f, ⟨hfB, t, h, hth, htop⟩, hfU⟩
    · exact ⟨∅, fun h => absurd h hBs⟩
  choose T' hT' using hq
  let I : Set (Subalgebra k K × K) := ⋃ B ∈ sc, (fun f => (B, f)) '' T' B
  have hIfin : I.Finite := Set.Finite.biUnion hscfin fun B hB' => (hT' B hB').2.1.image _
  have hIgood : ∀ x ∈ I, Good x.1 x.2 := by
    intro x hx
    simp only [I, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨B, hB', f, hf, rfl⟩ := hx
    exact (hT' B hB').1 hf
  have hdata : ∀ x : Subalgebra k K × K, ∃ (t : K) (h : Fin La.length → K), x ∈ I →
      LocalGoodness.IsTrivializedAffine W' La (Desingularization.SemistableReduction.BirationalAlgebra.away x.1 x.2) h ∧
        IsGoodKummerChart K F AX π A1 (Desingularization.SemistableReduction.BirationalAlgebra.away x.1 x.2) t (LocalGoodness.frameKummerField ff La h) := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨-, t, h, h1, h2⟩ := hIgood x hx
      exact ⟨t, h, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun _ => 0, fun h => absurd h hx⟩
  choose tt hh hgood using hdata
  let eqv := hIfin.toFinset.equivFin
  let idx : Fin hIfin.toFinset.card → Subalgebra k K × K := fun c => (eqv.symm c : Subalgebra k K × K)
  have hidx : ∀ c, idx c ∈ I := fun c => (Set.Finite.mem_toFinset hIfin).1 (eqv.symm c).2
  refine ⟨hIfin.toFinset.card, fun c => Desingularization.SemistableReduction.BirationalAlgebra.away (idx c).1 (idx c).2, fun c => tt (idx c),
    fun c => hh (idx c), fun c => hgood (idx c) (hidx c), ?_⟩
  intro R hR
  rw [hWsc] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨B, hB', hRB⟩ := hR
  obtain ⟨f, hfT, hfU⟩ := (hT' B hB').2.2 R hRB
  have hmem : (B, f) ∈ I := by
    simp only [I, Set.mem_iUnion, Set.mem_image]
    exact ⟨B, hB', f, hfT, rfl⟩
  have hfB : f ∈ B := ((hT' B hB').1 hfT).1
  refine ⟨eqv ⟨(B, f), (Set.Finite.mem_toFinset hIfin).2 hmem⟩, ?_⟩
  have hc : idx (eqv ⟨(B, f), (Set.Finite.mem_toFinset hIfin).2 hmem⟩) = (B, f) := by
    simp only [idx, Equiv.symm_apply_apply]
  beta_reduce
  rw [hc, (hB.away_chart (hsc B hB') hfB hfU.2.1).2]
  exact ⟨hRB, hfU⟩

end Foliation.AllRanks.Global.Assembly
