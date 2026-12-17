import Foliation.AllRanks.Global.Stages.IsolatedPrimeOfEtale
import Foliation.AllRanks.Global.Stages.AdmissibilitySplitAtZ
import Foliation.AllRanks.Global.Stages.UnitIdealLocusEtaleChart
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.Stages.InitialChartsEtaleOffZ
import Foliation.AllRanks.Global.Stages.FibreEtaleLocalization
import Foliation.AllRanks.Global.Stages.CoarseIdealStep
import Foliation.AllRanks.Global.Stages.OneStepAssembly
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.FieldCriterion.TowerClaimGenericLemmas

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem ne_zero_of_not_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} {g : E} (hgQ : g ∉ idealSet Q) : g ≠ 0 := by
  rintro rfl; exact hgQ ⟨0, Q.zero_mem, rfl⟩

theorem coe_mem_idealSet_iff' {B : Subalgebra k E} (Q : Ideal B) (y : B) : (y : E) ∈ idealSet Q ↔ y ∈ Q := by
  constructor
  · rintro ⟨z, hz, hze⟩
    have : z = y := Subtype.ext hze
    rwa [← this]
  · intro hy; exact ⟨y, hy, rfl⟩

theorem mul_not_mem_idealSet {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {g g' : E} (hg : g ∈ B) (hg' : g' ∈ B)
    (hgQ : g ∉ idealSet Q) (hg'Q : g' ∉ idealSet Q) : g * g' ∉ idealSet Q := by
  rintro ⟨y, hyQ, hye⟩
  have : y = ⟨g, hg⟩ * ⟨g', hg'⟩ := Subtype.ext (by rw [hye]; rfl)
  rw [this] at hyQ
  rcases hQ.mem_or_mem hyQ with h | h
  · exact hgQ ⟨_, h, rfl⟩
  · exact hg'Q ⟨_, h, rfl⟩

theorem one_not_mem_idealSet_of_isPrime {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) : (1 : E) ∉ idealSet Q := by
  rintro ⟨y, hy, hy1⟩
  have : y = 1 := Subtype.ext hy1
  rw [this] at hy
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 hy)

theorem le_fracE_of_forall_mem_fracE (K : IntermediateField k E) {B : Subalgebra k E} (hB : ∀ a : K, (a : E) ∈ fracE B) :
    K ≤ InvariantIdeals.fractionFieldIn B := by
  intro x hx
  obtain ⟨p, hp, q, hq, -, e⟩ := hB ⟨x, hx⟩
  rw [show x = ((⟨x, hx⟩ : K) : E) from rfl, e]
  exact (InvariantIdeals.fractionFieldIn _).div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem _ hp) (InvariantIdeals.mem_fractionFieldIn_of_mem _ hq)

theorem exists_admissible_localization_offZ [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π)
    (Yl W : Model k K) (hWv : IsNormalVariety W) (hYW : Yl ⊆ W) (Cs : ChartFamily k E) (C : Subalgebra k E)
    (hEtC : IsEtaleChart K Cs C) (hCX : ∀ Q : Ideal C, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K C Q R)
    (x : Subalgebra k K) (hx : x ∈ Yl) (Q : Ideal C) (hQ : Q.IsPrime) (hlo : LiesOverPoint K C Q x)
    (hEOC : EtaleOverCoarseAt K Yl C (idealSet Q))
    (hgood : ∃ g' ∈ C, g' ∉ idealSet Q ∧ goodFnOfIsGood K F X π (awayE C g')) :
    ∃ Bx : Subalgebra k E, IsEtaleChart K Cs Bx ∧ (∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x) ∧
      (∀ P : Ideal Bx, P.IsPrime → EtaleOverCoarseAt K Yl Bx (idealSet P)) ∧ IsAdmissibleCoverE K X π Bx Bx ∧
      goodFnOfIsGood K F X π Bx := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨A₀, hA₀, hA₀Y, g, hg, hgQ, -, het⟩ := hEOC
  obtain ⟨g', hg', hg'Q, hG⟩ := hgood
  have hg0 : g ≠ 0 := ne_zero_of_not_mem_idealSet hgQ
  have hg'0 : g' ≠ 0 := ne_zero_of_not_mem_idealSet hg'Q
  have hgg'Q : g * g' ∉ idealSet Q := mul_not_mem_idealSet hQ hg hg' hgQ hg'Q
  have hgg' : g * g' ∈ C := C.mul_mem hg hg'
  have hgg'0 : g * g' ≠ 0 := mul_ne_zero hg0 hg'0
  have het1 : IsEtaleOver (Statement.mapToExtension K A₀) (awayE C (g * g')) := isEtaleOver_awayE_mul hg hg' hg0 hg'0 het
  obtain ⟨Q1, hQ1, hQ1m⟩ := CentreLocus.exists_prime_awayE_over C hgg' hgg'0 hQ hgg'Q
  have htr1 : idealSet Q1 ∩ (C : Set E) = idealSet Q := CentreLocus.prime_awayE_trace_eq hgg' hQ hgg'Q hQ1m
  have hlo1 : LiesOverPoint K (awayE C (g * g')) Q1 x := FieldCriterion.liesOver_of_le_of_inter_eq K (subalgebra_le_awayE C _) hQ1 htr1 hlo
  obtain ⟨hle1, hEt1⟩ := het1
  letI := (Subalgebra.inclusion hle1).toRingHom.toAlgebra
  haveI := hEt1
  haveI := hQ1
  obtain ⟨s, hsQ1, hsiso⟩ := exists_isolating_of_etale (R := Statement.mapToExtension K A₀) Q1
  have hs0 : (s : E) ≠ 0 := fun h0 => hsQ1 (by rw [show s = 0 from Subtype.ext h0]; exact Q1.zero_mem)
  have hsQ1' : (s : E) ∉ idealSet Q1 := fun h => hsQ1 ((coe_mem_idealSet_iff' Q1 s).1 h)
  obtain ⟨Qx, hQx, hQxm⟩ := CentreLocus.exists_prime_awayE_over (awayE C (g * g')) s.2 hs0 hQ1 hsQ1'
  have htrx : idealSet Qx ∩ ((awayE C (g * g')) : Set E) = idealSet Q1 := CentreLocus.prime_awayE_trace_eq s.2 hQ1 hsQ1' hQxm
  have hlox : LiesOverPoint K (awayE (awayE C (g * g')) s) Qx x :=
    FieldCriterion.liesOver_of_le_of_inter_eq K (subalgebra_le_awayE _ _) hQx htrx hlo1

  obtain ⟨p, hp, hlop⟩ := FieldCriterion.liesOver_of_toE_le K hle1 hQ1
  have hpY : localizationAt A₀ p ∈ Yl := hA₀Y ⟨p, hp, rfl⟩
  have hxp : x = localizationAt A₀ p := liesOver_unique_of_isVariety K hWv hYW hQ1 hx hpY hlo1 hlop
  have hA₀x : A₀ ≤ x := hxp ▸ Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A₀ p

  have hcomap : ∀ q' : Ideal (awayE C (g * g')), q'.IsPrime → LiesOverPoint K (awayE C (g * g')) q' x →
      q'.comap (algebraMap (Statement.mapToExtension K A₀) (awayE C (g * g'))) =
        Q1.comap (algebraMap (Statement.mapToExtension K A₀) (awayE C (g * g'))) := by
    intro q' hq' hlq
    ext ⟨a0, ha0⟩
    obtain ⟨b, hbA, rfl⟩ := Subalgebra.mem_map.1 ha0
    have hbB : ((b : K) : E) ∈ awayE C (g * g') := hle1 (Subalgebra.mem_map.2 ⟨b, hbA, rfl⟩)
    simp only [Ideal.mem_comap]
    rw [← coe_mem_idealSet_iff' q', ← coe_mem_idealSet_iff' Q1]
    exact (FieldCriterion.mem_idealSet_iff_mem_nonUnits_of_liesOver K hq' hlq (hA₀x hbA) hbB).trans
      (FieldCriterion.mem_idealSet_iff_mem_nonUnits_of_liesOver K hQ1 hlo1 (hA₀x hbA) hbB).symm
  have hEtB1 : IsEtaleChart K Cs (awayE C (g * g')) := CentreLocus.isEtaleChart_awayE K hEtC hgg' hgg'0
  have hEtBx : IsEtaleChart K Cs (awayE (awayE C (g * g')) s) := CentreLocus.isEtaleChart_awayE K hEtB1 s.2 hs0
  refine ⟨awayE (awayE C (g * g')) s, hEtBx, ⟨Qx, ⟨hQx, hlox⟩, ?_⟩, ?_, ?_, ?_⟩
  ·
    rintro Q'' ⟨hQ'', hlo''⟩
    have hq' : (Q''.comap (Subalgebra.inclusion (subalgebra_le_awayE (awayE C (g * g')) s))).IsPrime :=
      Ideal.IsPrime.comap _ (hK := hQ'')
    have hloq := (liesOver_awayE_iff K s.2 hs0 Q'' hQ'' x).1 hlo''
    have hsq : s ∉ Q''.comap (Subalgebra.inclusion (subalgebra_le_awayE (awayE C (g * g')) s)) := by
      intro hsq
      have hinv : (s : E)⁻¹ ∈ awayE (awayE C (g * g')) s := inv_mem_awayE_self _ _
      have e1 : (⟨(s : E)⁻¹, hinv⟩ : awayE (awayE C (g * g')) s) *
          (Subalgebra.inclusion (subalgebra_le_awayE (awayE C (g * g')) s) s) = 1 :=
        Subtype.ext (inv_mul_cancel₀ hs0)
      apply hQ''.ne_top
      rw [Ideal.eq_top_iff_one, ← e1]
      exact Q''.mul_mem_left _ hsq
    have hq'eq : Q''.comap (Subalgebra.inclusion (subalgebra_le_awayE (awayE C (g * g')) s)) = Q1 := by
      by_contra hne
      exact hsq (hsiso _ hq' (hcomap _ hq' hloq) hne)
    have hQxc : Qx.comap (Subalgebra.inclusion (subalgebra_le_awayE (awayE C (g * g')) s)) = Q1 := by
      ext y
      rw [Ideal.mem_comap, ← coe_mem_idealSet_iff' Q1, ← coe_mem_idealSet_iff' Qx, ← htrx]
      exact ⟨fun h => ⟨h, y.2⟩, fun h => h.1⟩
    letI := (Subalgebra.inclusion (subalgebra_le_awayE (awayE C (g * g')) (s : E))).toRingHom.toAlgebra
    haveI := awayE_isLocalization_away (awayE C (g * g')) (s : E) s.2 hs0
    have e1 := IsLocalization.map_under (Submonoid.powers (⟨(s : E), s.2⟩ : awayE C (g * g')))
      (awayE (awayE C (g * g')) s) Q''
    have e2 := IsLocalization.map_under (Submonoid.powers (⟨(s : E), s.2⟩ : awayE C (g * g')))
      (awayE (awayE C (g * g')) s) Qx
    rw [← e1, ← e2]
    congr 1
    exact hq'eq.trans hQxc.symm
  ·
    intro P hP
    refine ⟨A₀, hA₀, hA₀Y, 1, Subalgebra.one_mem _, one_not_mem_idealSet_of_isPrime hP,
      hle1.trans ((subalgebra_le_awayE _ _).trans (subalgebra_le_awayE _ _)), ?_⟩
    exact isEtaleOver_trans (isEtaleOver_trans ⟨hle1, hEt1⟩ (isEtaleOver_awayE _ _ s.2 hs0))
      (isEtaleOver_awayE_one _)
  ·
    refine ⟨le_rfl, hEtBx.1, fun y hy => isIntegral_algebraMap (x := (⟨y, hy⟩ : awayE (awayE C (g * g')) s)),
      fun P hP _ => ⟨le_rfl, 1, Subalgebra.one_mem _, one_not_mem_idealSet_of_isPrime hP, isEtaleOver_awayE_one _⟩⟩
  ·
    have hB1 : awayE C (g * g') = awayE (awayE C g') g := by
      rw [mul_comm]; exact InitialCharts.awayE_mul_eq_awayE_awayE C hg' hg hg'0 hg0
    have hNC : IsNormalDomE C := hEtC.1
    have hEtC1 : IsEtaleChart K Cs (awayE C g') := CentreLocus.isEtaleChart_awayE K hEtC hg' hg'0
    have hC1X := exists_liesOver_awayE_of_forall_prime K C g' hCX
    have hgC1 : g ∈ awayE C g' := subalgebra_le_awayE C g' hg
    have hG1 : goodFnOfIsGood K F X π (awayE (awayE C g') g) :=
      goodPP1_awayE K hKE F X π hXv hπ (awayE C g') (InvariantIdeals.awayIn_fg _ hNC.1 g')
        (le_fracE_of_forall_mem_fracE K hEtC1.2.1) hC1X hgC1 hg0 hG
    have hs1 : (s : E) ∈ awayE (awayE C g') g := hB1 ▸ s.2
    have hEtC2 : IsEtaleChart K Cs (awayE (awayE C g') g) := hB1 ▸ hEtB1
    have hG2 := goodPP1_awayE K hKE F X π hXv hπ (awayE (awayE C g') g)
      (InvariantIdeals.awayIn_fg _ (InvariantIdeals.awayIn_fg _ hNC.1 g') g) (le_fracE_of_forall_mem_fracE K hEtC2.2.1)
      (exists_liesOver_awayE_of_forall_prime K _ g hC1X) hs1 hs0 hG1
    have key : ∀ t : E, awayE (awayE C (g * g')) t = awayE (awayE (awayE C g') g) t := fun t => by rw [hB1]
    rw [key]; exact hG2

end Foliation.AllRanks.Global.Stages
