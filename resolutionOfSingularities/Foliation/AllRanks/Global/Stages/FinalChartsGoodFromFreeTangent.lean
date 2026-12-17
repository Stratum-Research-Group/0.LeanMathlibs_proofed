import Foliation.AllRanks.Global.Stages.GoodnessFromFreeTangent
import Foliation.AllRanks.Global.InvariantIdeals.LocalizationAwayLemmas

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_liesOver_awayE_of_forall_prime (K : IntermediateField k E) {Yi : Model k K} (B : Subalgebra k E) (g : E)
    (hB : ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ Yi, LiesOverPoint K B Q R) :
    ∀ Q : Ideal (awayE B g), Q.IsPrime → ∃ R ∈ Yi, LiesOverPoint K (awayE B g) Q R := by
  intro Q hQ
  have hle : B ≤ awayE B g := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨R, hR, hlo⟩ := hB _ (Ideal.IsPrime.comap (Subalgebra.inclusion hle) (hK := hQ))
  have hdom := dominates_locE_comap hle Q hQ
  exact ⟨R, hR, ⟨hlo.1.trans hdom.1, hlo.2.trans hdom.2⟩⟩

theorem exists_liesOver_base_of_isOpenIn_model {K : IntermediateField k E} {X π Yi : _} (hW : ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W)
    (B : Subalgebra k E) (hB : ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ Yi, LiesOverPoint K B Q R) :
    ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K B Q R := by
  intro Q hQ
  obtain ⟨R, hR, hlo⟩ := hB Q hQ
  obtain ⟨W, ⟨J, -, -, hWJ, -⟩, hYW⟩ := hW
  have hRW : R ∈ normalizedBlowup X J := hWJ ▸ hYW.1 hR
  obtain ⟨R1, hR1, -, -, -, -, -, -, hdom1⟩ := hRW
  refine ⟨R1, hR1, ⟨(Subalgebra.map_mono hdom1.1).trans hlo.1, ?_⟩⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hnu⟩
  have hyN : y ∈ nonUnits R1 := ⟨hy, fun hU => hnu (isUnitIn_toE_coe_of_isUnitIn K hU)⟩
  exact hlo.2 (coe_mem_nonUnits_toE K (hdom1.2 hyN))

theorem exists_ne_zero_mem_idealOnChart_of_primes_liesOver [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)
    (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (C : Subalgebra k E)
    (hCX : ∀ Q : Ideal C, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K C Q R) : ∃ f ∈ idealOnChart K X π C, f ≠ 0 := by
  classical
  have hQ0 : (⊥ : Ideal C).IsPrime := Ideal.isPrime_bot
  obtain ⟨R, hRX, hlo⟩ := hCX ⊥ hQ0
  obtain ⟨A0, hA0, hRA0, hA0X⟩ := exists_chart_spec_subset_of_isVariety K hXv R hRX
  obtain ⟨S, -, -, ⟨s, hsS, hs0⟩, hS⟩ := hπ A0 hA0 hA0X
  have hqc := idealStalkE_subset_spanIn_locE_idealOnChart K X X hXv subset_rfl (exists_chart_spec_subset_of_isVariety K hXv) π hπ C hCX ⊥ hQ0 R hRX hlo
  have hsR : s ∈ π R := by rw [hS R hRA0]; exact Submodule.subset_span hsS
  have hsE := hqc ⟨s, hsR, rfl⟩
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hle : Submodule.span (locE C ⊥) (idealOnChart K X π C) ≤ ⊥ :=
    Submodule.span_le.2 (fun y hy => by
      show y ∈ ((⊥ : Submodule (locE C ⊥) E) : Set E)
      rw [Submodule.bot_coe, Set.mem_singleton_iff]; exact hno y hy)
  have h0 : ((s : K) : E) = 0 := by
    have := hle hsE
    rwa [Submodule.mem_bot] at this
  exact hs0 (by exact_mod_cast h0)

theorem finalChartsGoodNearPrimes_of_finalChartsHaveFreeTangentLocally (hT1 : FinalChartsHaveFreeTangentLocally (k := k) (E := E)) : FinalChartsGoodNearPrimes (k := k) (E := E) goodFnOfIsGood := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hpin hfin a Q hQ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  obtain ⟨g, hg, hgQ, hT⟩ := hT1 hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch hfin a Q hQ
  refine ⟨g, hg, hgQ, ?_⟩
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hEt := CoarseIdeal.isEtaleChart_constructedChart K hk hcov hP hsys a
  have hN : IsNormalDomE ((sys S.length).chart K a) := hEt.1
  have hg0 : g ≠ 0 := by
    rintro rfl; exact hgQ ⟨0, Q.zero_mem, rfl⟩
  have hfgC : (awayE ((sys S.length).chart K a) g).FG := InvariantIdeals.awayIn_fg _ hN.1 g
  have hIC : IsIntegrallyClosed (awayE ((sys S.length).chart K a) g) :=
    InvariantIdeals.isIntegrallyClosed_awayIn (InvariantIdeals.isIntegrallyClosed_of_forall_isIntegral _ (mem_of_isIntegral_of_isNormalDomE hN)) hg hg0
  have hKC : K ≤ InvariantIdeals.fractionFieldIn (awayE ((sys S.length).chart K a) g) := by
    rw [show (awayE ((sys S.length).chart K a) g) = InvariantIdeals.awayIn ((sys S.length).chart K a) g from rfl,
      InvariantIdeals.fractionFieldIn_awayIn hg]
    intro x hx
    obtain ⟨p, hp, q, hq, -, e⟩ := hEt.2.1 ⟨x, hx⟩
    rw [show x = ((⟨x, hx⟩ : K) : E) from rfl, e]
    exact (InvariantIdeals.fractionFieldIn _).div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem _ hp) (InvariantIdeals.mem_fractionFieldIn_of_mem _ hq)
  obtain ⟨-, hXv, hπ, -, -, -, -, -, -, -⟩ := id hcov
  have hchX : ∀ Q' : Ideal ((sys S.length).chart K a), Q'.IsPrime → ∃ R ∈ X, LiesOverPoint K ((sys S.length).chart K a) Q' R :=
    exists_liesOver_base_of_isOpenIn_model (exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl) _ (fun Q' hQ' => hsys.2.1.1 a Q' hQ')
  have hP0 := exists_ne_zero_mem_idealOnChart_of_primes_liesOver K X π hXv hπ _ (exists_liesOver_awayE_of_forall_prime K _ g hchX)
  exact goodFnOfIsGood_of_hasFreeRankTangentSubmodule K hKE F X π _ hfgC hIC hKC hP0 hT

end Foliation.AllRanks.Global.Stages
