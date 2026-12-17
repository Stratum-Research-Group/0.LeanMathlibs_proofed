import Foliation.AllRanks.Global.Stages.PrimesOverVarietyCharts

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem awayE_le_locE {B : Subalgebra k E} {Q : Ideal B} {g : E} (hgB : g ∈ B) (hgQ : (⟨g, hgB⟩ : B) ∉ Q) :
    awayE B g ≤ locE B Q := by
  show Algebra.adjoin k _ ≤ localizationAt B Q
  apply Algebra.adjoin_le
  rintro x (hx | hx)
  · exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q hx
  · rw [Set.mem_singleton_iff.1 hx]
    exact Algebra.subset_adjoin (Or.inr ⟨⟨g, hgB⟩, hgQ, rfl⟩)

theorem inv_mem_locE_of_not_mem {B : Subalgebra k E} {Q : Ideal B} {g : E} (hgB : g ∈ B) (hgQ : (⟨g, hgB⟩ : B) ∉ Q) :
    g⁻¹ ∈ locE B Q :=
  awayE_le_locE hgB hgQ (Algebra.subset_adjoin (Or.inr rfl))

theorem derivation_mem_awayE_of_preserves (B : Subalgebra k E) {g : E} (hgB : g ∈ B) (θ : Derivation k E E) (hθ : ∀ b ∈ B, θ b ∈ B) :
    ∀ x ∈ awayE B g, θ x ∈ awayE B g := by
  apply derivation_mem_adjoin_of_stable
  rintro t (ht | ht)
  · exact Algebra.subset_adjoin (Or.inl (hθ t ht))
  · rw [Set.mem_singleton_iff.1 ht, Derivation.leibniz_inv, smul_eq_mul]
    have hgi : g⁻¹ ∈ awayE B g := Algebra.subset_adjoin (Or.inr rfl)
    have hg : θ g ∈ awayE B g := Algebra.subset_adjoin (Or.inl (hθ g hgB))
    exact (awayE B g).mul_mem ((awayE B g).neg_mem ((awayE B g).pow_mem hgi 2)) hg

theorem baseTangentLocalCombinationOffCentre : BaseTangentLocalCombinationOffCentre (k := k) (E := E) := by
  classical
  intro hk hk0 hE K hKE F X π V Y CS hcov c θ hθ Q hQ _ hfQ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨-, hXv, hπ, hVm, -, -, -, -, hcs, -⟩ := id hcov
  obtain ⟨hbase, hbV, hadm, -, -, hAB, -, hetB⟩ := hcs c
  obtain ⟨f, hf, hfP, hfQ'⟩ := hfQ
  obtain ⟨R, hRX, hlo, h1⟩ := exists_liesOver_offCentre_of_mem_idealOnChart_not_mem K X π hXv hπ (CS.chart c) Q hQ f hf hfP hfQ'
  obtain ⟨-, g, hgB, hgQ, hEt⟩ := hetB Q hQ ⟨R, hRX, hlo, h1⟩
  have hgQ' : (⟨g, hgB⟩ : CS.chart c) ∉ Q := fun h => hgQ ⟨_, h, rfl⟩

  have hq : (Q.comap (Subalgebra.inclusion hAB)).IsPrime := Ideal.IsPrime.comap _
  have hAX := exists_liesOver_of_toE_chart_le K X π V (CS.base c) hbV hVm (CS.admissibleCover c) hadm.1
  obtain ⟨R', hR'X, hlo'⟩ := hAX _ hq
  have hlo'B : LiesOverPoint K (CS.chart c) Q R' := by
    have hdom := dominates_locE_comap hAB Q hQ
    exact ⟨hlo'.1.trans hdom.1, hlo'.2.trans hdom.2⟩
  have hRR : R' = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ hR'X hRX hlo'B hlo
  have hqc := idealStalkE_subset_spanIn_locE_idealOnChart K X X hXv subset_rfl (exists_chart_spec_subset_of_isVariety K hXv) π hπ (CS.admissibleCover c) hAX _ hq R' hR'X hlo'
  have h1' : (1 : K) ∈ π R' := by rw [hRR]; exact h1
  have h1E : (1 : E) ∈ spanIn (locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB))) (idealOnChart K X π (CS.admissibleCover c)) :=
    hqc ⟨1, h1', by simp⟩

  have hp : ∃ p ∈ idealOnChart K X π (CS.admissibleCover c), ∃ hpA : p ∈ CS.admissibleCover c,
      (⟨p, hpA⟩ : CS.admissibleCover c) ∉ Q.comap (Subalgebra.inclusion hAB) := by
    by_contra hno0
    have hno : ∀ p ∈ idealOnChart K X π (CS.admissibleCover c), ∀ hpA : p ∈ CS.admissibleCover c,
        (⟨p, hpA⟩ : CS.admissibleCover c) ∈ Q.comap (Subalgebra.inclusion hAB) :=
      fun p hp hpA => by by_contra h; exact hno0 ⟨p, hp, hpA, h⟩
    have hLA : IsLocalSubalgebra (locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB))) := Localizations.isLocalSubalgebra_localizationAt hq
    have hsub : idealOnChart K X π (CS.admissibleCover c) ⊆ nonUnits (locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB))) :=
      fun p hp => IntegralClosureProperties.mem_nonUnits_localization_of_mem hq (hno p hp hp.1)
    have hspan : spanIn (locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB))) (idealOnChart K X π (CS.admissibleCover c)) ⊆
        nonUnits (locE (CS.admissibleCover c) (Q.comap (Subalgebra.inclusion hAB))) := by
      rw [← hBase.nonU_add hLA]; exact Submodule.span_mono hsub
    exact (hspan h1E).2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  obtain ⟨p, hpP, hpA, hpq⟩ := hp
  have hpQ : (⟨p, hAB hpA⟩ : CS.chart c) ∉ Q := hpq
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hpq (Q.comap (Subalgebra.inclusion hAB)).zero_mem

  have hθC' : θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F (awayE (CS.chart c) g) ∅ := by
    refine (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F _ ∅ θ).2 ⟨hθ.1, derivation_mem_awayE_of_preserves (CS.chart c) hgB θ hθ.2.1, fun x _ hx => ?_⟩
    have hx' : x ∈ Submodule.span (awayE (CS.chart c) g) (∅ : Set E) := hx
    rw [Submodule.span_empty, Submodule.mem_bot] at hx'
    rw [hx', map_zero]; exact (Submodule.span (awayE (CS.chart c) g) (∅ : Set E)).zero_mem
  have hEtO : InvariantIdeals.IsEtaleOver (CS.admissibleCover c) (awayE (CS.chart c) g) := by
    obtain ⟨h, he⟩ := hEt; exact ⟨h, he⟩
  have hKA := le_fracE_of_toE_chart_le K (CS.base c) hbase (CS.admissibleCover c) hadm.1
  have h10 := (InvariantIdeals.logDerivationsEtaleBaseChange k E K hKE F (CS.admissibleCover c) (awayE (CS.chart c) g) ∅ hadm.2.1.1 hKA
    (Set.empty_subset _) hEtO).1
  rw [h10] at hθC'
  obtain ⟨m, o, t, ho, ht, hθeq⟩ := hθC'
  have hpt : ∀ i, p • t i ∈ InvariantIdeals.foliationLogDerivationExtensions K F (CS.admissibleCover c) (idealOnChart K X π (CS.admissibleCover c)) := by
    intro i
    obtain ⟨hF', hC', -⟩ := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F (CS.admissibleCover c) ∅ (t i)).1 (ht i)
    refine (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F _ _ _).2 ⟨Submodule.smul_mem _ _ hF', fun x hx => ?_, fun x hx _ => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul]; exact (CS.admissibleCover c).mul_mem hpA (hC' x hx)
    · rw [Derivation.smul_apply, smul_eq_mul, mem_spanIn_idealOnChart_iff]
      have h2 := (idealOnSubmodule K X π (CS.admissibleCover c)).smul_mem (⟨t i x, hC' x hx⟩ : CS.admissibleCover c) hpP
      rw [Subalgebra.smul_def] at h2
      rw [mul_comm]; exact h2
  refine ⟨m, fun i => o i * p⁻¹, fun i => p • t i, fun i => ?_, hpt, ?_⟩
  · exact (locE (CS.chart c) Q).mul_mem (awayE_le_locE hgB hgQ' (ho i)) (inv_mem_locE_of_not_mem (hAB hpA) hpQ)
  · rw [hθeq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hp0, mul_one]

theorem pulledBackIdealNonzeroOnBaseCharts : PulledBackIdealNonzeroOnBaseCharts (k := k) (E := E) := by
  classical
  intro hk hk0 hE K hKE F X π V Y CS hcov c
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  obtain ⟨-, hXv, hπ, hVm, -, -, -, -, hcs, -⟩ := id hcov
  obtain ⟨-, hbV, hadm, -, -, hAB, -, -⟩ := hcs c
  have hBX := exists_liesOver_of_toE_chart_le K X π V (CS.base c) hbV hVm (CS.chart c) (hadm.1.trans hAB)
  have hQ0 : (⊥ : Ideal (CS.chart c)).IsPrime := Ideal.isPrime_bot
  obtain ⟨R, hRX, hlo⟩ := hBX ⊥ hQ0
  obtain ⟨A0, hA0, hRA0, hA0X⟩ := exists_chart_spec_subset_of_isVariety K hXv R hRX
  obtain ⟨S, -, -, ⟨s, hsS, hs0⟩, hS⟩ := hπ A0 hA0 hA0X
  have hqc := idealStalkE_subset_spanIn_locE_idealOnChart K X X hXv subset_rfl (exists_chart_spec_subset_of_isVariety K hXv) π hπ (CS.chart c) hBX ⊥ hQ0 R hRX hlo
  have hsR : s ∈ π R := by rw [hS R hRA0]; exact Submodule.subset_span hsS
  have hsE := hqc ⟨s, hsR, rfl⟩
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hle : Submodule.span (locE (CS.chart c) ⊥) (idealOnChart K X π (CS.chart c)) ≤ ⊥ :=
    Submodule.span_le.2 (fun y hy => by
      show y ∈ ((⊥ : Submodule (locE (CS.chart c) ⊥) E) : Set E)
      rw [Submodule.bot_coe, Set.mem_singleton_iff]; exact hno y hy)
  have h0 : ((s : K) : E) = 0 := by
    have := hle hsE
    rwa [Submodule.mem_bot] at this
  exact hs0 (by exact_mod_cast h0)

theorem tangentCombinationOfBasisAllPairs : TangentCombinationOfBasisAllPairs (k := k) (E := E) := tangentCombinationOfBasisAllPairs_of_local_of_nonzero baseTangentLocalCombinationOffCentre pulledBackIdealNonzeroOnBaseCharts

theorem hasDerivationLift_initialStageSystem_of_goodFnOfIsGood (hk : IsAlgClosed k) (hk0 : CharZero k) (hE : IsAlgClosed E) (K : IntermediateField k E)
    (hKE : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (V Y : Model k K) (CS : ChartSystem k E K) (hcov : IsCoveredPair K goodFnOfIsGood F X π V Y CS)
    {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (hP : P.IsPresentation K F X π) :
    HasDerivationLift K F X π (initialStageSystem K P) :=
  hasDerivationLift_initialStageSystem K F X π P hP (tangentCombinationOfBasisAllPairs hk hk0 hE K hKE F X π V Y CS hcov P hP)

end Foliation.AllRanks.Global.Stages
