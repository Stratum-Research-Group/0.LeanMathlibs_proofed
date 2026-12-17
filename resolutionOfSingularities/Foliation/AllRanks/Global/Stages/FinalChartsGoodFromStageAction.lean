import Foliation.AllRanks.Global.Stages.StageActionTangentOffCentre

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def FinalChartsHaveStageActionTangent : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K goodFnOfIsGood F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys → (sys S.length).AllFinished K →
      ∀ a (Q : Ideal ((sys S.length).chart K a)), Q.IsPrime →
        ∃ g ∈ (sys S.length).chart K a, g ∉ idealSet Q ∧
          ∃ T₁ : Submodule (awayE ((sys S.length).chart K a) g)
              (Derivation k (awayE ((sys S.length).chart K a) g) (awayE ((sys S.length).chart K a) g)),
            T₁ ≤ InvariantIdeals.foliationLogDerivations K F (awayE ((sys S.length).chart K a) g) (idealOnChart K X π (awayE ((sys S.length).chart K a) g)) ∧
            Module.Free (awayE ((sys S.length).chart K a) g) T₁ ∧ Module.Finite (awayE ((sys S.length).chart K a) g) T₁ ∧
            Module.finrank (awayE ((sys S.length).chart K a) g) T₁ = Module.finrank K F ∧
            HasStageActionOnTangent K F ((sys S.length).datum a) (awayE ((sys S.length).chart K a) g) T₁

def ConstructedChartsEtaleOverBaseOffCentre : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K goodFnOfIsGood F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      ∀ a, ∀ g ∈ (sys S.length).chart K a, g ≠ 0 → ∀ Q' : Ideal (awayE ((sys S.length).chart K a) g), Q'.IsPrime →
        PrimeOffZ K X π (awayE ((sys S.length).chart K a) g) Q' →
        ∃ h ∈ awayE ((sys S.length).chart K a) g, h ∉ idealSet Q' ∧
          IsEtaleOver (CS.chart ((sys S.length).pair a)) (awayE (awayE ((sys S.length).chart K a) g) h)

theorem pairBaseChart_le_chart {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} (hP : P.IsPresentation K F X π) {Yi : Model k K}
    {sys : StageSystem K CS n} (hsys : sys.IsStageSystem K P F X π Yi) (a : sys.ι) :
    CS.chart (sys.pair a) ≤ sys.chart K a := by
  letI := algebraOfLe (P.base_le (sys.pair a))
  obtain ⟨-, -, -, -, -, hcomp, -⟩ := hsys.1 a
  have hpi : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a)),
      (sys.datum a).π ((sys.datum a).σ0 f) = ((MvPolynomial.aeval (P.generators (sys.pair a)) f : CS.chart (sys.pair a)) : E) :=
    fun f => congrArg (fun φ => φ f) hcomp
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

theorem finalChartsHaveStageActionTangentFullOffCentre_of_etale (hG0 : FinalChartsHaveStageActionTangent (k := k) (E := E)) (hCE : ConstructedChartsEtaleOverBaseOffCentre (k := k) (E := E)) : FinalChartsHaveStageActionTangentFullOffCentre (k := k) (E := E) := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hfin a Q hQ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  obtain ⟨g, hg, hgQ, T₁, hle, hfree, hfinT, hrk, hGD⟩ := hG0 hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch hfin a Q hQ
  refine ⟨g, hg, hgQ, T₁, hle, hfree, hfinT, hrk, ?_, hGD⟩
  have hg0 : g ≠ 0 := by rintro rfl; exact hgQ ⟨0, Q.zero_mem, rfl⟩
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hEt := CoarseIdeal.isEtaleChart_constructedChart K hk hcov hP hsys a
  obtain ⟨-, hXv, hπ, hVm, -, -, -, -, hcs, -⟩ := id hcov
  obtain ⟨hbase, hbV, hadm, -, -, hAB, hnB, -⟩ := hcs ((sys S.length).pair a)
  have hchC : (sys S.length).chart K a ≤ awayE ((sys S.length).chart K a) g := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hBC := (pairBaseChart_le_chart hP hsys a).trans hchC
  have hKA := le_fracE_of_toE_chart_le K _ hbase _ hadm.1
  have hKB : K ≤ InvariantIdeals.fractionFieldIn (CS.chart ((sys S.length).pair a)) := hKA.trans (InvariantIdeals.fractionFieldIn_le_of_le hAB)
  have hBX := exists_liesOver_of_toE_chart_le K X π V _ hbV hVm (CS.chart ((sys S.length).pair a)) (hadm.1.trans hAB)

  obtain ⟨-, -, -, -, -, -, -, -, hpin, -⟩ := hsys
  obtain ⟨-, -, -, -, -, -, hRker, -⟩ := (hch.2.2.2.1 S.length le_rfl).1 a
  have hR : ∀ f ∈ ((sys S.length).datum a).Δ.ideal, ((sys S.length).datum a).π f = 0 := fun f hf => hRker hf
  have hKD : K ≤ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range ((sys S.length).datum a).π)) := by
    intro z hz
    obtain ⟨p, hp, q, hq, -, e⟩ := hEt.2.1 ⟨z, hz⟩
    rw [show z = ((⟨z, hz⟩ : K) : E) from rfl, e]
    exact (InvariantIdeals.fractionFieldIn _).div_mem (Algebra.mem_inf.1 hp).2 (Algebra.mem_inf.1 hq).2
  have hTB : ∀ θ ∈ foliationLogTangent K F X π (CS.chart ((sys S.length).pair a)),
      θ ∈ InvariantIdeals.derivationExtensions K F (awayE ((sys S.length).chart K a) g) T₁ := by
    intro θ hθ
    obtain ⟨Th, hTh, hThR⟩ := hpin a θ hθ
    exact derivation_mem_tangent_of_lift_of_hasStageActionOnTangent K hKE F ((sys S.length).datum a) hR hKD _ T₁ hGD θ hθ.1 Th hTh hThR
  exact exists_pow_smul_mem_tangent_of_etale_offZ K hKE F X π hXv hπ (CS.chart ((sys S.length).pair a)) _ hBC hnB.1 hKB hBX T₁ hTB
    (fun Q' hQ' hoff => hCE hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch a g hg hg0 Q' hQ' hoff)

theorem finalChartsGoodNearPrimes_of_stageActionTangent_of_chartsEtale (hG0 : FinalChartsHaveStageActionTangent (k := k) (E := E)) (hCE : ConstructedChartsEtaleOverBaseOffCentre (k := k) (E := E)) :
    FinalChartsGoodNearPrimes (k := k) (E := E) goodFnOfIsGood :=
  finalChartsGoodNearPrimes_of_finalChartsHaveFreeTangentLocally (finalChartsHaveFreeTangentLocally_of_stageActionTangentFullOffCentre (finalChartsHaveStageActionTangentFullOffCentre_of_etale hG0 hCE))

end Foliation.AllRanks.Global.Stages
