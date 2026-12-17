import Foliation.AllRanks.Global.Stages.TangentOverCentre

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def BaseTangentLocalCombinationOffCentre : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K goodFnOfIsGood F X π V Y CS →
    ∀ c, ∀ θ ∈ foliationLogTangent K F X π (CS.chart c), ∀ Q : Ideal (CS.chart c), Q.IsPrime → Q.height = 1 →
      (∃ f, ∃ hf : f ∈ CS.chart c, f ∈ idealOnChart K X π (CS.chart c) ∧ (⟨f, hf⟩ : CS.chart c) ∉ Q) →
      θ ∈ InvariantIdeals.derivationSpan (locE (CS.chart c) Q : Set E) (InvariantIdeals.foliationLogDerivationExtensions K F (CS.admissibleCover c) (idealOnChart K X π (CS.admissibleCover c)))

def PulledBackIdealNonzeroOnBaseCharts : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K goodFnOfIsGood F X π V Y CS → ∀ c, ∃ f ∈ idealOnChart K X π (CS.chart c), f ≠ 0

def TangentCombinationOfBasisAllPairs : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K goodFnOfIsGood F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
      TangentOnChartCombinationOfBasis K F X π P

theorem mem_of_isIntegral_of_isNormalDomE {C : Subalgebra k E} (h : IsNormalDomE C) : ∀ x ∈ InvariantIdeals.fractionFieldIn C, IsIntegral C x → x ∈ C := by
  intro x hx hint
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn x hx
  exact h.2 _ ⟨a, ha, b, hb, hb0, rfl⟩ hint

theorem tangentCombinationOfBasisAllPairs_of_local_of_nonzero (hOff : BaseTangentLocalCombinationOffCentre (k := k) (E := E)) (hNe : PulledBackIdealNonzeroOnBaseCharts (k := k) (E := E)) :
    TangentCombinationOfBasisAllPairs (k := k) (E := E) := by
  classical
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP c θ hθ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  haveI : IsAlgClosed E := hE
  obtain ⟨-, -, -, -, -, -, -, -, hcs, -⟩ := id hcov
  obtain ⟨hbase, -, hadm, hgood, -, hAB, hnB, -⟩ := hcs c
  set A := CS.admissibleCover c with hAdef
  set B := CS.chart c with hBdef
  have hnA : IsNormalDomE A := hadm.2.1
  have hKA : K ≤ InvariantIdeals.fractionFieldIn A := le_fracE_of_toE_chart_le K (CS.base c) hbase A hadm.1
  have hPA : idealOnChart K X π A ⊆ A := fun x hx => hx.1
  have hPB : idealOnChart K X π B ⊆ B := fun x hx => hx.1
  obtain ⟨ξ, hξT, hind, hcomb, hFEc, hgen⟩ :=
    exists_foliationLogDerivationExtensions_basis K hKE F A (idealOnChart K X π A) hnA.1 (mem_of_isIntegral_of_isNormalDomE hnA) hKA hPA hgood.1
  obtain ⟨hθF, hθB, hθP⟩ := hθ
  obtain ⟨cc, hcc⟩ := hFEc θ hθF
  have hθT : θ ∈ InvariantIdeals.foliationLogDerivationExtensions K F B (idealOnChart K X π B) := by
    refine (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F B _ θ).2 ⟨hθF, hθB, fun x _ hx => ?_⟩
    rw [mem_spanIn_idealOnChart_iff] at hx ⊢
    exact hθP x hx
  have hcB : ∀ j, cc j ∈ B := by
    refine coeff_mem_of_forall_height_one K hKE F A B (idealOnChart K X π A) hAB hnB.1 (mem_of_isIntegral_of_isNormalDomE hnB) hKA ξ hind hcomb hgen θ hθF
      hθB cc hcc ?_
    intro Q hQ hQh ν hνd hνO
    by_cases hZ : ∀ f (hf : f ∈ B), f ∈ idealOnChart K X π B → (⟨f, hf⟩ : B) ∈ Q
    · exact foliationLogDerivationExtensions_mem_derivationSpan_localizationAt_of_prime_over_centre K hKE F A B (idealOnChart K X π A) (idealOnChart K X π B) hAB hnA.1 (mem_of_isIntegral_of_isNormalDomE hnA) hKA hPA hgood.2
        hnB.1 hPB (hNe hk hk0 hE K hKE F X π V Y CS hcov c) (idealOnChart_subset_of_le' K X π hAB) Q hQ hZ ν hνd hνO θ hθT
    · simp only [not_forall] at hZ
      obtain ⟨f, hf, hfP, hfQ⟩ := hZ
      exact hOff hk hk0 hE K hKE F X π V Y CS hcov c θ ⟨hθF, hθB, hθP⟩ Q hQ hQh ⟨f, hf, hfP, hfQ⟩

  obtain ⟨-, -, -, θa, hθaTB, hδθ, hgenA⟩ := hP c
  have hξTB : ∀ j, ξ j ∈ foliationLogTangent K F X π A := by
    intro j
    obtain ⟨hF', hC', hP'⟩ := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F A _ (ξ j)).1 (hξT j)
    refine ⟨hF', hC', fun f hf => ?_⟩
    have := hP' f hf.1 ((mem_spanIn_idealOnChart_iff K X π A f).2 hf)
    exact (mem_spanIn_idealOnChart_iff K X π A _).1 this
  have hfj := fun j => hgenA (ξ j) (hξTB j)
  choose fj hfj using hfj
  refine ⟨fun a => ⟨∑ j, cc j * (fj j a : E), sum_mem fun j _ => B.mul_mem (hcB j) (hAB (fj j a).2)⟩, ?_⟩
  intro x
  have hx : ∀ j, ξ j (x : E) = ∑ a, (fj j a : E) * θa a x := fun j => hfj j x x.2
  calc θ (x : E) = ∑ j, cc j * ξ j x := by
        rw [hcc, InvariantIdeals.derivation_finsetSum_apply]; simp only [Derivation.smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ a, cc j * ((fj j a : E) * θa a x) := by simp only [hx, Finset.mul_sum]
    _ = ∑ a, ∑ j, cc j * ((fj j a : E) * θa a x) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        show _ = (∑ j, cc j * (fj j a : E)) * _
        rw [hδθ a x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring

end Foliation.AllRanks.Global.Stages
