import Foliation.AllRanks.Global.Stages.TangentFromStageAction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def FinalChartsHaveStageActionTangentFullOffCentre : Prop :=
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
            (∀ δ ∈ InvariantIdeals.foliationLogDerivations K F (awayE ((sys S.length).chart K a) g) (idealOnChart K X π (awayE ((sys S.length).chart K a) g)),
              ∀ f (hf : f ∈ awayE ((sys S.length).chart K a) g), f ∈ idealOnChart K X π (awayE ((sys S.length).chart K a) g) →
                ∃ N : ℕ, (⟨f, hf⟩ : awayE ((sys S.length).chart K a) g) ^ N • δ ∈ T₁) ∧
            HasStageActionOnTangent K F ((sys S.length).datum a) (awayE ((sys S.length).chart K a) g) T₁

theorem finalChartsHaveFreeTangentLocally_of_stageActionTangentFullOffCentre (hG : FinalChartsHaveStageActionTangentFullOffCentre (k := k) (E := E)) : FinalChartsHaveFreeTangentLocally (k := k) (E := E) := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hfin a Q hQ
  haveI : IsAlgClosed k := hk
  haveI : CharZero k := hk0
  obtain ⟨g, hg, hgQ, T₁, hle, hfree, hfinT, hrk, hoff, hGD⟩ := hG hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch hfin a Q hQ
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hEt := CoarseIdeal.isEtaleChart_constructedChart K hk hcov hP hsys a
  obtain ⟨-, -, -, -, -, -, -, -, -, hpg⟩ := hsys
  refine ⟨g, hg, hgQ, T₁, hle, hfree, hfinT, hrk, hoff, ?_⟩
  refine lmu_subset_derivationSpan_derivationExtensions_of_hasStageActionOnTangent K hKE F X π ((sys S.length).datum a) ((sys S.length).chart K a) (fun b hb => ?_) hEt.2.1 hg (hpg a) T₁ hGD
  exact (Algebra.mem_inf.1 hb).2

theorem derivation_mem_tangent_of_lift_of_hasStageActionOnTangent [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n)
    (hR : ∀ f ∈ D.Δ.ideal, D.π f = 0) (hKD : K ≤ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range D.π)))
    (C : Subalgebra k E) (T₁ : Submodule C (Derivation k C C)) (hG : HasStageActionOnTangent K F D C T₁)
    (θ : Derivation k E E) (hθF : θ ∈ Statement.RationalCharts.extendedFoliation K F) (Th : Fin D.Δ.rank → D.M)
    (hTh : ∀ m, D.π (D.Δ.action Th m) = θ (D.π m)) (hThR : ∀ f ∈ D.Δ.ideal, D.Δ.action Th f ∈ D.Δ.ideal) :
    θ ∈ InvariantIdeals.derivationExtensions K F C T₁ := by
  classical
  obtain ⟨x, Y, η, t, u, K₀, hxR, -, -, -, hu0, hui, hπC, hdec, ht, htT⟩ := hG
  obtain ⟨N, d, hd⟩ := hdec Th
  have hdl := map_act_eq_sum_of_decomposition K F D x Y η t u K₀ hu0 ht Th N d hd
  let e : Fin (Module.finrank K F) → E := fun j => D.π (d j) * (D.π u)⁻¹ ^ (N + K₀)
  have heC : ∀ j, e j ∈ C := fun j => C.mul_mem (hπC _) (C.pow_mem hui _)
  have hagree : ∀ m, θ (D.π m) = (∑ j, e j • t j) (D.π m) := by
    intro m
    rw [← hTh m, hdl m, InvariantIdeals.derivation_finsetSum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hR _ (hThR _ (hxR i)), zero_mul]), zero_add]
  have hθeq : θ = ∑ j, e j • t j :=
    InvariantIdeals.derivation_eq_of_eq_on_generators K hK (Algebra.adjoin k (Set.range D.π)) hKD D.π rfl θ _ hagree
  have hδ := fun j => (htT j).2
  choose δ hδT hδt using hδ
  refine ⟨hθF, ∑ j, (⟨e j, heC j⟩ : C) • δ j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hδT j), ?_⟩
  intro c
  rw [hθeq, InvariantIdeals.derivation_finsetSum_apply, InvariantIdeals.derivation_finsetSum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hδt j c]

end Foliation.AllRanks.Global.Stages
