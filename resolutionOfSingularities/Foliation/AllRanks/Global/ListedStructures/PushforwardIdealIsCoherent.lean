import Foliation.AllRanks.Global.ListedStructures.BlowupIdealChoice
import Foliation.Compat.SlicingLemmas.MulInvIdealOfCutOutByBoundary
import Foliation.Compat.Algebra.ProperBirational

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section alg
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_comm_idl (I J : IdealSheaf k K) : mulIdeal I J = mulIdeal J I := by
  funext R
  unfold mulIdeal
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, mul_comm a b⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, mul_comm a b⟩

theorem icl_spanIn (R : Subalgebra k K) (I : Set K) : Desingularization.LogRegularModels.integralClosureIdeal R (spanIn R I) = Desingularization.LogRegularModels.integralClosureIdeal R I := by
  unfold Desingularization.LogRegularModels.integralClosureIdeal spanIn; rw [Submodule.span_eq]

theorem mulIdeal_powIdeal_subset {I J : IdealSheaf k K} {R : Subalgebra k K} (hI : I R ⊆ (R : Set K)) (n : ℕ) :
    mulIdeal I (powIdeal J n) R ⊆ powIdeal J n R := by
  unfold mulIdeal spanIn
  intro x hx
  refine (Submodule.span_le (p := (Submodule.span R (J R)) ^ n)).2 ?_ hx
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have e : (⟨a, hI ha⟩ : R) • b = a * b := by rw [Subalgebra.smul_def, smul_eq_mul]
  rw [SetLike.mem_coe, ← e]
  exact Submodule.smul_mem _ _ hb

end alg

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isOpenIn_self {V : Model k K} (hV : IsNormalVariety V) : IsOpenSubspace V V :=
  ⟨subset_rfl, fun _ hR => (ChartProperties.normalVarietyProperties k).pt hV hR⟩

end res

section pl
variable {k E : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field E] [Algebra k E] {K : IntermediateField k E}

theorem isCoherentIdeal_of_isCartierOn_effective {V : Model k K} {D : IdealSheaf k K} (hD : IsCartierOn V D)
    (he : ∀ R ∈ V, D R ⊆ (R : Set K)) : IsCoherentIdeal V D := by
  apply (ChartProperties.idealSheafAxioms k).loc
  intro R hR
  obtain ⟨A, hA, hRA, hAV, h, h0, hDh⟩ := hD R hR
  refine ⟨A, {h}, hA, hRA, ⟨?_, hDh⟩, h, rfl, h0⟩
  rw [Set.singleton_subset_iff, SetLike.mem_coe, (ChartProperties.subalgebraSpectrumProperties k).mem_local]
  intro R' hR'
  have : h ∈ D R' := by
    rw [hDh R' hR']; show h ∈ (Submodule.span R' {h} : Set K); exact Submodule.subset_span (Set.mem_singleton h)
  exact he R' (hAV hR') this

end pl

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem pushforwardIdealsExist_of_secondStagePiecesListed (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) : PushforwardIdealsExist K F X π RC := by
  intro hS ff G c hcI hcC hYY
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ' : IsCoherentIdeal ff.model ff.β := hβ k E K F X π hS ff
  obtain ⟨-, hW₁, hO₁, -, -⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS G.first
  rcases G.first.upperRegion.eq_empty_or_nonempty with hE | hNe
  · refine ⟨0, fun d _ => ?_⟩
    intro l
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA hAY
      exact absurd (hAY ((ChartProperties.subalgebraSpectrumProperties k).top hA.2.1)) (by rw [hE]; exact Set.notMem_empty _)
    · intro R hR; exact absurd hR (by rw [hE]; exact Set.notMem_empty _)
    · intro R hR
      rw [hYY] at hR
      obtain ⟨R₀, hR₀, -⟩ := hR
      exact absurd hR₀ (by rw [hE]; exact Set.notMem_empty _)
    · intro R hR; exact absurd hR (by rw [hE]; exact Set.notMem_empty _)
  have hY₁v : IsNormalVariety G.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ oY hNe
  have hOY : LiesOver G.first.upperRegion ff.model := fun R hR => hO₁ R (oY.1 hR)
  have hvarYY := (ChartProperties.normalizedBlowupChartDescription k).var hY₁v hcI
  have hYYv : IsNormalVariety G.upperPreimageAboveFive := hYY ▸ hvarYY.1
  have hMod : IsProperBirational G.upperPreimageAboveFive G.first.upperRegion := hYY ▸ hvarYY.2.1
  have hOYY : LiesOver G.upperPreimageAboveFive G.first.upperRegion := hMod.1
  have hE11 := (h11 hS ff G).2.2.2.2
  have hLP1 : IsListedPiece ff G.upperPreimageAboveFive G.upperPreimageList := hE11.2.2.1
  have hEf1 : DivisorList.IsEffective G.upperPreimageAboveFive G.upperPreimageList := hE11.2.2.2.1
  have hΘI : ∀ l, IsCoherentIdeal G.upperPreimageAboveFive (upperListIdeal G l) := fun l =>
    isCoherentIdeal_of_isCartierOn_effective (hLP1.1.2 l).1 (fun R hR => hEf1 l R hR)
  have hΘI' : ∀ l, IsCoherentIdeal (normalizedBlowup G.first.upperRegion c) (upperListIdeal G l) := fun l => hYY ▸ hΘI l
  have hBC := fun l => (ChartProperties.normalizedBlowupComp k) hY₁v hcI (hΘI' l)
  choose d₀ hd₀ using hBC
  refine ⟨∑ l, d₀ l, fun d hd => ?_⟩
  intro l
  have hdl : d₀ l ≤ d :=
    le_trans (Finset.single_le_sum (f := d₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)) hd
  obtain ⟨hpull, -⟩ := hd₀ l d hdl
  have hPc := (ChartProperties.idealSheafAxioms k).pull_idl hY₁v (isOpenIn_self hYYv) hOYY hcI
  have hPI : IsCoherentIdeal G.upperPreimageAboveFive (powIdeal (pullback G.first.upperRegion c) d) := ((ChartProperties.idealSheafAxioms k).ops hPc.1 hPc.1).2.2.1 d
  have hMI : IsCoherentIdeal G.upperPreimageAboveFive (mulIdeal (upperListIdeal G l) (powIdeal (pullback G.first.upperRegion c) d)) := ((ChartProperties.idealSheafAxioms k).ops (hΘI l) hPI).1
  have hcg := (ChartProperties.closureExtensionProperties k) hY₁v hYYv hMI
  have hπY₁ : IsCoherentIdeal G.first.upperRegion (pullback ff.model ff.β) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hY₁v) hOY hβ').1
  have hπ'' : IsCoherentIdeal G.upperPreimageAboveFive (pullback G.first.upperRegion (pullback ff.model ff.β)) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl hY₁v (isOpenIn_self hYYv) hOYY hπY₁).1
  have cosΘ : IsCosupportedIn G.upperPreimageAboveFive (upperListIdeal G l) (pullback G.first.upperRegion (pullback ff.model ff.β)) := by
    refine Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) hYYv (hΘI l) hπ'' ?_
    intro R hR h1
    rw [(ChartProperties.idealSheafAxioms k).pull_pull hW hY₁v hOY (Seeing.isLocalSubalgebra_of_mem_isVariety hYYv hR) (hOYY R hR)] at h1
    have hz : IsDivisorZeroAt (G.upperPreimageList.divisor l) R := (hLP1.1.2 l).2.1 R hR (not_not.2 h1)
    show (1 : K) ∈ G.upperPreimageList.divisor l R
    rw [hz]; show (1 : K) ∈ (Submodule.span R {(1 : K)} : Set K)
    exact Submodule.subset_span (Set.mem_singleton 1)
  have cosC : IsCosupportedIn G.upperPreimageAboveFive (pullback G.first.upperRegion c) (pullback G.first.upperRegion (pullback ff.model ff.β)) := hPc.2.1 _ hcC
  have cosP := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hYYv) hPc.1 hPc.1 cosC).2.2.2.1 d
  have cosM := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hYYv) (hΘI l) hPI cosΘ).1 cosP
  refine ⟨hcg.1, hcg.2.2.1 _ hπY₁ cosM, ?_, ?_⟩
  · intro R hR
    show pullback G.first.upperRegion (extendByClosure G.upperPreimageAboveFive (mulIdeal (upperListIdeal G l) (powIdeal (pullback G.first.upperRegion c) d))) R = _
    rw [hYY] at hR ⊢
    rw [mulIdeal_comm_idl (upperListIdeal G l)]
    exact hpull R hR
  · intro R hR f hf
    rw [(ChartProperties.normalizedBlowupProperties k).icl_test hY₁v hMod (fun R' hR' => Seeing.isLocalSubalgebra_of_mem_isVariety hYYv hR') hR]
    intro R' hR' hd
    have hfM : f ∈ mulIdeal (upperListIdeal G l) (powIdeal (pullback G.first.upperRegion c) d) R' := hf.2 R' hR' hd.1
    have h2 := mulIdeal_powIdeal_subset (J := pullback G.first.upperRegion c) (fun x hx => hEf1 l R' hR' hx) d hfM
    rw [GluingBlowupData.powIdeal_pull_eq_spanIn hY₁v c hR (Seeing.isLocalSubalgebra_of_mem_isVariety hYYv hR') hd d] at h2
    rw [← icl_spanIn]
    exact NormalizedBlowupProperties.subset_integralClosure (ChartProperties.integralClosureAxioms k) h2

end Foliation.AllRanks.Global.ListedStructures
