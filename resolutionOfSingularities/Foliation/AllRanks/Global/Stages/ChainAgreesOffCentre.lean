import Foliation.AllRanks.Global.Stages.UnitIdealBlowupPoints
import Foliation.AllRanks.Global.Stages.InitialChartsEtaleOffZ

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem zeroLocusLiesOverZ_of_stageStepConclusion {K : IntermediateField k E} {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n}
    {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K} {Yi : Model k K} {sys sys' : StageSystem K CS n}
    {v : List ℚ} {j : Subalgebra k E → Set E} {e N' : ℕ} {c : IdealSheaf k K}
    (hsys : sys.IsStageSystem K P F X π Yi) (hmax : sys.IsMaxValue K v) (hfin : ¬ IsFinishedValue n v)
    (hsd : StageStepConclusion K P F X π Yi sys v j e N' c sys') : ZeroLocusLiesOverZ K X π sys j := by
  intro a Q hQ hjQ hoff
  have hmem : ∀ m, (sys.datum a).π m ∈ sys.chart K a := fun m =>
    self_le_normE _ (Algebra.subset_adjoin (Set.mem_range_self m))
  let φ : (sys.datum a).M →+* sys.chart K a := (sys.datum a).π.codRestrict (sys.chart K a) hmem
  let q : Ideal (sys.datum a).M := Q.comap φ
  have hq : ∀ m, m ∈ q ↔ (sys.datum a).π m ∈ idealSet Q := by
    intro m
    constructor
    · intro h
      exact ⟨φ m, h, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      have hx' : x = φ m := Subtype.ext hxe
      show φ m ∈ Q
      rw [← hx']
      exact hx
  have hqp : q.IsPrime := by
    have := hQ
    exact Ideal.comap_isPrime φ Q
  have hker : RingHom.ker (sys.datum a).π ≤ q := by
    intro m hm
    rw [hq]
    rw [RingHom.mem_ker] at hm
    rw [hm]
    exact ⟨0, Q.zero_mem, by simp⟩
  have hF : IsFinishedValue n ((sys.datum a).Δ.invariantAt q) := hsys.2.2.2.2.2.2.1 a Q hQ hoff q hq
  have hle := hmax.2 a q hqp hker
  have hnlt : ¬ InvariantLexLt v ((sys.datum a).Δ.invariantAt q) := not_invariantLexLt_swap_of_invariantLexLe hle
  obtain ⟨w, N, -, -, -, hJs⟩ := hsd.2.1
  obtain ⟨Js, -, hT, hjeq⟩ := hJs a
  have htriv : FiltrationTrivialAt q Js :=
    (hT q hqp (fun h => hnlt h.2)).2 (fun h => hfin (by rw [← h.2]; exact hF))
  obtain ⟨f, hf, hfq⟩ := SetLike.not_le_iff_exists.mp (htriv (N : ℚ))
  have hfj : (sys.datum a).π f ∈ j (sys.chart K a) := by
    rw [hjeq]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  exact hfq ((hq f).2 (hjQ hfj))

theorem one_mem_coarseIdeal_of_pointOffZ_of_stageStepConclusion {K : IntermediateField k E} {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n}
    {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K} {Yi : Model k K} {sys sys' : StageSystem K CS n}
    {v : List ℚ} {j : Subalgebra k E → Set E} {e N' : ℕ} {c : IdealSheaf k K}
    (hsys : sys.IsStageSystem K P F X π Yi) (hmax : sys.IsMaxValue K v) (hfin : ¬ IsFinishedValue n v)
    (hsd : StageStepConclusion K P F X π Yi sys v j e N' c sys') : ∀ R ∈ Yi, PointOffZ K X π R → (1 : K) ∈ c R := by
  intro R hR hoff
  by_contra h1
  obtain ⟨a, Q, hQ, hlo, hjQ⟩ := (hsd.2.2.2.2.2.2.1 R hR).1 h1
  exact zeroLocusLiesOverZ_of_stageStepConclusion hsys hmax hfin hsd a Q hQ hjQ (primeOffZ_of_liesOverPoint K hlo hoff)

theorem pointOffZ_of_dominates_of_isOpenIn_model [Desingularization.PerfectBaseField k] {K : IntermediateField k E} {X π : _} {Yi : Model k K} (hXv : IsNormalVariety X)
    (hW : ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) {R R1 : Subalgebra k K} (hRloc : IsLocalSubalgebra R)
    (hR1 : R1 ∈ Yi) (hdom : Dominates R R1) (hoff : PointOffZ K X π R) : PointOffZ K X π R1 := by
  have hv := ChartProperties.normalVarietyProperties k
  obtain ⟨W, ⟨J, -, -, hWJ, -⟩, hYW⟩ := hW
  have hR1W : R1 ∈ normalizedBlowup X J := hWJ ▸ hYW.1 hR1
  obtain ⟨R₂, hR₂X, -, -, -, -, -, -, hdom₂⟩ := hR1W
  obtain ⟨R₀, hR₀X, hRR₀, h1⟩ := hoff
  have e : R₀ = R₂ := hv.dom_eq hXv hR₀X hR₂X hRloc hRR₀ ⟨hdom₂.1.trans hdom.1, hdom₂.2.trans hdom.2⟩
  subst e
  exact ⟨R₀, hR₀X, hdom₂, h1⟩

theorem mem_initialSpace_of_pointOffZ_of_isStageChain [Desingularization.PerfectBaseField k] {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K}
    {π : IdealSheaf k K} {V Y : Model k K} {CS : ChartSystem k E K} {Good : CoverGoodness k E}
    (hcov : IsCoveredPair K Good F X π V Y CS) {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {S : ResolutionSequence k E K}
    {sys : ℕ → StageSystem K CS n} (hch : IsStageChain K P F X π Y S sys) :
    ∀ i ≤ S.length, ∀ R ∈ S.coarseSpace i, PointOffZ K X π R → R ∈ S.coarseSpace 0 := by
  have hb : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hXv : IsNormalVariety X := hcov.2.1
  intro i
  induction i with
  | zero => intro _ R hR _; exact hR
  | succ i ih =>
    intro hi R hR hoff
    have hil : i < S.length := hi
    obtain ⟨-, -, hYs, v, hmax, hfinv, hsd⟩ := hch.2.2.2.2.2 i hil
    have hsys := hch.2.2.2.1 i hil.le
    have hWi := exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch i hil.le
    rw [hYs] at hR
    have hRloc : IsLocalSubalgebra R := by
      obtain ⟨_, _, _, _, _, _, _, hRA, _⟩ := hR
      exact (hb.spec_iff.1 hRA).1
    obtain ⟨W, hWm, hYW⟩ := hWi
    obtain ⟨J, -, -, hWJ, -⟩ := hWm
    have hR' : R ∈ S.coarseSpace i := mem_of_mem_nbl_of_one_mem_dominated hXv ⟨J, hWJ⟩ hYW hsd.2.2.2.1 hR (fun R1 hR1 hdom =>
      one_mem_coarseIdeal_of_pointOffZ_of_stageStepConclusion hsys hmax hfinv hsd R1 hR1
        (pointOffZ_of_dominates_of_isOpenIn_model hXv (exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch i hil.le) hRloc hR1 hdom hoff))
    exact ih hil.le R hR' hoff

end Foliation.AllRanks.Global.Stages
