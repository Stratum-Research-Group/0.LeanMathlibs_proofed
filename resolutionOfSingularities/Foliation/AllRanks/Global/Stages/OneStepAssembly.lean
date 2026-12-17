import Foliation.AllRanks.Global.Stages.StageSystemAssembly
import Foliation.AllRanks.Global.Stages.NormalizationInside

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

section Glue

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def HasChartInputCover (v : List ℚ) (w N : ℕ) : Prop :=
  ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M), Δ.IsLieDatum →
    ∀ q : Ideal M, q.IsPrime → ¬ (Δ.ideal ≤ q ∧ InvariantLexLt v (Δ.invariantAt q)) →
      (∃ h ∉ q, ∀ P : Ideal M, P.IsPrime → Δ.ideal ≤ P → h ∉ P → InvariantLexLt (Δ.invariantAt P) v) ∨
      (Δ.ideal ≤ q ∧ Δ.invariantAt q = v ∧ ∃ h ∉ q, ∃ Dh : Fin Δ.rank → IntDerivation (Localization.Away h),
        Δ.CompatibleDerivations (algebraMap M (Localization.Away h)) Dh ∧
        ∃ ci : BlowupChartData (Localization.Away h) Δ.rank,
          ci.ChartHypotheses (Δ.baseChange (algebraMap M (Localization.Away h)) Dh) rfl v ∧ ci.denominator = w ∧ ci.exponent = N)

def HasChartInputCoverOnClass (v : List ℚ) (w N : ℕ) : Prop :=
  ∀ (m n0 : ℕ) (v' : List ℚ), EquivInvariantPair (m, v') (n0, v) → HasChartInputCover.{u} v' w N

def StepIdealClauses {CS : ChartSystem k E K} {n : ℕ} (sys : StageSystem K CS n) (v : List ℚ) (j : Subalgebra k E → Set E)
    (e : ℕ) : Prop :=
  IsIdealSheaf K (sys.charts K) j ∧
  (∃ w N : ℕ, 1 ≤ w ∧ 1 ≤ N ∧ HasChartInputCoverOnClass.{u} v w N ∧ e = w * N ∧
    ∀ a, ∃ Js : ℚ → Ideal (sys.datum a).M, IsReesFiltration Js ∧
      (∀ P' : Ideal (sys.datum a).M, P'.IsPrime → ¬ ((sys.datum a).Δ.ideal ≤ P' ∧ InvariantLexLt v ((sys.datum a).Δ.invariantAt P')) →
        ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v → FiltrationEqAt P' Js ((sys.datum a).Δ.terminalReesAt P')) ∧
        (¬ ((sys.datum a).Δ.ideal ≤ P' ∧ (sys.datum a).Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js)) ∧
      j (sys.chart K a) = spanIn (sys.chart K a) ((sys.datum a).π '' (Js N : Set (sys.datum a).M)))

def ZeroLocusLiesOverZ {CS : ChartSystem k E K} {n : ℕ} (X : Model k K) (π : IdealSheaf k K) (sys : StageSystem K CS n)
    (j : Subalgebra k E → Set E) : Prop :=
  ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → j (sys.chart K a) ⊆ idealSet Q → ¬ PrimeOffZ K X π (sys.chart K a) Q

def LocalIntegralClosureRelations {CS : ChartSystem k E K} {n : ℕ} (Yi : Model k K) (sys : StageSystem K CS n)
    (j : Subalgebra k E → Set E) (N' : ℕ) (c : IdealSheaf k K) : Prop :=
  ∀ a (Q : Ideal (sys.chart K a)), Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K (sys.chart K a) Q R →
    (∀ f ∈ c R, (f : E) ∈ integralClosureIdeal (locE (sys.chart K a) Q)
      (((Submodule.span (locE (sys.chart K a) Q) (j (sys.chart K a))) ^ N' : Submodule (locE (sys.chart K a) Q) E) : Set E)) ∧
    (∀ F ∈ j (sys.chart K a), F ^ N' ∈ integralClosureIdeal (locE (sys.chart K a) Q) ((fun f : K => (f : E)) '' c R))

def CoarseIdealClauses {CS : ChartSystem k E K} {n : ℕ} (Yi : Model k K) (sys : StageSystem K CS n)
    (j : Subalgebra k E → Set E) (N' : ℕ) (c : IdealSheaf k K) : Prop :=
  IsCoherentIdeal Yi c ∧ 0 < N' ∧
  (∀ B, IsEtaleChart K (sys.charts K) B → IsSystemChart K (sys.charts K) B →
    integralClosureIdeal B (idealOnChart K Yi c B) ∩ (B : Set E) =
      integralClosureIdeal B (((Submodule.span B (j B)) ^ N' : Submodule B E) : Set E) ∩ (B : Set E)) ∧
  (∀ R ∈ Yi, ((1 : K) ∉ c R ↔ ∃ a, ∃ Q : Ideal (sys.chart K a), Q.IsPrime ∧
    LiesOverPoint K (sys.chart K a) Q R ∧ j (sys.chart K a) ⊆ idealSet Q)) ∧
  LocalIntegralClosureRelations K Yi sys j N' c

theorem dominates_toE_of_dominates {R R' : Subalgebra k K} (h : Dominates R' R) :
    Dominates (Statement.mapToExtension K R') (Statement.mapToExtension K R) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hxU⟩
  obtain ⟨y, hy, rfl⟩ := hx
  have hyN : y ∈ nonUnits R := by
    refine ⟨hy, fun hU => hxU ⟨⟨y, hy, rfl⟩, (map_ne_zero K.val).2 hU.2.1, ⟨y⁻¹, hU.2.2, map_inv₀ K.val y⟩⟩⟩
  have hyN' := (h.2 hyN).2
  refine ⟨⟨y, h.1 hy, rfl⟩, ?_⟩
  rintro ⟨-, hne, z, hz, hzeq⟩
  have hz' : z = y⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val y).symm
  refine hyN' ⟨h.1 hy, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
  rw [← hz']
  exact hz

theorem dominates_trans_subalgebraE {A B C : Subalgebra k E} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨le_trans h2.1 h1.1, h2.2.trans h1.2⟩

theorem primeOffZ_of_liesOverPoint {X : Model k K} {π : IdealSheaf k K} {B : Subalgebra k E} {Q : Ideal B} {R : Subalgebra k K}
    (hQ : LiesOverPoint K B Q R) (hR : PointOffZ K X π R) : PrimeOffZ K X π B Q := by
  obtain ⟨R₀, hR₀, hd, h1⟩ := hR
  exact ⟨R₀, hR₀, dominates_trans_subalgebraE hQ (dominates_toE_of_dominates K hd), h1⟩

theorem coarseIdeal_unit_offZ {CS : ChartSystem k E K} {n : ℕ} {X : Model k K} {π : IdealSheaf k K} {Yi : Model k K}
    {sys : StageSystem K CS n} {j : Subalgebra k E → Set E} {N' : ℕ} {c : IdealSheaf k K}
    (hj : ZeroLocusLiesOverZ K X π sys j) (hc : CoarseIdealClauses K Yi sys j N' c) :
    ∀ R ∈ Yi, PointOffZ K X π R → (1 : K) ∈ c R := by
  intro R hR hoff
  by_contra h1
  obtain ⟨a, Q, hQ, hlo, hjQ⟩ := (hc.2.2.2.1 R hR).1 h1
  exact hj a Q hQ hjQ (primeOffZ_of_liesOverPoint K hlo hoff)

theorem not_invariantLexLt_swap_of_invariantLexLe {v w : List ℚ} (h : InvariantLexLe v w) : ¬ InvariantLexLt w v := by
  intro h'
  rcases h with rfl | h
  · unfold InvariantLexLt at h'
    exact lt_irrefl _ h'
  · unfold InvariantLexLt at h h'
    exact lt_asymm h h'

theorem zeroLocusLiesOverZ_of_isStageSystem {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K}
    {Yi : Model k K} {sys : StageSystem K CS n} {v : List ℚ} {j : Subalgebra k E → Set E} {e : ℕ}
    (hsys : sys.IsStageSystem K P F X π Yi) (hmax : sys.IsMaxValue K v) (hfin : ¬ IsFinishedValue n v) (hj : StepIdealClauses K sys v j e) :
    ZeroLocusLiesOverZ K X π sys j := by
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
  obtain ⟨w, N, -, -, -, -, hJs⟩ := hj.2
  obtain ⟨Js, -, hT, hjeq⟩ := hJs a
  have htriv : FiltrationTrivialAt q Js :=
    (hT q hqp (fun h => hnlt h.2)).2 (fun h => hfin (by rw [← h.2]; exact hF))
  obtain ⟨f, hf, hfq⟩ := SetLike.not_le_iff_exists.mp (htriv (N : ℚ))
  have hfj : (sys.datum a).π f ∈ j (sys.chart K a) := by
    rw [hjeq]
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  exact hfq ((hq f).2 (hjQ hfj))

end Glue

def StepIdealExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∃ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e

def CoarseIdealExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∃ (N' : ℕ) (c : IdealSheaf k K), CoarseIdealClauses K Yi sys j N' c

def NormalizedBlowupOpenInModel : Prop :=
  ∀ (k K₀ : Type u) [Field k] [Field K₀] [Algebra k K₀], IsAlgClosed k → CharZero k →
  ∀ (X : Model k K₀) (π : IdealSheaf k K₀), IsNormalVariety X → IsCoherentIdeal X π →
  ∀ (Y W : Model k K₀), Statement.RationalCharts.IsNormalizedBlowupModel X π W → IsOpenSubspace Y W →
  ∀ c : IdealSheaf k K₀, IsCoherentIdeal Y c → (∀ R ∈ Y, (∃ R₀ ∈ X, Dominates R R₀ ∧ (1 : K₀) ∈ π R₀) → (1 : K₀) ∈ c R) →
    ∃ W', Statement.RationalCharts.IsNormalizedBlowupModel X π W' ∧ IsOpenSubspace (normalizedBlowup Y c) W'

def NextStageSystemExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (Yi : Model k K) (sys : StageSystem K CS n), sys.IsStageSystem K P F X π Yi →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace Yi W) →
    ∀ v : List ℚ, sys.IsMaxValue K v → ¬ IsFinishedValue n v →
    ∀ (j : Subalgebra k E → Set E) (e : ℕ), StepIdealClauses K sys v j e → ZeroLocusLiesOverZ K X π sys j →
    ∀ (N' : ℕ) (c : IdealSheaf k K), CoarseIdealClauses K Yi sys j N' c →
    (∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace (normalizedBlowup Yi c) W) →
    ∃ sys' : StageSystem K CS n, IsRootStep K (sys.charts K) (sys'.charts K) j e ∧
      sys'.IsStageSystem K P F X π (normalizedBlowup Yi c) ∧ sys'.AllValuesLt K v

theorem stageStepExists_of_clauses {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hJ : StepIdealExists Good) (hC : CoarseIdealExists Good) (hM : NormalizedBlowupOpenInModel.{u}) (hN : NextStageSystemExists Good) :
    StageStepExists Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW v hmax hfin
  obtain ⟨j, e, hj⟩ := hJ hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW v hmax hfin
  have hjZ : ZeroLocusLiesOverZ K X π sys j := zeroLocusLiesOverZ_of_isStageSystem K hsys hmax hfin hj
  obtain ⟨N', c, hc⟩ := hC hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW v hmax hfin j e hj hjZ
  have hoff := coarseIdeal_unit_offZ K hjZ hc
  obtain ⟨W, hW0, hWo⟩ := hW
  have hM' := hM k K hk h0 X π hCP.2.1 hCP.2.2.1 Yi W hW0 hWo c hc.1 hoff
  obtain ⟨sys', hR, hS, hL⟩ :=
    hN hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys ⟨W, hW0, hWo⟩ v hmax hfin j e hj hjZ N' c hc hM'
  have hj2 := hj.2
  obtain ⟨w, N, hw, hN1, -, he, hJs⟩ := hj2
  exact ⟨j, e, N', c, sys', hj.1, ⟨w, N, hw, hN1, he, hJs⟩, hR, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hS, hL, hM'⟩

end Foliation.AllRanks.Global.Stages

end
