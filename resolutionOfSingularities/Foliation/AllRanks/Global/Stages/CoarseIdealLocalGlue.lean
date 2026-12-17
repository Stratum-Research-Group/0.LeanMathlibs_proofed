import Foliation.AllRanks.Global.Stages.CoarseLocalizationInputs
import Foliation.AllRanks.Global.Stages.CoarseIdealStep
import Foliation.AllRanks.Global.Stages.NormalizationFiniteType
import Foliation.AllRanks.Global.Stages.SubalgebraPrimesAndLocalizations
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.Compat.Families.RadicalSingletonSpan

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 1600000 in

theorem CoarseIdeal.isEtaleChart_constructedChart {Good : CoverGoodness k E} (K : IntermediateField k E) {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} {V Y : Model k K} {CS : ChartSystem k E K} {ρ n : ℕ} {P : PresentationSystem K CS ρ n}
    {Yi : Model k K} {sys : StageSystem K CS n} (hk : IsAlgClosed k) (hCP : IsCoveredPair K Good F X π V Y CS)
    (hP : P.IsPresentation K F X π) (hsys : sys.IsStageSystem K P F X π Yi) (a : sys.ι) :
    IsEtaleChart K (sys.charts K) (sys.chart K a) := by
  haveI := hk
  letI := algebraOfLe (P.base_le (sys.pair a))
  have hSt := hsys.1 a
  obtain ⟨-, -, hFT, -, -, hcomp, -⟩ := hSt
  have hpi : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a)),
      (sys.datum a).π ((sys.datum a).σ0 f) = ((MvPolynomial.aeval (P.generators (sys.pair a)) f : CS.chart (sys.pair a)) : E) :=
    fun f => congrArg (fun φ => φ f) hcomp

  have hAfg : (CS.admissibleCover (sys.pair a)).FG := by
    obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hCP
    exact (hc (sys.pair a)).2.2.1.2.1.1
  obtain ⟨gA, hgAfin, hgA⟩ := Subalgebra.fg_def.1 hAfg
  letI : Algebra (MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a))) (sys.datum a).M := (sys.datum a).σ0.toAlgebra
  obtain ⟨s, hs⟩ := hFT.out
  set T' : Set E := gA ∪ Set.range (fun i => ((P.generators (sys.pair a) i : CS.chart (sys.pair a)) : E)) ∪
    (sys.datum a).π '' (s : Set (sys.datum a).M) with hT'
  have hT'fin : T'.Finite :=
    (hgAfin.union (Set.finite_range _)).union ((s.finite_toSet).image _)
  have hAT : ((CS.admissibleCover (sys.pair a) : Subalgebra k E) : Set E) ⊆ Algebra.adjoin k T' := by
    rw [← hgA]
    exact Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl hx))
  have haev : ∀ f : MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a)),
      ((MvPolynomial.aeval (P.generators (sys.pair a)) f : CS.chart (sys.pair a)) : E) ∈ Algebra.adjoin k T' := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C x =>
      rw [MvPolynomial.aeval_C]
      exact hAT x.2
    | add p q hp hq =>
      rw [map_add, Subalgebra.coe_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, Subalgebra.coe_mul, MvPolynomial.aeval_X]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hD0 : Algebra.adjoin k (Set.range (sys.datum a).π) = Algebra.adjoin k T' := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨m, rfl⟩
      have hm : m ∈ Algebra.adjoin (MvPolynomial (Fin n) (CS.admissibleCover (sys.pair a))) (s : Set (sys.datum a).M) := by
        rw [hs]; trivial
      induction hm using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
      | algebraMap f =>
        show (sys.datum a).π ((sys.datum a).σ0 f) ∈ _
        rw [hpi]; exact haev f
      | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
    · refine Algebra.adjoin_le ?_
      rintro x ((hx | ⟨i, rfl⟩) | ⟨m, -, rfl⟩)
      · have hxA : x ∈ CS.admissibleCover (sys.pair a) := by rw [← hgA]; exact Algebra.subset_adjoin hx
        refine Algebra.subset_adjoin ⟨(sys.datum a).σ0 (MvPolynomial.C ⟨x, hxA⟩), ?_⟩
        rw [hpi, MvPolynomial.aeval_C]; rfl
      · refine Algebra.subset_adjoin ⟨(sys.datum a).σ0 (MvPolynomial.X i), ?_⟩
        rw [hpi, MvPolynomial.aeval_X]
      · exact Algebra.subset_adjoin ⟨m, rfl⟩
  have hD0fg : (Algebra.adjoin k (Set.range (sys.datum a).π)).FG := by
    rw [hD0]; exact Subalgebra.fg_def.2 ⟨T', hT'fin, rfl⟩
  have hN : IsNormalDomE (sys.chart K a) := ⟨normE_fg _ hD0fg, isIntClosedInFracE_normE _⟩
  have hBle : ∀ y ∈ CS.chart (sys.pair a), y ∈ sys.chart K a := by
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
  have hK : ∀ x : K, (x : E) ∈ fracE (sys.chart K a) := by
    intro x
    obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hCP
    obtain ⟨hch, -, hadm, -, -, hAB, -, -⟩ := hc (sys.pair a)
    obtain ⟨p, hp, q, hq, hq0, hpq⟩ := hch.2.1 x
    have hle : Statement.mapToExtension K (CS.base (sys.pair a)) ≤ CS.chart (sys.pair a) := hadm.1.trans hAB
    refine ⟨(p : E), hBle _ (hle ⟨p, hp, rfl⟩), (q : E), hBle _ (hle ⟨q, hq, rfl⟩), ?_, ?_⟩
    · intro h; exact hq0 (Subtype.ext h)
    · rw [hpq]; simp
  exact isEtaleChart_self K (sys.charts K) a hN hK

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages.CoarseIdeal

open Desingularization.LogRegularModels Compat.Torification Resolution Stages CoarseIdeal Pointwise

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem subset_spanIn (R : Subalgebra k E) (S : Set E) : S ⊆ spanIn R S := fun _ hx => Submodule.subset_span hx

theorem mul_mem_spanIn_of_mem {R R' : Subalgebra k E} (h : R ≤ R') {X : Set E} {d x : E} (hd : d ∈ R)
    (hx : x ∈ spanIn R' X) : d * x ∈ spanIn R' X := by
  have h1 : (⟨d, h hd⟩ : R') • x ∈ Submodule.span R' X := Submodule.smul_mem _ _ hx
  rw [Subalgebra.smul_def, smul_eq_mul] at h1
  exact h1

theorem span_subset_spanIn {R R' : Subalgebra k E} (h : R ≤ R') {X Y : Set E} (hXY : X ⊆ spanIn R' Y) :
    ((Submodule.span R X : Submodule R E) : Set E) ⊆ spanIn R' Y := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hXY hy
  | zero => exact (Submodule.span R' Y).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' Y).add_mem ha hb
  | smul d a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact mul_mem_spanIn_of_mem h d.2 ha

theorem spanIn_mono_left {R R' : Subalgebra k E} (h : R ≤ R') (X : Set E) : spanIn R X ⊆ spanIn R' X :=
  span_subset_spanIn h (subset_spanIn R' X)

theorem spanPow_subset_spanIn {D C D' : Subalgebra k E} (hDC : D ≤ C) {S T : Set E} (hST : S ⊆ spanIn C T) (n : ℕ) :
    (((Submodule.span D S) ^ n : Submodule D E) : Set E) ⊆
      spanIn C (((Submodule.span D' T) ^ n : Submodule D' E) : Set E) := by
  rw [Submodule.span_pow]
  refine span_subset_spanIn hDC ?_
  intro y hy
  have h1 : S ^ n ⊆ ((Submodule.span C T : Submodule C E) : Set E) ^ n := Set.pow_subset_pow_left hST
  have h2 : y ∈ (((Submodule.span C T) ^ n : Submodule C E) : Set E) :=
    Submodule.pow_subset_pow (Submodule.span C T) (h1 hy)
  rw [Submodule.span_pow] at h2
  have h3 : T ^ n ⊆ (((Submodule.span D' T) ^ n : Submodule D' E) : Set E) := fun z hz =>
    Submodule.pow_subset_pow _ (Set.pow_subset_pow_left (fun w hw => Submodule.subset_span hw) hz)
  exact Submodule.span_mono h3 h2

variable (K : IntermediateField k E)

theorem image_span_eq_span_autImage (σ : E ≃ₐ[K] E) (D : Subalgebra k E) (S : Set E) :
    σ '' ((Submodule.span D S : Submodule D E) : Set E) =
      ((Submodule.span (autImage K σ D) (σ '' S) : Submodule (autImage K σ D) E) : Set E) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul d a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have hd : σ (d : E) ∈ autImage K σ D := CoarseIdeal.apply_mem_autImage K d.2
      have h1 := Submodule.smul_mem (Submodule.span (autImage K σ D) (σ '' S)) (⟨σ d, hd⟩ : autImage K σ D) ha
      rw [Subalgebra.smul_def, smul_eq_mul] at h1
      exact h1
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, Submodule.subset_span hz, rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero σ⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact ⟨a' + b', add_mem ha' hb', map_add σ a' b'⟩
    | smul d a _ ha =>
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨d', hd', hdd⟩ := Subalgebra.mem_map.1 d.2
      refine ⟨d' * a', ?_, ?_⟩
      · have h1 := Submodule.smul_mem (Submodule.span D S) (⟨d', hd'⟩ : D) ha'
        rw [Subalgebra.smul_def, smul_eq_mul] at h1
        exact h1
      · rw [Subalgebra.smul_def, smul_eq_mul, map_mul, ← hdd]
        rfl

theorem image_spanPow_eq_spanPow_autImage (σ : E ≃ₐ[K] E) (D : Subalgebra k E) (S : Set E) (n : ℕ) :
    σ '' (((Submodule.span D S) ^ n : Submodule D E) : Set E) =
      (((Submodule.span (autImage K σ D) (σ '' S)) ^ n : Submodule (autImage K σ D) E) : Set E) := by
  rw [Submodule.span_pow, Submodule.span_pow, image_span_eq_span_autImage, Set.image_pow]

theorem locE_map_le_locE (σ : E ≃ₐ[K] E) {B C : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {P : Ideal C}
    (hP : P.IsPrime) (hBC : ∀ b ∈ B, σ b ∈ C) (hQP : ∀ b : B, b ∉ Q → σ (b : E) ∉ idealSet P) :
    (locE B Q).map (σ.toAlgHom.restrictScalars k) ≤ locE C P := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hQ).1 hx
  refine (InvariantIdeals.mem_localizationAt_iff_div hP).2 ⟨⟨σ a, hBC _ a.2⟩, ⟨σ b, hBC _ b.2⟩, ?_, ?_⟩
  · intro h
    exact hQP b hb ⟨_, h, rfl⟩
  · show σ ((a : E) / b) = σ a / σ b
    exact map_div₀ σ _ _

omit K in
theorem spanPow_subset_of_subset {B : Subalgebra k E} {J : Set E} (hJ : J ⊆ B) (n : ℕ) :
    (((Submodule.span B J) ^ n : Submodule B E) : Set E) ⊆ B := by
  have hM1 : Submodule.span B J ≤ 1 :=
    Submodule.span_le.2 (fun x hx => Submodule.mem_one.2 ⟨⟨x, hJ hx⟩, rfl⟩)
  intro x hx
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_le_one' hM1 n hx)
  exact y.2

omit K in
theorem spanIn_subset_of_subset {K₀ : Type u} [Field K₀] [Algebra k K₀] {R : Subalgebra k K₀} {S : Set K₀}
    (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul d a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem d.2 ha

end Foliation.AllRanks.Global.Stages.CoarseIdeal

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep CoarseIdeal

universe u

set_option maxHeartbeats 1600000 in

theorem localCoarseIdealExists_of_coarseIdealAtConstructedCharts {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hCo : CoarseIdealAtConstructedCharts Good) : LocalCoarseIdealExists Good := by
  intro hk h0 hE K hKE F X π V Y CS hCP ρ n P hP Yi sys hsys hW v hmax hfin j e hj hjZ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨N', c, hcI, hN', hloc⟩ := hCo hk h0 hE K hKE F X π V Y CS hCP P hP Yi sys hsys hW v hmax hfin j e hj hjZ
  obtain ⟨W, hWm, hYW⟩ := hW
  have hWv : IsNormalVariety W := by
    obtain ⟨J, hJ, -, hWJ, -⟩ := hWm
    rw [hWJ]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hCP.2.1 hJ).1
  have hIcl : IntegralClosureProperties k := ChartProperties.integralClosureAxioms k
  refine ⟨N', c, hcI, hN', ?_⟩
  intro B hB Q hQ R hR hlo
  rcases hB with ⟨-, hBsys⟩ | ⟨a, rfl⟩
  swap
  · exact hloc a Q hQ R hR hlo
  obtain ⟨a, σ, g, hg, hg0, rfl⟩ := hBsys
  have hBaEt : IsEtaleChart K (sys.charts K) (sys.chart K a) := isEtaleChart_constructedChart K hk hCP hP hsys a
  have hAwEt : IsEtaleChart K (sys.charts K) (awayE (sys.chart K a) g) := isEtaleChart_awayE K hBaEt hg hg0
  have hAwSys : IsSystemChart K (sys.charts K) (awayE (sys.chart K a) g) := isSystemChart_awayE_member K (sys.charts K) a hg hg0
  have hBaSys : IsSystemChart K (sys.charts K) (sys.chart K a) := isSystemChart_member K (sys.charts K) a
  have hjAw : j (awayE (sys.chart K a) g) = spanIn (awayE (sys.chart K a) g) (j (sys.chart K a)) :=
    hj.1.2.1.1 _ hBaEt hBaSys g hg hg0
  have hjBs : j (autImage K σ (awayE (sys.chart K a) g)) = σ '' j (awayE (sys.chart K a) g) := hj.1.2.2 σ _ hAwEt hAwSys
  have hAwle : sys.chart K a ≤ awayE (sys.chart K a) g := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hσmem : ∀ y ∈ awayE (sys.chart K a) g, σ y ∈ autImage K σ (awayE (sys.chart K a) g) := fun y hy => CoarseIdeal.apply_mem_autImage K hy
  have hσBa : autImage K σ (sys.chart K a) ≤ autImage K σ (awayE (sys.chart K a) g) := Subalgebra.map_mono hAwle

  let φg : awayE (sys.chart K a) g →+* autImage K σ (awayE (sys.chart K a) g) :=
    { toFun := fun y => ⟨σ y, hσmem _ y.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : E) (y : E))
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ (x : E) (y : E)) }
  let Qg : Ideal (awayE (sys.chart K a) g) := Q.comap φg
  have hQgP : Qg.IsPrime := Ideal.IsPrime.comap (hK := hQ) φg
  have hmemQg : ∀ y : awayE (sys.chart K a) g, y ∈ Qg ↔ σ (y : E) ∈ idealSet Q := by
    intro y
    constructor
    · intro h; exact ⟨φg y, h, rfl⟩
    · intro h
      obtain ⟨_, h2⟩ := mem_idealSet.1 h
      exact h2
  let Qa : Ideal (sys.chart K a) := Qg.comap (Subalgebra.inclusion hAwle)
  have hQaP : Qa.IsPrime := Ideal.IsPrime.comap _
  have hmemQa : ∀ b : sys.chart K a, b ∈ Qa ↔ σ (b : E) ∈ idealSet Q := fun b => hmemQg ⟨b, hAwle b.2⟩
  have hQset : idealSet Q = σ '' idealSet Qg := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyB, -⟩ := mem_idealSet.1 hy
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hyB
      exact ⟨x, ⟨⟨x, hx⟩, (hmemQg ⟨x, hx⟩).2 hy, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
      exact (hmemQg b).1 hb

  obtain ⟨R', hR', hloA'⟩ := hsys.2.1.1 a Qa hQaP
  have h1 : LiesOverPoint K (autImage K σ (awayE (sys.chart K a) g)) Q R' :=
    liesOver_autImage K σ hQgP hQ hQset (liesOver_of_le_of_idealSet_inter K hAwle hQgP (idealSet_comap hAwle Qg).symm hloA')
  have hRR : R = R' := liesOver_unique_of_isVariety K hWv hYW.1 hQ hR hR' hlo h1
  have hloA : LiesOverPoint K (sys.chart K a) Qa R := hRR ▸ hloA'
  have hEq := hloc a Qa hQaP R hR hloA

  let i : E →ₐ[k] E := σ.toAlgHom.restrictScalars k
  have hi : (i : E → E) = σ := rfl
  have hmapLoc : (locE (sys.chart K a) Qa).map i ≤ locE (autImage K σ (awayE (sys.chart K a) g)) Q :=
    locE_map_le_locE K σ hQaP hQ (fun b hb => hσmem _ (hAwle hb)) (fun b hb h => hb ((hmemQa b).2 h))
  have hσcS : i '' idealStalkE K c R = idealStalkE K c R := by
    ext x
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, (algEquiv_apply_coe_eq K σ f).symm⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, algEquiv_apply_coe_eq K σ f⟩
  have hA1 : idealStalkE K c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (sys.chart K a) Qa)
      (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E) := by
    intro x hx
    rw [← hEq]
    exact hIcl.span.2.2.1 (subset_spanIn _ _ hx)
  have hA2 : (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E)
      ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (sys.chart K a) Qa) (idealStalkE K c R) := by
    intro x hx
    rw [hEq]
    exact hIcl.span.2.2.1 (subset_spanIn _ _ hx)
  have hA1' : idealStalkE K c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (autImage K σ (awayE (sys.chart K a) g)) Q)
      (i '' (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E)) := by
    intro x hx
    have h3 := Desingularization.SemistableReduction.BallFamilies.CubeStableIdealsPullback.map_mem_integralClosure_image hIcl i hmapLoc (hA1 hx)
    obtain ⟨f, -, rfl⟩ := hx
    rwa [show i (f : E) = f from algEquiv_apply_coe_eq K σ f] at h3
  have hA2' : i '' (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E)
      ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (autImage K σ (awayE (sys.chart K a) g)) Q) (idealStalkE K c R) := by
    rintro _ ⟨x, hx, rfl⟩
    have h3 := Desingularization.SemistableReduction.BallFamilies.CubeStableIdealsPullback.map_mem_integralClosure_image hIcl i hmapLoc (hA2 hx)
    rwa [hσcS] at h3

  have hjT : j (autImage K σ (awayE (sys.chart K a) g)) =
      ((Submodule.span (autImage K σ (awayE (sys.chart K a) g)) (σ '' j (sys.chart K a)) :
        Submodule (autImage K σ (awayE (sys.chart K a) g)) E) : Set E) := by
    rw [hjBs, hjAw]
    exact image_span_eq_span_autImage K σ _ _
  have hiJa : i '' (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E)
      = (((Submodule.span (autImage K σ (sys.chart K a)) (σ '' j (sys.chart K a))) ^ N' :
          Submodule (autImage K σ (sys.chart K a)) E) : Set E) := by
    rw [hi, image_spanPow_eq_spanPow_autImage K σ]
  have hc : i '' (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E)
      ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (autImage K σ (awayE (sys.chart K a) g)) Q)
        (((Submodule.span (autImage K σ (awayE (sys.chart K a) g)) (j (autImage K σ (awayE (sys.chart K a) g)))) ^ N' :
          Submodule (autImage K σ (awayE (sys.chart K a) g)) E) : Set E) := by
    rw [hiJa]
    intro x hx
    have hx' := spanPow_subset_spanIn (D' := autImage K σ (awayE (sys.chart K a) g)) hσBa (S := σ '' j (sys.chart K a))
      (T := j (autImage K σ (awayE (sys.chart K a) g)))
      (by intro y hy; rw [hjT] at *; exact subset_spanIn _ _ (subset_spanIn _ _ hy)) N' hx
    exact hIcl.span.2.2.1 (spanIn_mono_left (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ Q) _ hx')
  have hd : (((Submodule.span (autImage K σ (awayE (sys.chart K a) g)) (j (autImage K σ (awayE (sys.chart K a) g)))) ^ N' :
          Submodule (autImage K σ (awayE (sys.chart K a) g)) E) : Set E)
      ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (autImage K σ (awayE (sys.chart K a) g)) Q)
        (i '' (((Submodule.span (sys.chart K a) (j (sys.chart K a))) ^ N' : Submodule (sys.chart K a) E) : Set E)) := by
    rw [hiJa]
    intro x hx
    have hx' := spanPow_subset_spanIn (D' := autImage K σ (sys.chart K a)) (le_refl (autImage K σ (awayE (sys.chart K a) g)))
      (S := j (autImage K σ (awayE (sys.chart K a) g))) (T := σ '' j (sys.chart K a))
      (by intro y hy; rw [hjT] at hy; exact hy) N' hx
    exact hIcl.span.2.2.1 (spanIn_mono_left (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt _ Q) _ hx')
  have hC1 : idealStalkE K c R ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (autImage K σ (awayE (sys.chart K a) g)) Q)
      (((Submodule.span (autImage K σ (awayE (sys.chart K a) g)) (j (autImage K σ (awayE (sys.chart K a) g)))) ^ N' :
          Submodule (autImage K σ (awayE (sys.chart K a) g)) E) : Set E) :=
    fun x hx => hIcl.mono le_rfl hc (hA1' hx)
  have hC2 : (((Submodule.span (autImage K σ (awayE (sys.chart K a) g)) (j (autImage K σ (awayE (sys.chart K a) g)))) ^ N' :
          Submodule (autImage K σ (awayE (sys.chart K a) g)) E) : Set E)
      ⊆ Desingularization.LogRegularModels.integralClosureIdeal (locE (autImage K σ (awayE (sys.chart K a) g)) Q) (idealStalkE K c R) :=
    fun x hx => hIcl.mono le_rfl hA2' (hd hx)
  exact Set.Subset.antisymm (hIcl.mono le_rfl hC1) (hIcl.mono le_rfl hC2)

end Foliation.AllRanks.Global.Stages

end
