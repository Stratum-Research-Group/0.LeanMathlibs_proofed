import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InvariantPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableHull
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def stableHull {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (J : IdealSheaf k K) : IdealSheaf k K :=
  fun R => {f | ∃ l, c.IsPresentationWordAt R l ∧ f ∈ coeffSpan R (wordExpansion l).τ (J R)}

theorem isConstantCoeffSection_wordExpansion (hA : PowerSeriesMapProperties k) (l : List (LocalPresentation k K)) : IsConstantCoeffSection (wordExpansion l).τ := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  intro f
  rw [← hτ f]
  exact hm f

theorem coeff_mem_coeffSet {σ : Type} {τ : K → MvPowerSeries σ K} {I : Set K} {f : K} (hf : f ∈ I) (d : σ →₀ ℕ) :
    coeff d (τ f) ∈ coeffSet τ I :=
  ⟨f, hf, d, rfl⟩

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} {X Y : Set K} (hRS : R ≤ S) (h : X ⊆ spanIn S Y) :
    spanIn R X ⊆ spanIn S Y := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
      have e : a • y = (⟨a, hRS a.2⟩ : S) • y := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hy

theorem preserves_wordExpansion (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V)
    (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) : Preserves (wordExpansion l).τ R :=
  hA.word_keeps l R.zero_mem (fun p hp => (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl).1 p hp)).1)

theorem stableHull_eq_coeffSpan (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (J : IdealSheaf k K)
    (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) : stableHull c J R = coeffSpan R (wordExpansion l).τ (J R) := by
  have hk : ∀ {l'}, c.IsPresentationWordAt R l' → ∀ p ∈ l', Preserves p.τ R := fun hl' p hp =>
    (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl').1 p hp)).1
  ext f
  constructor
  · rintro ⟨l', hl', hf⟩
    rwa [hC.wordAt_eq c hv hR le_rfl (hk hl') (hk hl) hl' hl (J R)] at hf
  · intro hf
    exact ⟨l, hl, hf⟩

theorem preserves_stableHull (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V)
    (J : IdealSheaf k K) (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K}
    (hp : IsMember c R p) : Preserves p.τ (stableHull c J R) := by
  obtain ⟨l, hl, hpl⟩ := hC.word_with c hv hR hp
  rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
  intro f hf d
  have hok := hC.word_ok c hR hl
  have hD := (hA.coeffSpan_expansionOfList (R := R) (I := J R) l (fun q hq => hC.mapsCoeffsInto_of_isMember c hv hinv hR (hok.1 q hq)) hok.2.1 p hpl).1
  exact hD (subset_spanIn (coeff_mem_coeffSet hf d))

theorem exists_isOpenIn_forall_presentationsAt (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {V : BirationalSpace k K} (hv : IsNormalSeparatedVariety V)
    {R : Subalgebra k K} (hR : R ∈ V) {A₀ : Subalgebra k K} (hA₀ : GlobalPresentations.IsAffineChart A₀) (hRA : R ∈ spec A₀) :
    ∀ (M : List (PresentationFamily V)) (l' : List (LocalPresentation k K)), List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) M l' →
    ∃ U : BirationalSpace k K, IsOpenIn U (spec A₀) ∧ R ∈ U ∧
      ∀ R' ∈ U, List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R') M l' := by
  intro M l' h
  induction h with
  | nil => exact ⟨spec A₀, ⟨subset_rfl, fun R' h => ⟨A₀, hA₀, h, subset_rfl⟩⟩, hRA, fun _ _ => List.Forall₂.nil⟩
  | @cons m p M l' hmp _ ih =>
      obtain ⟨U, hU, hRU, hall⟩ := ih
      obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hmp
      have hR₀V : R₀ ∈ V := ((m.chart i).2.1) hR₀
      have hloc := isLocalSubalgebra_of_mem hB hV hv hR
      have hRR₀ : R = R₀ := hV.dom_eq hv hR hR₀V hloc ⟨le_rfl, subset_rfl⟩ hdom
      subst hRR₀
      have hopen : IsOpenIn (spec (m.A i)) (spec (m.A i)) :=
        ⟨subset_rfl, fun R' h => ⟨m.A i, (m.chart i).1, h, subset_rfl⟩⟩
      refine ⟨U ∩ spec (m.A i), hV.inter hU hopen, ⟨hRU, hR₀⟩, fun R' hR' => ?_⟩
      exact List.Forall₂.cons ⟨i, rfl, R', hR'.2, ⟨le_rfl, subset_rfl⟩⟩ (hall R' hR'.1)

theorem isCoherentIdeal_stableHull (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) {j} {F : TorusVarietyWithBoundary k K j}
    {V : BirationalSpace k K} (c : PresentationChain F V) {J : IdealSheaf k K} (hv : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) (hJ : IsCoherentIdeal V J) :
    IsCoherentIdeal V (stableHull c J) := by
  apply hI.loc
  intro R hR
  obtain ⟨l, hl⟩ := hC.word_ex c hv hR
  obtain ⟨l', rfl, hfa⟩ := hl
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hV.pt hv hR
  obtain ⟨S₀, -, hS₀A, ⟨f₀, hf₀, hf₀0⟩, hJS₀⟩ := hJ A₀ hA₀ hA₀V
  obtain ⟨U, hU, hRU, hall⟩ := exists_isOpenIn_forall_presentationsAt hB hV hv hR hA₀ hRA₀ c.M l' hfa
  obtain ⟨A', hA', hRA', hA'U⟩ := hU.2 R hRU
  have hwd : ∀ R' ∈ spec A', c.IsPresentationWordAt R' (c.tor :: l') := fun R' h => ⟨l', rfl, hall R' (hA'U h)⟩
  have hV' : ∀ R' ∈ spec A', R' ∈ V := fun R' h => hA₀V (hU.1 (hA'U h))
  have hA₀' : ∀ R' ∈ spec A', R' ∈ spec A₀ := fun R' h => hU.1 (hA'U h)
  set W := wordExpansion (c.tor :: l') with hWdef
  obtain ⟨τ, hτ, -⟩ := hA.word_hom (c.tor :: l')
  have hfun : W.τ = ⇑τ := funext fun f => (hτ f).symm
  have hkeep : ∀ R' ∈ spec A', Preserves W.τ R' := fun R' h =>
    preserves_wordExpansion hA hC c hv hinv (hV' R' h) (hwd R' h)
  have hcoA : coeffSet W.τ S₀ ⊆ A' := by
    rintro g ⟨s, hs, d, rfl⟩
    refine (hB.mem_local).2 fun R' h => ?_
    exact hkeep R' h s (le_of_mem_spec hB (hA₀' R' h) (hS₀A hs)) d
  obtain ⟨T, hTsub, hTfin, hTspan⟩ := hB.fin_span (hB.chart hA').1 hcoA
  have hTA : T ⊆ A' := hTsub.trans hcoA
  refine ⟨A', T, hA', hRA', ⟨hTA, fun R' h => ?_⟩, ?_⟩
  · have hle : A' ≤ R' := le_of_mem_spec hB h
    rw [stableHull_eq_coeffSpan hC c J hv hinv (hV' R' h) (hwd R' h), hJS₀ R' (hA₀' R' h), hfun]
    rw [(hA.coeffSpan_spanIn τ (hfun ▸ hkeep R' h) (le_refl R')).1, ← hfun]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_le le_rfl
      intro x hx
      have hx' : x ∈ spanIn A' T := by rw [hTspan]; exact subset_spanIn hx
      exact spanIn_subset_spanIn_of_le hle subset_spanIn hx'
    · apply spanIn_subset_spanIn_of_le le_rfl
      intro x hx
      exact spanIn_subset_spanIn_of_le hle subset_spanIn (hTspan ▸ subset_spanIn hx)
  · by_contra hcon
    push_neg at hcon
    have h0 : coeff 0 (W.τ f₀) ∈ spanIn A' T := by rw [hTspan]; exact subset_spanIn (coeff_mem_coeffSet hf₀ 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, isConstantCoeffSection_wordExpansion hA] at h0
    have hbot : Submodule.span A' T = ⊥ := Submodule.span_eq_bot.2 hcon
    have h0' : f₀ ∈ Submodule.span A' T := h0
    rw [hbot, Submodule.mem_bot] at h0'
    exact hf₀0 h0'
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isStrictlyStable_hull (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) {J}, IsNormalSeparatedVariety V → F.G.IsCoveredByGradedCharts V → IsCoherentIdeal V J → ∃ Jst, IsStrictlyStable c V Jst ∧
    (∀ R ∈ V, J R ⊆ Jst R ∧ ∀ l, c.IsPresentationWordAt R l → Jst R = coeffSpan R (wordExpansion l).τ (J R)) ∧
    ∀ R ∈ V, ∀ S (I : Set K), IsLocalSubalgebra S → Dominates S R → (∀ p, IsMember c S p → Preserves p.τ (spanIn S I)) →
      J R ⊆ spanIn S I → Jst R ⊆ spanIn S I := by
  intro K _ _ j F V c J hv hinv hJ
  refine ⟨stableHull c J, ⟨isCoherentIdeal_stableHull hB hV hI hA hC c hv hinv hJ, fun R hR p hp => preserves_stableHull hA hC c J hv hinv hR hp⟩,
    fun R hR => ⟨?_, fun l hl => stableHull_eq_coeffSpan hC c J hv hinv hR hl⟩, ?_⟩
  · obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    exact hA.subset_coeffSpan (isConstantCoeffSection_wordExpansion hA l)
  · intro R hR S I hS hdom hkS hJI
    obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    have hWk : Preserves (wordExpansion l).τ (spanIn S I) :=
      hA.word_keeps l (Submodule.zero_mem _) (fun p hp =>
        hkS p (isMember_of_le hB c hS hdom.1 ((hC.word_ok c hR hl).1 p hp)))
    apply spanIn_subset_spanIn_of_le hdom.1
    rintro g ⟨f, hf, d, rfl⟩
    exact hWk f (hJI hf) d

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StableHull
