import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.InvariantPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.StableHull
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def stableHull {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => {f | ∃ l, c.IsPresentationWordAt R l ∧ f ∈ coeffSpan R (composeList l).τ (J R)}

theorem isDeformation_composeList (hA : CoeffSpanProperties k) (l : List (LocalPresentation k K)) : IsDeformation (composeList l).τ := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  intro f
  rw [← hτ f]
  exact hm f

theorem coeff_mem_coeffSet {σ : Type} {τ : K → MvPowerSeries σ K} {I : Set K} {f : K} (hf : f ∈ I) (d : σ →₀ ℕ) :
    coeff d (τ f) ∈ coeffSet τ I :=
  ⟨f, hf, d, rfl⟩

theorem spanIn_subset_of_le {R S : Subalgebra k K} {X Y : Set K} (hRS : R ≤ S) (h : X ⊆ Desingularization.LogRegularModels.spanIn S Y) :
    Desingularization.LogRegularModels.spanIn R X ⊆ Desingularization.LogRegularModels.spanIn S Y := by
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

theorem preservesCoeffs_composeList (hA : CoeffSpanProperties k) (hC : PresentationChainWordProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V)
    (hv : Desingularization.LogRegularModels.IsNormalVariety V) (hinv : F.G.IsCoveredByInvariantCharts V) {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) : PreservesCoeffs (composeList l).τ R :=
  hA.word_keeps l R.zero_mem (fun p hp => (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl).1 p hp)).1)

theorem stableHull_eq_coeffSpan (hC : PresentationChainWordProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) (J : Desingularization.LogRegularModels.IdealSheaf k K)
    (hv : Desingularization.LogRegularModels.IsNormalVariety V) (hinv : F.G.IsCoveredByInvariantCharts V) {R : Subalgebra k K} (hR : R ∈ V) {l : List (LocalPresentation k K)}
    (hl : c.IsPresentationWordAt R l) : stableHull c J R = coeffSpan R (composeList l).τ (J R) := by
  have hk : ∀ {l'}, c.IsPresentationWordAt R l' → ∀ p ∈ l', PreservesCoeffs p.τ R := fun hl' p hp =>
    (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl').1 p hp)).1
  ext f
  constructor
  · rintro ⟨l', hl', hf⟩
    rwa [hC.wordAt_eq c hv hR le_rfl (hk hl') (hk hl) hl' hl (J R)] at hf
  · intro hf
    exact ⟨l, hl, hf⟩

theorem preservesCoeffs_stableHull (hA : CoeffSpanProperties k) (hC : PresentationChainWordProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V)
    (J : Desingularization.LogRegularModels.IdealSheaf k K) (hv : Desingularization.LogRegularModels.IsNormalVariety V) (hinv : F.G.IsCoveredByInvariantCharts V) {R : Subalgebra k K} (hR : R ∈ V) {p : LocalPresentation k K}
    (hp : IsMember c R p) : PreservesCoeffs p.τ (stableHull c J R) := by
  obtain ⟨l, hl, hpl⟩ := hC.word_with c hv hR hp
  rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
  intro f hf d
  have hok := hC.word_ok c hR hl
  have hD := (hA.coeffSpan_expansionOfList (R := R) (I := J R) l (fun q hq => hC.mapsCoeffsInto_of_isMember c hv hinv hR (hok.1 q hq)) hok.2.1 p hpl).1
  exact hD (subset_spanIn (coeff_mem_coeffSet hf d))

theorem exists_isOpenIn_forall_presentationsAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hv : Desingularization.LogRegularModels.IsNormalVariety V)
    {R : Subalgebra k K} (hR : R ∈ V) {A₀ : Subalgebra k K} (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀) (hRA : R ∈ Desingularization.LogRegularModels.spec A₀) :
    ∀ (M : List (PresentationFamily V)) (l' : List (LocalPresentation k K)), List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) M l' →
    ∃ U : Desingularization.LogRegularModels.Model k K, Desingularization.LogRegularModels.IsOpenSubspace U (Desingularization.LogRegularModels.spec A₀) ∧ R ∈ U ∧
      ∀ R' ∈ U, List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R') M l' := by
  intro M l' h
  induction h with
  | nil => exact ⟨Desingularization.LogRegularModels.spec A₀, ⟨subset_rfl, fun R' h => ⟨A₀, hA₀, h, subset_rfl⟩⟩, hRA, fun _ _ => List.Forall₂.nil⟩
  | @cons m p M l' hmp _ ih =>
      obtain ⟨U, hU, hRU, hall⟩ := ih
      obtain ⟨i, rfl, R₀, hR₀, hdom⟩ := hmp
      have hR₀V : R₀ ∈ V := ((m.chart i).2.1) hR₀
      have hloc := isLocalSubalgebra_of_mem hB hV hv hR
      have hRR₀ : R = R₀ := hV.dom_eq hv hR hR₀V hloc ⟨le_rfl, subset_rfl⟩ hdom
      subst hRR₀
      have hopen : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.spec (m.A i)) (Desingularization.LogRegularModels.spec (m.A i)) :=
        ⟨subset_rfl, fun R' h => ⟨m.A i, (m.chart i).1, h, subset_rfl⟩⟩
      refine ⟨U ∩ Desingularization.LogRegularModels.spec (m.A i), hV.inter hU hopen, ⟨hRU, hR₀⟩, fun R' hR' => ?_⟩
      exact List.Forall₂.cons ⟨i, rfl, R', hR'.2, ⟨le_rfl, subset_rfl⟩⟩ (hall R' hR'.1)

theorem isIdealSheaf_stableHull (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hA : CoeffSpanProperties k) (hC : PresentationChainWordProperties k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}
    {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hv : Desingularization.LogRegularModels.IsNormalVariety V) (hinv : F.G.IsCoveredByInvariantCharts V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J) :
    Desingularization.LogRegularModels.IsCoherentIdeal V (stableHull c J) := by
  apply hI.loc
  intro R hR
  obtain ⟨l, hl⟩ := hC.word_ex c hv hR
  obtain ⟨l', rfl, hfa⟩ := hl
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hV.pt hv hR
  obtain ⟨S₀, -, hS₀A, ⟨f₀, hf₀, hf₀0⟩, hJS₀⟩ := hJ A₀ hA₀ hA₀V
  obtain ⟨U, hU, hRU, hall⟩ := exists_isOpenIn_forall_presentationsAt hB hV hv hR hA₀ hRA₀ c.M l' hfa
  obtain ⟨A', hA', hRA', hA'U⟩ := hU.2 R hRU
  have hwd : ∀ R' ∈ Desingularization.LogRegularModels.spec A', c.IsPresentationWordAt R' (c.tor :: l') := fun R' h => ⟨l', rfl, hall R' (hA'U h)⟩
  have hV' : ∀ R' ∈ Desingularization.LogRegularModels.spec A', R' ∈ V := fun R' h => hA₀V (hU.1 (hA'U h))
  have hA₀' : ∀ R' ∈ Desingularization.LogRegularModels.spec A', R' ∈ Desingularization.LogRegularModels.spec A₀ := fun R' h => hU.1 (hA'U h)
  set W := composeList (c.tor :: l') with hWdef
  obtain ⟨τ, hτ, -⟩ := hA.word_hom (c.tor :: l')
  have hfun : W.τ = ⇑τ := funext fun f => (hτ f).symm
  have hkeep : ∀ R' ∈ Desingularization.LogRegularModels.spec A', PreservesCoeffs W.τ R' := fun R' h =>
    preservesCoeffs_composeList hA hC c hv hinv (hV' R' h) (hwd R' h)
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
    · apply spanIn_subset_of_le le_rfl
      intro x hx
      have hx' : x ∈ Desingularization.LogRegularModels.spanIn A' T := by rw [hTspan]; exact subset_spanIn hx
      exact spanIn_subset_of_le hle subset_spanIn hx'
    · apply spanIn_subset_of_le le_rfl
      intro x hx
      exact spanIn_subset_of_le hle subset_spanIn (hTspan ▸ subset_spanIn hx)
  · by_contra hcon
    push_neg at hcon
    have h0 : coeff 0 (W.τ f₀) ∈ Desingularization.LogRegularModels.spanIn A' T := by rw [hTspan]; exact subset_spanIn (coeff_mem_coeffSet hf₀ 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, isDeformation_composeList hA] at h0
    have hbot : Submodule.span A' T = ⊥ := Submodule.span_eq_bot.2 hcon
    have h0' : f₀ ∈ Submodule.span A' T := h0
    rw [hbot, Submodule.mem_bot] at h0'
    exact hf₀0 h0'
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_isStrictlyStable_hull (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hA : CoeffSpanProperties k) (hC : PresentationChainWordProperties k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {J}, Desingularization.LogRegularModels.IsNormalVariety V → F.G.IsCoveredByInvariantCharts V → Desingularization.LogRegularModels.IsCoherentIdeal V J → ∃ Jst, IsStrictlyStable c V Jst ∧
    (∀ R ∈ V, J R ⊆ Jst R ∧ ∀ l, c.IsPresentationWordAt R l → Jst R = coeffSpan R (composeList l).τ (J R)) ∧
    ∀ R ∈ V, ∀ S (I : Set K), IsLocalSubalgebra S → Desingularization.LogRegularModels.Dominates S R → (∀ p, IsMember c S p → PreservesCoeffs p.τ (Desingularization.LogRegularModels.spanIn S I)) →
      J R ⊆ Desingularization.LogRegularModels.spanIn S I → Jst R ⊆ Desingularization.LogRegularModels.spanIn S I := by
  intro K _ _ j F V c J hv hinv hJ
  refine ⟨stableHull c J, ⟨isIdealSheaf_stableHull hB hV hI hA hC c hv hinv hJ, fun R hR p hp => preservesCoeffs_stableHull hA hC c J hv hinv hR hp⟩,
    fun R hR => ⟨?_, fun l hl => stableHull_eq_coeffSpan hC c J hv hinv hR hl⟩, ?_⟩
  · obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    exact hA.subset_coeffSpan (isDeformation_composeList hA l)
  · intro R hR S I hS hdom hkS hJI
    obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    have hWk : PreservesCoeffs (composeList l).τ (Desingularization.LogRegularModels.spanIn S I) :=
      hA.word_keeps l (Submodule.zero_mem _) (fun p hp =>
        hkS p (isMember_of_le hB c hS hdom.1 ((hC.word_ok c hR hl).1 p hp)))
    apply spanIn_subset_of_le hdom.1
    rintro g ⟨f, hf, d, rfl⟩
    exact hWk f (hJI hf) d

end Desingularization.SemistableReduction.BallFamilies.StableHull
