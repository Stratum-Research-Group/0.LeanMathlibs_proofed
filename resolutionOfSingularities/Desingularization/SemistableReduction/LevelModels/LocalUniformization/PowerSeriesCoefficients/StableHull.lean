import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StableGenericTranslates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StableHull
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def stableHull {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) (J : IdealSheaf vk K) : IdealSheaf vk K :=
  fun R => {f | ∃ l, c.IsPresentationWordAt R l ∧ f ∈ coeffSpan R (expansionOfList l).τ (J R)}

theorem isDeformationMap_expansionOfList (hA : CoeffSpanProperties vk) (l : List (LocalPresentation vk K)) : IsDeformationMap (expansionOfList l).τ := by
  obtain ⟨τ, hτ, hm⟩ := hA.word_hom l
  intro f
  rw [← hτ f]
  exact hm f

theorem coeff_mem_coeffSet {σ : Type} {τ : K → MvPowerSeries σ K} {I : Set K} {f : K} (hf : f ∈ I) (d : σ →₀ ℕ) :
    coeff d (τ f) ∈ coeffSet τ I :=
  ⟨f, hf, d, rfl⟩

theorem span_subset_span_of_le {R S : Subalgebra vk.integer K} {X Y : Set K} (hRS : R ≤ S) (h : X ⊆ span S Y) :
    span R X ⊆ span S Y := by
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

theorem mapsCoeffsInto_expansionOfList (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V)
    (hv : IsSeparatedVariety V) (hinv : F.G.IsCoveredByHomogeneousCharts V) {R : Subalgebra vk.integer K} (hR : R ∈ V) {l : List (LocalPresentation vk K)}
    (hl : c.IsPresentationWordAt R l) : MapsCoeffsInto (expansionOfList l).τ R :=
  hA.word_keeps l R.zero_mem (fun p hp => (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl).1 p hp)).1)

theorem stableHull_eq_coeffSpan (hC : ChainProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) (J : IdealSheaf vk K)
    (hv : IsSeparatedVariety V) (hinv : F.G.IsCoveredByHomogeneousCharts V) {R : Subalgebra vk.integer K} (hR : R ∈ V) {l : List (LocalPresentation vk K)}
    (hl : c.IsPresentationWordAt R l) : stableHull c J R = coeffSpan R (expansionOfList l).τ (J R) := by
  have hk : ∀ {l'}, c.IsPresentationWordAt R l' → ∀ p ∈ l', MapsCoeffsInto p.τ R := fun hl' p hp =>
    (hC.mapsCoeffsInto_of_isMember c hv hinv hR ((hC.word_ok c hR hl').1 p hp)).1
  ext f
  constructor
  · rintro ⟨l', hl', hf⟩
    rwa [hC.wordAt_eq c hv hR le_rfl (hk hl') (hk hl) hl' hl (J R)] at hf
  · intro hf
    exact ⟨l, hl, hf⟩

theorem mapsCoeffsInto_stableHull (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V)
    (J : IdealSheaf vk K) (hv : IsSeparatedVariety V) (hinv : F.G.IsCoveredByHomogeneousCharts V) {R : Subalgebra vk.integer K} (hR : R ∈ V) {p : LocalPresentation vk K}
    (hp : IsMember c R p) : MapsCoeffsInto p.τ (stableHull c J R) := by
  obtain ⟨l, hl, hpl⟩ := hC.word_with c hv hR hp
  rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
  intro f hf d
  have hok := hC.word_ok c hR hl
  have hD := (hA.coeffSpan_expansionOfList (R := R) (I := J R) l (fun q hq => hC.mapsCoeffsInto_of_isMember c hv hinv hR (hok.1 q hq)) hok.2.1 p hpl).1
  exact hD (subset_span (coeff_mem_coeffSet hf d))

theorem exists_isOpenSubspace_forall₂_presentationsAt (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {V : ModelSpace vk K} (hv : IsSeparatedVariety V)
    {R : Subalgebra vk.integer K} (hR : R ∈ V) {A₀ : Subalgebra vk.integer K} (hA₀ : GlobalPrincipalization.IsAffineChart A₀) (hRA : R ∈ spec A₀) :
    ∀ (M : List (PresentationFamily V)) (l' : List (LocalPresentation vk K)), List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) M l' →
    ∃ U : ModelSpace vk K, IsOpenSubspace U (spec A₀) ∧ R ∈ U ∧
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
      have hopen : IsOpenSubspace (spec (m.A i)) (spec (m.A i)) :=
        ⟨subset_rfl, fun R' h => ⟨m.A i, (m.chart i).1, h, subset_rfl⟩⟩
      refine ⟨U ∩ spec (m.A i), hV.inter hU hopen, ⟨hRU, hR₀⟩, fun R' hR' => ?_⟩
      exact List.Forall₂.cons ⟨i, rfl, R', hR'.2, ⟨le_rfl, subset_rfl⟩⟩ (hall R' hR'.1)

theorem exists_finite_span_eq_span_coeffSet (hL : CoeffSpanFGOfFiniteLevel vk) {σ : Type} {A' : Subalgebra vk.integer K} (hA' : GlobalPrincipalization.IsAffineChart A') (W : PowerSeriesHom vk K σ)
    (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑W) {S₀ : Set K} (hS₀ : S₀.Finite) (hco : coeffSet W S₀ ⊆ A') :
    ∃ T' : Set K, T'.Finite ∧ span A' T' = span A' (coeffSet W S₀) := by
  have h : ∀ s ∈ S₀, ∃ T' : Set K, T'.Finite ∧ span A' T' = span A' (Set.range fun d => coeff d (W s)) :=
    fun s hs => hL (Or.inr hA') (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.moveOfLevelMapsToFiniteLevel_of_discretelyValuedBase vk W hlev s) (fun d => hco ⟨s, hs, d, rfl⟩)
  choose! T hTf hT using h
  refine ⟨⋃ s ∈ S₀, T s, hS₀.biUnion hTf, Set.Subset.antisymm ?_ ?_⟩
  · apply span_subset_span_of_le le_rfl
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    have h1 : x ∈ span A' (Set.range fun d => coeff d (W s)) := by rw [← hT s hs]; exact subset_span hxs
    exact span_mono (by rintro _ ⟨d, rfl⟩; exact ⟨s, hs, d, rfl⟩) h1
  · apply span_subset_span_of_le le_rfl
    rintro _ ⟨s, hs, d, rfl⟩
    have h1 : coeff d (W s) ∈ span A' (T s) := by rw [hT s hs]; exact subset_span ⟨d, rfl⟩
    exact span_mono (fun y hy => Set.mem_iUnion₂.2 ⟨s, hs, hy⟩) h1

theorem isCoherentIdealSheaf_stableHull (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) {j} {F : EquivariantVarietyWithBoundary vk K j}
    {V : ModelSpace vk K} (c : PresentationChain F V) {J : IdealSheaf vk K} (hv : IsSeparatedVariety V) (hinv : F.G.IsCoveredByHomogeneousCharts V) (hJ : IsCoherentIdealSheaf V J) :
    IsCoherentIdealSheaf V (stableHull c J) := by
  apply hI.loc
  intro R hR
  obtain ⟨l, hl⟩ := hC.word_ex c hv hR
  obtain ⟨l', rfl, hfa⟩ := hl
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hV.pt hv hR
  obtain ⟨S₀, hS₀f, hS₀A, ⟨f₀, hf₀, hf₀0⟩, hJS₀⟩ := hJ A₀ hA₀ hA₀V
  obtain ⟨U, hU, hRU, hall⟩ := exists_isOpenSubspace_forall₂_presentationsAt hB hV hv hR hA₀ hRA₀ c.M l' hfa
  obtain ⟨A', hA', hRA', hA'U⟩ := hU.2 R hRU
  have hwd : ∀ R' ∈ spec A', c.IsPresentationWordAt R' (c.tor :: l') := fun R' h => ⟨l', rfl, hall R' (hA'U h)⟩
  have hV' : ∀ R' ∈ spec A', R' ∈ V := fun R' h => hA₀V (hU.1 (hA'U h))
  have hA₀' : ∀ R' ∈ spec A', R' ∈ spec A₀ := fun R' h => hU.1 (hA'U h)
  set W := expansionOfList (c.tor :: l') with hWdef
  obtain ⟨τ, hτ, -⟩ := hA.word_hom (c.tor :: l')
  have hfun : W.τ = ⇑τ := funext fun f => (hτ f).symm
  have hkeep : ∀ R' ∈ spec A', MapsCoeffsInto W.τ R' := fun R' h =>
    mapsCoeffsInto_expansionOfList hA hC c hv hinv (hV' R' h) (hwd R' h)
  have hcoA : coeffSet W.τ S₀ ⊆ A' := by
    rintro g ⟨s, hs, d, rfl⟩
    refine (hB.mem_local).2 fun R' h => ?_
    exact hkeep R' h s (le_of_mem_spec hB (hA₀' R' h) (hS₀A hs)) d
  have hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := by rw [← hfun]; exact GaussNorms.mapsFieldOfDefinitionToPowerSeries_expansionOfList hC c hR (hwd R hRA')
  have hfg : ∃ T' : Set K, T'.Finite ∧ span A' T' = span A' (coeffSet W.τ S₀) := by
    rw [hfun]; exact exists_finite_span_eq_span_coeffSet hL hA' τ hlev hS₀f (by rw [← hfun]; exact hcoA)
  obtain ⟨T, hTsub, hTfin, hTspan⟩ := hB.fin_span hfg hcoA
  have hTA : T ⊆ A' := hTsub.trans hcoA
  refine ⟨A', T, hA', hRA', hTfin, ⟨hTA, fun R' h => ?_⟩, ?_⟩
  · have hle : A' ≤ R' := le_of_mem_spec hB h
    rw [stableHull_eq_coeffSpan hC c J hv hinv (hV' R' h) (hwd R' h), hJS₀ R' (hA₀' R' h), hfun]
    rw [(hA.coeffSpan_spanIn τ (hfun ▸ hkeep R' h) (le_refl R')).1, ← hfun]
    apply Set.Subset.antisymm
    · apply span_subset_span_of_le le_rfl
      intro x hx
      have hx' : x ∈ span A' T := by rw [hTspan]; exact subset_span hx
      exact span_subset_span_of_le hle subset_span hx'
    · apply span_subset_span_of_le le_rfl
      intro x hx
      exact span_subset_span_of_le hle subset_span (hTspan ▸ subset_span hx)
  · by_contra hcon
    push_neg at hcon
    have h0 : coeff 0 (W.τ f₀) ∈ span A' T := by rw [hTspan]; exact subset_span (coeff_mem_coeffSet hf₀ 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, isDeformationMap_expansionOfList hA] at h0
    have hbot : Submodule.span A' T = ⊥ := Submodule.span_eq_bot.2 hcon
    have h0' : f₀ ∈ Submodule.span A' T := h0
    rw [hbot, Submodule.mem_bot] at h0'
    exact hf₀0 h0'
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_minimal_isStrictlyStable_superset (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {J}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsCoherentIdealSheaf V J → ∃ Jst, IsStrictlyStable c V Jst ∧
    (∀ R ∈ V, J R ⊆ Jst R ∧ ∀ l, c.IsPresentationWordAt R l → Jst R = coeffSpan R (expansionOfList l).τ (J R)) ∧
    ∀ R ∈ V, ∀ S (I : Set K), IsLocalSubalgebra S → Dominates S R → (∀ p, IsMember c S p → MapsCoeffsInto p.τ (span S I)) →
      J R ⊆ span S I → Jst R ⊆ span S I := by
  intro K _ _ j F V c J hv hinv hJ
  refine ⟨stableHull c J, ⟨isCoherentIdealSheaf_stableHull hB hV hI hA hC hL c hv hinv hJ, fun R hR p hp => mapsCoeffsInto_stableHull hA hC c J hv hinv hR hp⟩,
    fun R hR => ⟨?_, fun l hl => stableHull_eq_coeffSpan hC c J hv hinv hR hl⟩, ?_⟩
  · obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    exact hA.subset_coeffSpan (isDeformationMap_expansionOfList hA l)
  · intro R hR S I hS hdom hkS hJI
    obtain ⟨l, hl⟩ := hC.word_ex c hv hR
    rw [stableHull_eq_coeffSpan hC c J hv hinv hR hl]
    have hWk : MapsCoeffsInto (expansionOfList l).τ (span S I) :=
      hA.word_keeps l (Submodule.zero_mem _) (fun p hp =>
        hkS p (isMember_of_le hB c hS hdom.1 ((hC.word_ok c hR hl).1 p hp)))
    apply span_subset_span_of_le hdom.1
    rintro g ⟨f, hf, d, rfl⟩
    exact hWk f (hJI hf) d

theorem radical_mono {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I J : Set K} (h : I ⊆ J) : radical R I ⊆ radical R J := by
  rintro f ⟨hf, n, hn⟩
  exact (show f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ span R J from ⟨hf, n, span_mono h hn⟩)

theorem subset_radical {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {I : Set K} (hI : I ⊆ R) : I ⊆ radical R I := by
  intro f hf
  exact (show f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ span R I from ⟨hI hf, 1, by rw [pow_one]; exact subset_span hf⟩)

theorem span_span {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {S : Set K} : span R (span R S) = span R S := by
  unfold span; rw [Submodule.span_eq]

theorem exists_isStrictlyStable_radical_eq (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) (hK : CoeffPreservationProperties vk)
    {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) (hv : IsSeparatedVariety V)
    (hinv : F.G.IsCoveredByHomogeneousCharts V) {J₀ Z : IdealSheaf vk K} (hJ₀ : IsCoherentIdealSheaf V J₀) (hrad₀ : ∀ R ∈ V, radical R (J₀ R) = Z R)
    (hkZ : ∀ R ∈ V, ∀ p, IsMember c R p → MapsCoeffsInto p.τ (Z R)) : ∃ J, IsStrictlyStable c V J ∧ ∀ R ∈ V, radical R (J R) = Z R := by
  obtain ⟨Jst, hst, hsub, hmin⟩ := exists_minimal_isStrictlyStable_superset vk hB hV hI hA hC hL c hv hinv hJ₀
  refine ⟨Jst, hst, fun R hR => ?_⟩
  have hZR : Z R = radical R (J₀ R) := (hrad₀ R hR).symm
  have hJ₀R : J₀ R ⊆ R := (hI.at_pt (isOpenSubspace_self hV hv) hJ₀ hR).1
  apply Set.Subset.antisymm
  · rintro f ⟨hf, n, hn⟩
    have hle : Jst R ⊆ span R (Z R) := by
      refine hmin R hR R (Z R) (isLocalSubalgebra_of_mem hB hV hv hR) ⟨le_rfl, subset_rfl⟩ (fun p hp => ?_) ?_
      · intro g hg d
        exact hK.kspan p.τ (hC.mapsCoeffsInto_of_isMember c hv hinv hR hp).1 (fun f hf d => subset_span (hkZ R hR p hp f hf d)) g hg d
      · exact fun g hg => subset_span (by rw [hZR]; exact subset_radical vk hJ₀R hg)
    have hn' : f ^ n ∈ span R (radical R (J₀ R)) := by
      rw [← hZR, ← span_span vk]; exact span_mono hle hn
    have hops := (hI.ops hJ₀ hJ₀).2.2.2.1 R hR
    simp only [radicalIdeal] at hops
    rw [hZR, ← hops]
    exact (show f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ span R (radical R (J₀ R)) from ⟨hf, n, hn'⟩)
  · rw [hZR]; exact radical_mono vk (hsub R hR).1

theorem isInvariantPoint_iff_exists_isStrictlyStable (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) (hK : CoeffPreservationProperties vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {ξ}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → ξ ∈ V → ξ ≠ ⊤ →
    (IsInvariantPoint c ξ ↔ ∃ J, IsStrictlyStable c V J ∧ ∀ R ∈ V, radical R (J R) = SemistableBlowups.closureIdeal ξ R) := by
  intro K _ _ j F V c ξ hv hinv hξ htop
  constructor
  · intro h
    obtain ⟨⟨J₀, hJ₀, hrad₀⟩, -⟩ := hI.closure hv hξ htop
    refine exists_isStrictlyStable_radical_eq vk hB hV hI hA hC hL hK c hv hinv (Z := SemistableBlowups.closureIdeal ξ) hJ₀ hrad₀ fun R hR p hp f hf d => ?_
    simp only [SemistableBlowups.closureIdeal, Set.mem_setOf_eq] at hf ⊢
    have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hR hp).1
    exact ⟨hk f hf.1 d, fun hle => h p (isMember_of_le hB c (isLocalSubalgebra_of_mem hB hV hv hξ) hle hp) f (hf.2 hle) d⟩
  · rintro ⟨J, hJ, hrad⟩ p hp
    have hξe : radical ξ (J ξ) = nonunitsIn ξ := by
      rw [hrad ξ hξ]; ext f; simp only [SemistableBlowups.closureIdeal, Set.mem_setOf_eq]
      exact ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩
    have hat := hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hξ
    have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hξ hp).1
    rw [← hξe]
    exact hK.krad p.τ hk hat.1 fun g hg d => subset_radical vk hat.1 (hJ.2 ξ hξ p hp g hg d)

theorem exists_isStrictlyStable_radical_eq_complementIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hA : CoeffSpanProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk) (hC : ChainProperties vk) (hL : CoeffSpanFGOfFiniteLevel vk) :
    ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {U}, IsSeparatedVariety V → F.G.IsCoveredByHomogeneousCharts V → IsOpenSubspace U V → U.Nonempty →
    (∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ U → z ∈ U) →
    (∃ J, IsStrictlyStable c V J ∧ F.G.IsHomogeneousIdeal V J ∧ ∀ R ∈ V, radical R (J R) = complementIdeal V U R) ∧ F.G.IsCoveredByHomogeneousCharts U := by
  intro K _ _ j F V c U hv hinv hU hne hgen
  have hc := hI.compl hv hU hne
  obtain ⟨J₀, hJ₀, hrad₀⟩ := hc.1
  have hone : ∀ R ∈ V, (1 : K) ∈ complementIdeal V U R ↔ R ∈ U := hc.2.1
  have hkeep : ∀ R ∈ V, ∀ p, IsMember c R p → MapsCoeffsInto p.τ (complementIdeal V U R) := by
    intro R hR p hp f hf d
    simp only [complementIdeal, Set.mem_setOf_eq] at hf ⊢
    obtain ⟨hfR, hf'⟩ := hf
    have hk := (hC.mapsCoeffsInto_of_isMember c hv hinv hR hp).1
    refine ⟨hk f hfR d, fun R' hR' hle hnot => ?_⟩
    have hloc' := isLocalSubalgebra_of_mem hB hV hv hR'
    have hp' := isMember_of_le hB c hloc' hle hp
    have hk' := (hC.mapsCoeffsInto_of_isMember c hv hinv hR' hp').1
    obtain ⟨ξ, hξ⟩ := hK.exists_isGenericTranslate p.τ p.id0 p.lev (isPoint_of_mem hV hv hR') hk'
    have hξV := (hV.gen hv hR').1 hξ.1
    have hξU : ξ ∉ U := fun h => hnot (hgen R' hR' p hp' ξ hξ h)
    have hfξ := hf' ξ hξV.1 (hle.trans hξV.2) hξU
    exact ⟨hk' f (hle hfR) d, fun hu => hfξ.2 ((hξ.2 f (hle hfR)).2 ⟨d, hu⟩)⟩
  obtain ⟨J, hJ, hJrad⟩ := exists_isStrictlyStable_radical_eq vk hB hV hI hA hC hL hK c hv hinv (Z := complementIdeal V U) hJ₀ hrad₀ hkeep
  have hinvJ : F.G.IsHomogeneousIdeal V J := (hT.invIdl_iff c.isTor hinv hJ.1).2 (fun R hR => hJ.2 R hR c.tor (Or.inl rfl))
  refine ⟨⟨J, hJ, hinvJ, hJrad⟩, ?_⟩
  have h3 : F.G.IsCoveredByHomogeneousCharts {R ∈ V | (1 : K) ∈ J R} := (hI.unit_open (isOpenSubspace_self hV hv) hJ.1).2.2 F.G hinv hinvJ
  have heq : {R ∈ V | (1 : K) ∈ J R} = U := by
    ext R
    constructor
    · rintro ⟨hR, h1⟩
      have h1' : (1 : K) ∈ complementIdeal V U R := by
        rw [← hJrad R hR]
        exact subset_radical vk (hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hR).1 h1
      exact (hone R hR).1 h1'
    · intro hRU
      have hR := hU.1 hRU
      have h1 : (1 : K) ∈ radical R (J R) := by rw [hJrad R hR]; exact (hone R hR).2 hRU
      obtain ⟨-, n, hn⟩ := h1
      rw [one_pow, (hI.at_pt (isOpenSubspace_self hV hv) hJ.1 hR).2.1] at hn
      exact ⟨hR, hn⟩
  rwa [heq] at h3

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.StableHull
