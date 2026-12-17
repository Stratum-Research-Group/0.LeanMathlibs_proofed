import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalGenerators
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnFiniteChartCover
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_eq_spanIn_of_forall_mem_spec (hB : SubalgebraSpecProperties k) (hId : IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {J : IdealSheaf k K}
    {B : Subalgebra k K} (hBW : spec B ⊆ W) {S : Set K} (hg : ∀ R ∈ spec B, J R = spanIn R S)
    {T : Subalgebra k K} (hT : IsLocalSubalgebra T) (hBT : B ≤ T) : pullback W J T = spanIn T S := by
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre hT hBT
  rw [hId.pull_at hW (hBW hR) hT hdom, hg R hR, spanIn_spanIn_of_le hdom.1]

theorem isGeneratedOn_sumIdeal {r : ℕ} {E : Fin r → IdealSheaf k K} {O : Subalgebra k K} {x : Fin r → K} (hx : ∀ i, x i ∈ O)
    (hE : ∀ i, IsGeneratedOn O (E i) {x i}) : IsGeneratedOn O (sumIdeal E) (Set.range x) := by
  refine ⟨Set.range_subset_iff.2 hx, fun R hR => ?_⟩
  show spanIn R (⋃ i, E i R) = _
  apply Set.Subset.antisymm
  · apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset_spanIn_of_le le_rfl
    refine Set.iUnion_subset fun i => ?_
    rw [(hE i).2 R hR]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset_spanIn_of_le le_rfl (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨i, rfl⟩))
  · apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.spanIn_subset_spanIn_of_le le_rfl
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span (Set.mem_iUnion.2 ⟨i, ?_⟩)
    rw [(hE i).2 R hR]
    exact Submodule.subset_span rfl

end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def gluedIdeal (A : LocalizedFrame k) {ξ : Subalgebra k A.K} {r : ℕ} (E : Fin r → IdealSheaf k A.K) {K' : Type u} [Field K'] [Algebra k K']
    (F' : TorusVarietyWithBoundary k K' A.j) (ρ : ξ →ₐ[k] K') (a : IdealSheaf k K') (s d e : ℕ) : IdealSheaf k A.K :=
  mulSumPowIdeal (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d)))) (sumIdeal E) (closureIdeal ξ) e (2 * e)

set_option maxHeartbeats 800000 in
theorem isSimpleNormalCrossingsAt_normalizedBlowup_gluedIdeal_of_chart (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) (hId : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hRB : ClosureNormalizationProperties k) (hCS : SncOnChartAfterBlowup k)
    {A : LocalizedFrame k} {ξ : Subalgebra k A.K} {r c : ℕ} {E : Fin r → IdealSheaf k A.K} {φ σ : IdealSheaf k A.K}
    {K' : Type u} [Field K'] [Algebra k K'] {F' : TorusVarietyWithBoundary k K' A.j} {c' : PresentationChain F' F'.X} {ρ : ξ →ₐ[k] K'}
    {a : IdealSheaf k K'} (hS : StratumHypotheses A ξ r c E φ σ) (hR : IsRestrictionToClosure A.F F' A.c c' ρ φ) (ha : F'.IsAdmissibleIdeal F'.X a)
    (hsnc : ∀ T ∈ normalizedBlowup F'.X a, IsSimpleNormalCrossingsAt (pullback F'.X F'.π) T)
    (hc : c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGenerators ξ y ∧ (∀ T ∈ normalizedBlowup F'.X a, IsPrincipalAt (pullback F'.X (minorsIdeal A.space ρ y)) T) ∧
      IsCoherentIdeal F'.X (minorsIdeal A.space ρ y) ∧ ∀ O, GlobalPresentations.IsAffineChart O → spec O ⊆ A.space → O ≤ ξ →
      IsGeneratedOn (GlobalPresentations.normalization (residueImage ρ O)) (minorsIdeal A.space ρ y) (mulInverseIdeal (GlobalPresentations.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))))
    {O : Subalgebra k A.K} (hO : GlobalPresentations.IsAffineChart O) (hOX : spec O ⊆ A.space) (hOξ : O ≤ ξ) {φ₀ p : A.K}
    (hφ₀O : φ₀ ∈ O) (hpO : p ∈ O) (x : Fin r → A.K) (hxO : ∀ i, x i ∈ O) (gφ : IsGeneratedOn O φ {φ₀})
    (gπ : IsGeneratedOn O A.F.π {p}) (gE : ∀ i, IsGeneratedOn O (E i) {x i}) :
    ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ R ∈ normalizedBlowup A.space (gluedIdeal A E F' ρ a s d e),
      O ≤ R → R ≤ ξ → IsSimpleNormalCrossingsAt A.boundaryIdeal R := by
  have RB := hRB A.space ξ ρ A.F.var hS.mem hR.res
  obtain ⟨hξO, hNc, hNspec, hNgen⟩ := RB.2.2.2.1 O hO hOX hOξ
  have hNX : spec (GlobalPresentations.normalization (residueImage ρ O)) ⊆ F'.X := fun R' hR' => by
    rw [hR.X_eq]; exact ((hNspec R').1 hR').1
  set φ' : ξ := ⟨φ₀, hOξ hφ₀O⟩ with hφ'
  have hU : IsUnitIn ξ φ₀ := isUnitIn_of_one_mem_spanIn (hOξ hφ₀O) (by rw [← gφ.2 ξ hξO]; exact hS.unit)
  have hρ0 : ρ φ' ≠ 0 := fun h => (hR.res.2 φ').1 h hU
  have hπN : ∀ R' ∈ spec (GlobalPresentations.normalization (residueImage ρ O)), F'.π R' = spanIn R' {ρ φ'} := by
    intro R' hR'
    rw [hR.π_eq R' (hNX hR'), (hNgen φ {φ₀} gφ).2 R' hR']
    congr 1; ext z; constructor
    · rintro ⟨f, hf, rfl⟩
      have : f = φ' := Subtype.ext hf
      rw [this]; rfl
    · intro hz; rw [Set.mem_singleton_iff.1 hz]; exact ⟨φ', rfl, rfl⟩
  obtain ⟨S, hSf, hSN, -, haS⟩ := ha.1 _ hNc hNX
  have hrad : ρ φ' ∈ radicalIn (GlobalPresentations.normalization (residueImage ρ O)) S := by
    refine mem_radical_of_forall_mem_spec hB hSN fun R' hR' => ?_
    rw [← haS R' hR']
    apply ha.2.2 R' (hNX hR')
    rw [hId.pull_self F'.var F'.idl (hNX hR'), hπN R' hR']
    exact Submodule.subset_span rfl
  have hbl : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (GlobalPresentations.normalization (residueImage ρ O)) S a₀),
      T ∈ normalizedBlowup F'.X a ∧ GlobalPresentations.normalization (residueImage ρ O) ≤ T ∧ IsLocalSubalgebra T := fun a₀ ha₀ hne T hT =>
    ⟨((hN.charts F'.var hNX ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).1,
      ((hN.charts F'.var hNX ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).2, (hB.spec_iff.1 hT).1⟩
  have hsncN : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ spec (normalizedBlowupChart (GlobalPresentations.normalization (residueImage ρ O)) S a₀),
      IsSimpleNormalCrossingsAt (fun _ => {ρ φ'}) T := by
    intro a₀ ha₀ hne T hT
    obtain ⟨hTn, hNormLe, hTl⟩ := hbl a₀ ha₀ hne T hT
    refine isSimpleNormalCrossingsAt_of_radicalIn_eq ?_ (hsnc T hTn)
    rw [pullback_eq_spanIn_of_forall_mem_spec hB hId F'.var hNX hπN hTl hNormLe, radical_spanIn]
  have hdel : c = 0 ∨ (r = 0 ∧ ∃ y : Fin c → A.K, IsMinimalGenerators ξ y ∧ ∀ a₀ ∈ S, a₀ ≠ 0 →
      ∀ T ∈ spec (normalizedBlowupChart (GlobalPresentations.normalization (residueImage ρ O)) S a₀), ∃ g, g ≠ 0 ∧
        spanIn T (mulInverseIdeal (GlobalPresentations.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) = spanIn T {g}) := by
    rcases hc with hc0 | ⟨y, hy, hpr, hidl, hgen⟩
    · exact Or.inl hc0
    rcases hS.rc with hc0 | hr0
    · exact Or.inl hc0
    refine Or.inr ⟨hr0, y, hy, fun a₀ ha₀ hne T hT => ?_⟩
    obtain ⟨hTn, hNormLe, hTl⟩ := hbl a₀ ha₀ hne T hT
    obtain ⟨g, hg⟩ := hpr T hTn
    have e := pullback_eq_spanIn_of_forall_mem_spec hB hId F'.var hNX (hgen O hO hOX hOξ).2 hTl hNormLe
    refine ⟨g, ?_, e.symm.trans hg⟩
    rintro rfl
    obtain ⟨S', -, -, ⟨f, hfS', hf0⟩, hS'g⟩ := hidl _ hNc hNX
    obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hB.centre hTl hNormLe
    have hf : f ∈ pullback F'.X (minorsIdeal A.space ρ y) T := by
      rw [hId.pull_at F'.var (hNX hR') hTl hdom, hS'g R' hR']
      exact Submodule.subset_span (Submodule.subset_span hfS')
    rw [hg] at hf
    exact hf0 (eq_zero_of_mem_spanIn_zero hf)
  have hcut : ∀ R ∈ spec O, R ≤ ξ → IsUnitIn R ((φ' : ξ) : A.K) →
      TransverseCutWithBoundaryIdeals (fun _ => {p}) ξ R (fun i R => spanIn R {x i}) c := by
    intro R hR hRξ hUR
    refine isCutOutByBoundaryDivisors_congr ?_ (fun i => (gE i).2 R hR) (hS.cut R (hOX hR) hRξ ?_)
    · show radicalIn R (A.F.π R) = radicalIn R {p}
      rw [gπ.2 R hR, radical_spanIn]
    · rw [gφ.2 R hR]; exact one_mem_spanIn_of_isUnitIn hUR
  have hpR : ∀ R ∈ spec O, p ∈ A.F.π R := fun R hR => by
    rw [gπ.2 R hR]; exact Submodule.subset_span rfl
  have hpφ : p ∈ radicalIn O {φ₀} := by
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 hφ₀O) fun R hR => ?_
    rw [← gφ.2 R hR]
    apply hS.phi.1.1.2.2 R (hOX hR)
    rw [hId.pull_self A.F.var A.F.idl (hOX hR)]
    exact hpR R hR
  have hpx : ∀ i, p ∈ radicalIn O {x i} := fun i => by
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 (hxO i)) fun R hR => ?_
    rw [← (gE i).2 R hR]
    apply (hS.E_st i).1.1.2.2 R (hOX hR)
    rw [hId.pull_self A.F.var A.F.idl (hOX hR)]
    exact hpR R hR
  obtain ⟨s₀, d₀, H⟩ := hCS O ξ ρ r c x φ' p S hO hξO hR.res hφ₀O hU hxO hpO hpφ hpx hcut hSf hSN hrad
    hsncN hdel
  refine ⟨s₀, d₀, fun s hs d hd => ?_⟩
  obtain ⟨e₀, He⟩ := H s hs d hd
  refine ⟨e₀, fun e he R hRn hOR hRξ => ?_⟩
  have hJ' : IsCoherentIdeal (restrictSpace A.space ρ) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d))) := by
    rw [← hR.X_eq]
    exact hI.idl (hId.ops ((hId.ops F'.idl F'.idl).2.2.1 s) ((hId.ops ha.1 ha.1).2.2.1 d)).1
  have gpre := isGeneratedOn_preimageIdeal_chartPreimagePowIdeal hB hI hRB A.F.var hS.mem hR.res hJ' hO hOX hOξ φ' hρ0 hπN haS
  have gcl : GeneratedOnChart O (closureIdeal ξ) (closureIdeal ξ) := isGeneratedOn_closureIdeal hId A.F.var hS.mem hS.ne hO hOX hOξ hξO
  have gJ := isGeneratedOn_of_rel (generatedOnChart_mulSumPowIdeal (generatedOnChart_of_isGeneratedOn gpre) (generatedOnChart_of_isGeneratedOn (isGeneratedOn_sumIdeal hxO gE))
    gcl e (2 * e))
  obtain ⟨g, hgJ, hg0, hRg⟩ := (hN.charts A.F.var hOX gJ).1 ⟨hRn, hOR⟩
  have hsncR := He e he g hg0 R hgJ hRg hRξ
  refine isSimpleNormalCrossingsAt_of_radicalIn_eq ?_ hsncR
  show radicalIn R {p} = radicalIn R (pullback A.F.X A.F.π R)
  rw [pullback_eq_spanIn_of_forall_mem_spec hB hId A.F.var hOX gπ.2 (hB.spec_iff.1 hRg).1 hOR, radical_spanIn]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncOnFiniteChartCover
