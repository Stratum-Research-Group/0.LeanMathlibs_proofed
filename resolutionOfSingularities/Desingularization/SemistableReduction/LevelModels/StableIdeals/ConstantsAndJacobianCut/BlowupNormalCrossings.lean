import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.ChartBlowupNormalCrossings
import Desingularization.SemistableReduction.SncBlowups.LocalGenerationOfIntegralClosure
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.LevelSubrings.NormalCrossingsBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup
universe u

def NormalCrossingsOnBlowup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Prop := ∀ (A : LocalizedFrame k) (ξ : Subalgebra k A.K) (r c : ℕ) (E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K) (φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K)
  (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : PresentationChain F' F'.X) (ρ : ξ →ₐ[k] K') (a : Desingularization.LogRegularModels.IdealSheaf k K'),
  StratumHypotheses A ξ r c E φ σ → IsRestrictionToClosure A.F F' A.c c' ρ φ → F'.IsAdmissibleIdeal F'.X a → (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T) →
  (c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, IsPrincipalAt (Desingularization.LogRegularModels.pullback F'.X (mulInvMinorsIdeal A.space ρ y)) T) ∧
    Desingularization.LogRegularModels.IsCoherentIdeal F'.X (mulInvMinorsIdeal A.space ρ y) ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
    IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y) (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))) →
  ∃ s d e : ℕ, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (weightedBlowupIdeal (preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d)))) (sumIdeal E) (closureIdeal ξ) e (2 * e)),
    R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ residueImage ρ R ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
set_option maxHeartbeats 800000 in
theorem exists_exponents_snc_normalizedBlowup_on_chart (hB : SubalgebraSpectrumProperties k) (hI : IntegralClosureProperties k) (hId : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hRB : NormalizedClosureProperties k) (hCS : NormalCrossingsOnChartBlowup k)
    {A : LocalizedFrame k} {ξ : Subalgebra k A.K} {r c : ℕ} {E : Fin r → Desingularization.LogRegularModels.IdealSheaf k A.K} {φ σ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {K' : Type u} [Field K'] [Algebra k K'] {F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j} {c' : PresentationChain F' F'.X} {ρ : ξ →ₐ[k] K'}
    {a : Desingularization.LogRegularModels.IdealSheaf k K'} (hS : StratumHypotheses A ξ r c E φ σ) (hR : IsRestrictionToClosure A.F F' A.c c' ρ φ) (ha : F'.IsAdmissibleIdeal F'.X a)
    (hsnc : ∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T)
    (hc : c = 0 ∨ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, IsPrincipalAt (Desingularization.LogRegularModels.pullback F'.X (mulInvMinorsIdeal A.space ρ y)) T) ∧
      Desingularization.LogRegularModels.IsCoherentIdeal F'.X (mulInvMinorsIdeal A.space ρ y) ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
      IsGeneratedOn (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (mulInvMinorsIdeal A.space ρ y) (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))))
    {O : Subalgebra k A.K} (hO : Desingularization.LogRegularModels.IsAffineChart O) (hOX : Desingularization.LogRegularModels.spec O ⊆ A.space) (hOξ : O ≤ ξ) {φ₀ p : A.K}
    (hφ₀O : φ₀ ∈ O) (hpO : p ∈ O) (x : Fin r → A.K) (hxO : ∀ i, x i ∈ O) (gφ : IsGeneratedOn O φ {φ₀})
    (gπ : IsGeneratedOn O A.F.π {p}) (gE : ∀ i, IsGeneratedOn O (E i) {x i}) :
    ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (globalWeightedBlowupIdeal A E F' ρ a s d e),
      O ≤ R → R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ residueImage ρ R ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a := by
  have RB := hRB A.space ξ ρ A.F.var hS.mem hR.res
  obtain ⟨hξO, hNc, hNspec, hNgen⟩ := RB.2.2.2.1 O hO hOX hOξ
  have hNX : Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)) ⊆ F'.X := fun R' hR' => by
    rw [hR.X_eq]; exact ((hNspec R').1 hR').1
  set φ' : ξ := ⟨φ₀, hOξ hφ₀O⟩ with hφ'
  have hU : Desingularization.LogRegularModels.IsUnitIn ξ φ₀ := isUnitIn_of_one_mem_spanIn (hOξ hφ₀O) (by rw [← gφ.2 ξ hξO]; exact hS.unit)
  have hρ0 : ρ φ' ≠ 0 := fun h => (hR.res.2 φ').1 h hU
  have hπN : ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ O)), F'.π R' = Desingularization.LogRegularModels.spanIn R' {ρ φ'} := by
    intro R' hR'
    rw [hR.π_eq R' (hNX hR'), (hNgen φ {φ₀} gφ).2 R' hR']
    congr 1; ext z; constructor
    · rintro ⟨f, hf, rfl⟩
      have : f = φ' := Subtype.ext hf
      rw [this]; rfl
    · intro hz; rw [Set.mem_singleton_iff.1 hz]; exact ⟨φ', rfl, rfl⟩
  obtain ⟨S, hSf, hSN, -, haS⟩ := ha.1 _ hNc hNX
  have hrad : ρ φ' ∈ Desingularization.LogRegularModels.radical (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S := by
    refine mem_radical_of_forall_mem_spec hB hSN fun R' hR' => ?_
    rw [← haS R' hR']
    apply ha.2.2 R' (hNX hR')
    rw [hId.pull_self F'.var F'.idl (hNX hR'), hπN R' hR']
    exact Submodule.subset_span rfl
  have hbl : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a₀),
      T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a ∧ Desingularization.LogRegularModels.normalization (residueImage ρ O) ≤ T ∧ IsLocalSubalgebra T := fun a₀ ha₀ hne T hT =>
    ⟨((hN.charts F'.var hNX ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).1,
      ((hN.charts F'.var hNX ⟨hSN, haS⟩).2 ⟨a₀, ha₀, hne, hT⟩).2, (hB.spec_iff.1 hT).1⟩
  have hsncN : ∀ a₀ ∈ S, a₀ ≠ 0 → ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a₀),
      Desingularization.LogRegularModels.IsRegularWithNormalCrossings (fun _ => {ρ φ'}) T := by
    intro a₀ ha₀ hne T hT
    obtain ⟨hTn, hNormalizationLe, hTl⟩ := hbl a₀ ha₀ hne T hT
    refine isRegularWithNormalCrossings_of_radical_eq ?_ (hsnc T hTn)
    rw [pullback_eq_spanIn_of_le hB hId F'.var hNX hπN hTl hNormalizationLe, radical_spanIn]
  have hdel : c = 0 ∨ (r = 0 ∧ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ ∀ a₀ ∈ S, a₀ ≠ 0 →
      ∀ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart (Desingularization.LogRegularModels.normalization (residueImage ρ O)) S a₀), ∃ g, g ≠ 0 ∧
        Desingularization.LogRegularModels.spanIn T (mulInvIdeal (Desingularization.LogRegularModels.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O))) = Desingularization.LogRegularModels.spanIn T {g}) := by
    rcases hc with hc0 | ⟨y, hy, hpr, hidl, hgen⟩
    · exact Or.inl hc0
    rcases hS.rc with hc0 | hr0
    · exact Or.inl hc0
    refine Or.inr ⟨hr0, y, hy, fun a₀ ha₀ hne T hT => ?_⟩
    obtain ⟨hTn, hNormalizationLe, hTl⟩ := hbl a₀ ha₀ hne T hT
    obtain ⟨g, hg⟩ := hpr T hTn
    have e := pullback_eq_spanIn_of_le hB hId F'.var hNX (hgen O hO hOX hOξ).2 hTl hNormalizationLe
    refine ⟨g, ?_, e.symm.trans hg⟩
    rintro rfl
    obtain ⟨S', -, -, ⟨f, hfS', hf0⟩, hS'g⟩ := hidl _ hNc hNX
    obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hB.centre hTl hNormalizationLe
    have hf : f ∈ Desingularization.LogRegularModels.pullback F'.X (mulInvMinorsIdeal A.space ρ y) T := by
      rw [hId.pull_at F'.var (hNX hR') hTl hdom, hS'g R' hR']
      exact Submodule.subset_span (Submodule.subset_span hfS')
    rw [hg] at hf; exact hf0 (eq_zero_of_mem_spanIn_zero hf)
  have hcut : ∀ R ∈ Desingularization.LogRegularModels.spec O, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R ((φ' : ξ) : A.K) →
      CutWithBoundaryIdeals (fun _ => {p}) ξ R (fun i R => Desingularization.LogRegularModels.spanIn R {x i}) c := by
    intro R hR hRξ hUR
    refine exceptionalCut_congr ?_ (fun i => (gE i).2 R hR) (hS.cut R (hOX hR) hRξ ?_)
    · show Desingularization.LogRegularModels.radical R (A.F.π R) = Desingularization.LogRegularModels.radical R {p}; rw [gπ.2 R hR, radical_spanIn]
    · rw [gφ.2 R hR]; exact one_mem_spanIn_of_isUnitIn hUR
  have hpR : ∀ R ∈ Desingularization.LogRegularModels.spec O, p ∈ A.F.π R := fun R hR => by rw [gπ.2 R hR]; exact Submodule.subset_span rfl
  have hpφ : p ∈ Desingularization.LogRegularModels.radical O {φ₀} := by
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 hφ₀O) fun R hR => ?_
    rw [← gφ.2 R hR]
    apply hS.phi.1.1.2.2 R (hOX hR)
    rw [hId.pull_self A.F.var A.F.idl (hOX hR)]; exact hpR R hR
  have hpx : ∀ i, p ∈ Desingularization.LogRegularModels.radical O {x i} := fun i => by
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 (hxO i)) fun R hR => ?_
    rw [← (gE i).2 R hR]
    apply (hS.E_st i).1.1.2.2 R (hOX hR)
    rw [hId.pull_self A.F.var A.F.idl (hOX hR)]; exact hpR R hR
  obtain ⟨s₀, d₀, H⟩ := hCS O ξ ρ r c x φ' p S hO hξO hR.res hφ₀O hU hxO hpO hpφ hpx hcut hSf hSN hrad
    hsncN hdel
  refine ⟨s₀, d₀, fun s hs d hd => ?_⟩
  obtain ⟨e₀, He⟩ := H s hs d hd
  refine ⟨e₀, fun e he R hRn hOR hRξ => ?_⟩
  have hJ' : Desingularization.LogRegularModels.IsCoherentIdeal (restrictSpace A.space ρ) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d))) := by
    rw [← hR.X_eq]
    exact hI.idl (hId.ops ((hId.ops F'.idl F'.idl).2.2.1 s) ((hId.ops ha.1 ha.1).2.2.1 d)).1
  have gpre := isGeneratedOn_preimageIdeal_integralClosureIdeal hB hI hRB A.F.var hS.mem hR.res hJ' hO hOX hOξ φ' hρ0 hπN haS
  have gcl : IsGeneratedOnChart O (closureIdeal ξ) (closureIdeal ξ) := isGeneratedOn_closure hId A.F.var hS.mem hS.ne hO hOX hOξ hξO
  have gJ := isGeneratedOn_of_agreesOn (agreesOn_starIdeal (agreesOn_of_isGeneratedOn gpre) (agreesOn_of_isGeneratedOn (isGeneratedOn_sumIdeal hxO gE))
    gcl e (2 * e))
  obtain ⟨g, hgJ, hg0, hRg⟩ := (hN.charts A.F.var hOX gJ).1 ⟨hRn, hOR⟩
  obtain ⟨hsncR, a₀, ha₀, hne₀, hT₀⟩ := He e he g hg0 R hgJ hRg hRξ
  refine ⟨isRegularWithNormalCrossings_of_radical_eq ?_ hsncR, (hbl a₀ ha₀ hne₀ _ hT₀).1⟩
  show Desingularization.LogRegularModels.radical R {p} = Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback A.F.X A.F.π R)
  rw [pullback_eq_spanIn_of_le hB hId A.F.var hOX gπ.2 (hB.spec_iff.1 hRg).1 hOR, radical_spanIn]
end

theorem of_normalCrossingsOnChartBlowup {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hI : IntegralClosureProperties k) (hId : CoherentIdealProperties k)
    (hN : NormalizedBlowupChartDescription k) (hV : NormalVarietyProperties k) (hRB : NormalizedClosureProperties k) (hCS : NormalCrossingsOnChartBlowup k) : NormalCrossingsOnBlowup k := by
  classical
  intro A ξ r c E φ σ K' _ _ F' c' ρ a hS hR ha hsnc hc
  let Good : Subalgebra k A.K → Prop := fun O => Desingularization.LogRegularModels.IsAffineChart O ∧ Desingularization.LogRegularModels.spec O ⊆ A.space ∧ O ≤ ξ ∧
    ∃ φ₀ ∈ O, ∃ p ∈ O, ∃ x : Fin r → A.K, (∀ i, x i ∈ O) ∧ IsGeneratedOn O φ {φ₀} ∧ IsGeneratedOn O A.F.π {p} ∧
      ∀ i, IsGeneratedOn O (E i) {x i}
  have hgood : ∀ R ∈ A.space, R ≤ ξ → ∃ O, Good O ∧ R ∈ Desingularization.LogRegularModels.spec O := by
    intro R hRX hRξ
    obtain ⟨O, hO, hRO, hOX, φ₀, h1, p, h2, x, h3, g1, g2, g3⟩ := exists_isChart_isGeneratedOn_singleton hB hV A.F.var hRX
      hS.phi.1.1.1 A.F.idl (fun i => (hS.E_st i).1.1.1) (hS.phi.2 R hRX) (A.pp R hRX) (fun i => (hS.E_st i).2 R hRX)
    exact ⟨O, ⟨hO, hOX, (le_of_mem_spec hRO).trans hRξ, φ₀, h1, p, h2, x, h3, g1, g2, g3⟩, hRO⟩
  let U : Option (Subalgebra k A.K) → Desingularization.LogRegularModels.Model k A.K := fun i => match i with
    | none => {R ∈ A.space | ¬ R ≤ ξ}
    | some O => if Good O then Desingularization.LogRegularModels.spec O else ∅
  have hUo : ∀ i, Desingularization.LogRegularModels.IsOpenSubspace (U i) A.space := by
    rintro (_ | O)
    · exact (hId.closure A.F.var hS.mem hS.ne).2
    · show Desingularization.LogRegularModels.IsOpenSubspace (if Good O then Desingularization.LogRegularModels.spec O else ∅) A.space
      split_ifs with hg
      · exact ⟨hg.2.1, fun R hR => ⟨O, hg.1, hR, le_rfl⟩⟩
      · exact ⟨Set.empty_subset _, fun R hR => absurd hR (Set.notMem_empty R)⟩
  obtain ⟨sc, hscf, hsc⟩ := hV.subcover U A.F.var hUo
  let G : Set (Subalgebra k A.K) := {O | some O ∈ sc ∧ Good O}
  have hGf : G.Finite := (hscf.preimage (Option.some_injective _).injOn).subset (fun O hO => hO.1)
  have hcov : ∀ R ∈ A.space, R ≤ ξ → ∃ O ∈ G, R ∈ Desingularization.LogRegularModels.spec O := by
    intro R hRX hRξ
    obtain ⟨O, hO, hRO⟩ := hgood R hRX hRξ
    have hmem : R ∈ ⋃ i, U i := Set.mem_iUnion.2 ⟨some O, by
      show R ∈ (if Good O then Desingularization.LogRegularModels.spec O else ∅); rw [if_pos hO]; exact hRO⟩
    rw [hsc] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hmem
    obtain ⟨his, hRi⟩ := Set.mem_iUnion.1 hi
    rcases i with _ | O'
    · exact absurd hRξ hRi.2
    · have h' : R ∈ (if Good O' then Desingularization.LogRegularModels.spec O' else ∅) := hRi
      by_cases hg : Good O'
      · rw [if_pos hg] at h'; exact ⟨O', ⟨his, hg⟩, h'⟩
      · rw [if_neg hg] at h'; exact absurd h' (Set.notMem_empty R)
  have hstep : ∀ O ∈ G, ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀,
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (globalWeightedBlowupIdeal A E F' ρ a s d e), O ≤ R → R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ residueImage ρ R ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a := by
    rintro O ⟨-, hO, hOX, hOξ, φ₀, h1, p, h2, x, h3, g1, g2, g3⟩
    exact exists_exponents_snc_normalizedBlowup_on_chart hB hI hId hN hRB hCS hS hR ha hsnc hc hO hOX hOξ h1 h2 x h3 g1 g2 g3
  choose! s₀ d₀ hsd using hstep
  have he : ∀ O ∈ G, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (globalWeightedBlowupIdeal A E F' ρ a (hGf.toFinset.sup s₀)
      (hGf.toFinset.sup d₀) e), O ≤ R → R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ residueImage ρ R ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a := fun O hO =>
    hsd O hO _ (Finset.le_sup (f := s₀) (hGf.mem_toFinset.2 hO)) _ (Finset.le_sup (f := d₀) (hGf.mem_toFinset.2 hO))
  choose! e₀ he₀ using he
  refine ⟨hGf.toFinset.sup s₀, hGf.toFinset.sup d₀, hGf.toFinset.sup e₀, fun R hRn hRξ => ?_⟩
  obtain ⟨R0, hR0X, j, -, -, B, -, -, hdom⟩ := id hRn
  obtain ⟨O, hOG, hR0O⟩ := hcov R0 hR0X (hdom.1.trans hRξ)
  exact he₀ O hOG _ (Finset.le_sup (f := e₀) (hGf.mem_toFinset.2 hOG)) R hRn ((le_of_mem_spec hR0O).trans hdom.1) hRξ

end Desingularization.SemistableReduction.LevelSubrings.NormalCrossingsBlowup
