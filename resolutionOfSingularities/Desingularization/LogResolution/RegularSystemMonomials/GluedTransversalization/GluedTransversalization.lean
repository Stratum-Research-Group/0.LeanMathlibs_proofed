import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SncBlowups.LocalGenerationOfIntegralClosure
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.RegularSystemMonomials.GluedTransversalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup Desingularization.LogResolution.RegularSystemMonomials
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isTransverseCut_of_rad_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ R : Subalgebra k K} {c : ℕ} (h : _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R (π' R))
    (ht : Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ R c) : Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π' ξ R c := by
  obtain ⟨C, b, hC, hcl⟩ := ht
  exact ⟨logCoordCongrRadical C h, b, hC, hcl⟩

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

set_option maxHeartbeats 3000000 in
theorem transversal_chart_step (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) (hId : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) (hRB : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties k) (hCS : Desingularization.LogResolution.RegularSystemMonomials.ChartTransversalization k)
    {A : Desingularization.SemistableReduction.Cubes.LocalizedFrame k} {ξ : Subalgebra k A.K} {r c : ℕ} {E : Fin r → _root_.Desingularization.LogRegularModels.IdealSheaf k A.K} {φ σ : _root_.Desingularization.LogRegularModels.IdealSheaf k A.K}
    {K' : Type u} [Field K'] [Algebra k K'] {F' : _root_.Desingularization.LogRegularModels.TorusInvariantPair k K' A.j} {c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X} {ρ : ξ →ₐ[k] K'}
    {a : _root_.Desingularization.LogRegularModels.IdealSheaf k K'} (hS : Desingularization.SemistableReduction.SingularLocusIdeals.StratumHypotheses A ξ r c E φ σ) (hR : Desingularization.SemistableReduction.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ) (ha : F'.IsAdmissibleIdeal F'.X a)
    (hsnc : ∀ T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F'.X a, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback F'.X F'.π) T)
    (hc : c = 0 ∨ ∃ y : Fin c → A.K, Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem ξ y ∧ (∀ T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback F'.X (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal A.space ρ y)) T) ∧
      _root_.Desingularization.LogRegularModels.IsCoherentIdeal F'.X (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal A.space ρ y) ∧ ∀ O, Desingularization.LogRegularModels.IsAffineChart O → _root_.Desingularization.LogRegularModels.spec O ⊆ A.space → O ≤ ξ →
      Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ O)) (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal A.space ρ y) (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal (Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SingularLocusIdeals.residueImage ρ O)) (Desingularization.SemistableReduction.SingularLocusIdeals.conormalMinors ρ y (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ O))))
    {O : Subalgebra k A.K} (hO : Desingularization.LogRegularModels.IsAffineChart O) (hOX : _root_.Desingularization.LogRegularModels.spec O ⊆ A.space) (hOξ : O ≤ ξ) {φ₀ p : A.K}
    (hφ₀O : φ₀ ∈ O) (hpO : p ∈ O) (x : Fin r → A.K) (hxO : ∀ i, x i ∈ O) (gφ : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn O φ {φ₀})
    (gπ : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn O A.F.π {p}) (gE : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn O (E i) {x i}) :
    ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup A.space (Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.globalWeightedBlowupIdeal A E F' ρ a s d e),
      O ≤ R → R ≤ ξ → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧ (r = 0 → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut A.uniformizerIdeal ξ R c) := by
  classical
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hRB' := hRB A.space ξ ρ hvar hS.mem hR.res
  obtain ⟨hξO, hNchart, hNspec, hNgen⟩ := hRB'.2.2.2.1 O hO hOX hOξ
  set N := _root_.Desingularization.LogRegularModels.normalization (residueImage ρ O) with hNdef
  have hspecN : _root_.Desingularization.LogRegularModels.spec N ⊆ F'.X := by
    intro R' hR'
    rw [hR.X_eq]
    exact ((hNspec R').1 hR').1
  have hloc : ∀ {B T : Subalgebra k A.K}, T ∈ _root_.Desingularization.LogRegularModels.spec B → IsLocalSubalgebra T :=
    fun h => (hB.spec_iff.1 h).1
  have hlocK : ∀ {B T : Subalgebra k K'}, T ∈ _root_.Desingularization.LogRegularModels.spec B → IsLocalSubalgebra T :=
    fun h => (hB.spec_iff.1 h).1
  let φ' : ξ := ⟨φ₀, hOξ hφ₀O⟩
  have hφunit : _root_.Desingularization.LogRegularModels.IsUnitIn ξ φ₀ := by
    have h1 : (1 : A.K) ∈ φ ξ := hS.unit
    rw [gφ.2 ξ hξO] at h1
    exact isUnitIn_of_one_mem_spanIn (hOξ hφ₀O) h1
  have hρφ : ρ φ' ≠ 0 := fun h => (hR.res.2 φ').1 h hφunit
  have himg : residueImageSet ρ {φ₀} = {ρ φ'} := by
    ext z
    constructor
    · rintro ⟨f, hf, rfl⟩
      have : f = φ' := Subtype.ext hf
      rw [this]; rfl
    · rintro rfl
      exact ⟨φ', rfl, rfl⟩
  have hπ'N : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec N,
      F'.π R' = _root_.Desingularization.LogRegularModels.spanIn R' {ρ φ'} := by
    intro R' hR'
    rw [hR.π_eq R' (hspecN hR'), (hNgen φ {φ₀} gφ).2 R' hR', himg]
  obtain ⟨S, hSfin, hSN, -, hSgen⟩ := ha.1 N hNchart hspecN
  have hpb : ∀ {T : Subalgebra k K'}, IsLocalSubalgebra T → N ≤ T →
      _root_.Desingularization.LogRegularModels.pullback F'.X F'.π T =
        _root_.Desingularization.LogRegularModels.spanIn T {ρ φ'} :=
    fun hT hNT => pullback_eq_spanIn_of_le hB hId F'.var hspecN hπ'N hT hNT
  have hρrad : ρ φ' ∈ _root_.Desingularization.LogRegularModels.radical N S := by
    refine mem_radical_of_forall_mem_spec hB hSN (fun R' hR' => ?_)
    have h2 := ha.2.2 R' (hspecN hR')
    rw [hpb (hlocK hR') (le_of_mem_spec hR'), hSgen R' hR'] at h2
    exact h2 (Submodule.subset_span rfl)
  have hgenN : IsGeneratedOn N a S := ⟨hSN, hSgen⟩
  have hchartN : ∀ b ∈ S, b ≠ 0 → ∀ T ∈ _root_.Desingularization.LogRegularModels.spec (normalizedBlowupChart N S b),
      T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F'.X a ∧ N ≤ T :=
    fun b hb hb0 T hT => (hN.charts F'.var hspecN hgenN).2 ⟨b, hb, hb0, hT⟩
  have hrncN : ∀ b ∈ S, b ≠ 0 → ∀ T ∈ _root_.Desingularization.LogRegularModels.spec (normalizedBlowupChart N S b),
      _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (fun _ => {ρ φ'}) T := by
    intro b hb hb0 T hT
    obtain ⟨hTb, hNT⟩ := hchartN b hb hb0 T hT
    refine isRegularWithNormalCrossings_of_radical_eq ?_ (hsnc T hTb)
    rw [hpb (hlocK hT) hNT, radical_spanIn]
  have hcbr : c = 0 ∨ r = 0 ∧ ∃ y : Fin c → A.K, IsMinimalGeneratingSystem ξ y ∧ ∀ b ∈ S, b ≠ 0 →
      ∀ T ∈ _root_.Desingularization.LogRegularModels.spec (normalizedBlowupChart N S b),
        ∃ g, g ≠ 0 ∧ _root_.Desingularization.LogRegularModels.spanIn T
          (mulInvIdeal N (conormalMinors ρ y (closureIdeal ξ O))) =
            _root_.Desingularization.LogRegularModels.spanIn T {g} := by
    rcases hS.rc with hc0 | hr0
    · exact Or.inl hc0
    rcases hc with hc0 | ⟨y, hymin, hyprinc, hycoh, hygen⟩
    · exact Or.inl hc0
    refine Or.inr ⟨hr0, y, hymin, fun b hb hb0 T hT => ?_⟩
    obtain ⟨hTb, hNT⟩ := hchartN b hb hb0 T hT
    obtain ⟨g, hg⟩ := hyprinc T hTb
    obtain ⟨S', -, -, ⟨f, hfS', hf0⟩, hS'gen⟩ := hycoh N hNchart hspecN
    have e1 := pullback_eq_spanIn_of_le hB hId F'.var hspecN (hygen O hO hOX hOξ).2 (hlocK hT) hNT
    have e2 := pullback_eq_spanIn_of_le hB hId F'.var hspecN hS'gen (hlocK hT) hNT
    refine ⟨g, ?_, by rw [← e1, hg]⟩
    rintro rfl
    apply hf0
    apply eq_zero_of_mem_spanIn_zero (R := T)
    rw [← hg, e2]
    exact Submodule.subset_span hfS'
  have hpbO : ∀ {T : Subalgebra k A.K}, IsLocalSubalgebra T → O ≤ T →
      _root_.Desingularization.LogRegularModels.pullback A.space A.F.π T =
        _root_.Desingularization.LogRegularModels.spanIn T {p} :=
    fun hT hOT => pullback_eq_spanIn_of_le hB hId hvar hOX gπ.2 hT hOT
  have hpmem : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec O,
      p ∈ _root_.Desingularization.LogRegularModels.pullback A.space A.F.π R := by
    intro R hR
    rw [hpbO (hloc hR) (le_of_mem_spec hR)]
    exact Submodule.subset_span rfl
  have hpφ : p ∈ _root_.Desingularization.LogRegularModels.radical O {φ₀} := by
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 hφ₀O) (fun R hR => ?_)
    have h2 := hS.phi.1.1.2.2 R (hOX hR) (hpmem R hR)
    rwa [gφ.2 R hR] at h2
  have hpx : ∀ i, p ∈ _root_.Desingularization.LogRegularModels.radical O {x i} := by
    intro i
    refine mem_radical_of_forall_mem_spec hB (Set.singleton_subset_iff.2 (hxO i)) (fun R hR => ?_)
    have h2 := (hS.E_st i).1.1.2.2 R (hOX hR) (hpmem R hR)
    rwa [(gE i).2 R hR] at h2
  have hcut : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec O, R ≤ ξ →
      _root_.Desingularization.LogRegularModels.IsUnitIn R (φ' : A.K) →
        CutWithBoundaryIdeals (fun _ => {p}) ξ R (fun i R => _root_.Desingularization.LogRegularModels.spanIn R {x i}) c := by
    intro R hR hRξ hu
    have h1 : (1 : A.K) ∈ φ R := by
      rw [gφ.2 R hR]
      exact one_mem_spanIn_of_isUnitIn hu
    refine exceptionalCut_congr ?_ (fun i => (gE i).2 R hR) (hS.cut R (hOX hR) hRξ h1)
    show _root_.Desingularization.LogRegularModels.radical R (A.F.π R) = _root_.Desingularization.LogRegularModels.radical R {p}
    rw [gπ.2 R hR, radical_spanIn]
  obtain ⟨s₀, d₀, hmain⟩ := hCS O ξ ρ r c x φ' p S hO hξO hR.res hφ₀O hφunit hxO hpO hpφ hpx hcut hSfin hSN hρrad
    hrncN hcbr
  refine ⟨s₀, d₀, fun s hs d hd => ?_⟩
  obtain ⟨e₀, he₀⟩ := hmain s hs d hd
  refine ⟨e₀, fun e he R hRmem hOR hRξ => ?_⟩
  have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (restrictSpace A.space ρ)
      (integralClosureIdeal (mulIdeal (powIdeal F'.π s) (powIdeal a d))) := by
    rw [← hR.X_eq]
    exact hI.idl ((hId.ops ((hId.ops F'.idl F'.idl).2.2.1 s) ((hId.ops ha.1 ha.1).2.2.1 d)).1)
  have hP := isGeneratedOn_preimageIdeal_integralClosureIdeal hB hI hRB hvar hS.mem hR.res hcoh hO hOX hOξ φ' hρφ
    hπ'N hSgen (s := s) (d := d)
  have hCl : IsGeneratedOnChart O (closureIdeal ξ) (closureIdeal ξ) :=
    isGeneratedOn_closure hId hvar hS.mem hS.ne hO hOX hOξ hξO
  have hgen := isGeneratedOn_of_agreesOn (agreesOn_starIdeal (agreesOn_of_isGeneratedOn hP)
    (agreesOn_of_isGeneratedOn (isGeneratedOn_sumIdeal hxO gE)) hCl e (2 * e))
  obtain ⟨g, hgJ, hg0, hRg⟩ := (hN.charts hvar hOX hgen).1 ⟨hRmem, hOR⟩
  have hres := he₀ e he g hg0 R hgJ hRg hRξ
  have hradp : _root_.Desingularization.LogRegularModels.radical R ((fun _ => ({p} : Set A.K)) R) =
      _root_.Desingularization.LogRegularModels.radical R (A.uniformizerIdeal R) := by
    show _ = _root_.Desingularization.LogRegularModels.radical R
      (_root_.Desingularization.LogRegularModels.pullback A.space A.F.π R)
    rw [hpbO (hloc hRg) hOR, radical_spanIn]
  exact ⟨isRegularWithNormalCrossings_of_radical_eq hradp hres.1,
    fun hr0 => isTransverseCut_of_rad_eq hradp (hres.2 hr0)⟩

end
end Desingularization.LogResolution.RegularSystemMonomials.GluedTransversalization

namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup Desingularization.LogResolution.RegularSystemMonomials.GluedTransversalization
universe u

private theorem exists_uniform_chart_bounds {ι : Type*} (t : Finset ι) (P : ι → ℕ → ℕ → ℕ → Prop)
    (h : ∀ i ∈ t, ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, P i s d e) :
    ∃ s d e : ℕ, ∀ i ∈ t, P i s d e := by
  classical
  choose! s₀ d₀ h' using h
  have h2 : ∀ i ∈ t, ∃ e₀ : ℕ, ∀ e ≥ e₀, P i (t.sup s₀) (t.sup d₀) e :=
    fun i hi => h' i hi _ (Finset.le_sup hi) _ (Finset.le_sup hi)
  choose! e₀ he₀ using h2
  exact ⟨t.sup s₀, t.sup d₀, t.sup e₀, fun i hi => he₀ i hi _ (Finset.le_sup hi)⟩

theorem gluedTransversalization_of_chartTransversalization {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hI : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k) (hId : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k)
    (hN : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) (hRB : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties k) (hCS : Desingularization.LogResolution.RegularSystemMonomials.ChartTransversalization k) : Desingularization.LogResolution.RegularSystemMonomials.GluedTransversalization k := by
  classical
  intro A ξ r c E φ σ K' _ _ F' c' ρ a hS hR ha hsnc hc
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  let Good : Subalgebra k A.K → Prop := fun O =>
    _root_.Desingularization.LogRegularModels.IsAffineChart O ∧
      _root_.Desingularization.LogRegularModels.spec O ⊆ A.space ∧ O ≤ ξ ∧
      ∃ φ₀ ∈ O, ∃ p ∈ O, ∃ x : Fin r → A.K, (∀ i, x i ∈ O) ∧ IsGeneratedOn O φ {φ₀} ∧
        IsGeneratedOn O A.F.π {p} ∧ ∀ i, IsGeneratedOn O (E i) {x i}
  let U : Option {O // Good O} → _root_.Desingularization.LogRegularModels.Model k A.K := fun i =>
    match i with
    | none => {R | R ∈ A.space ∧ ¬R ≤ ξ}
    | some O => _root_.Desingularization.LogRegularModels.spec O.1
  have hopen : ∀ i, _root_.Desingularization.LogRegularModels.IsOpenSubspace (U i) A.space := by
    intro i
    cases i with
    | none => exact (hId.closure hvar hS.mem hS.ne).2
    | some O => exact ⟨O.2.2.1, fun R hR => ⟨O.1, O.2.1, hR, subset_rfl⟩⟩
  obtain ⟨s, hsfin, hcov⟩ := hV.subcover U hvar hopen
  have hcover : ∀ R₀ ∈ A.space, R₀ ≤ ξ → ∃ O, ∃ h : Good O, (some ⟨O, h⟩ : Option {O // Good O}) ∈ s ∧
      R₀ ∈ _root_.Desingularization.LogRegularModels.spec O := by
    intro R₀ hR₀ hR₀ξ
    obtain ⟨O, hO, hR₀O, hOX, φ₀, hφ₀, p, hp, x, hx, gφ, gπ, gE⟩ :=
      exists_isChart_isGeneratedOn_singleton hB hV hvar hR₀ hS.phi.1.1.1 A.F.idl (fun i => (hS.E_st i).1.1.1)
        (hS.phi.2 R₀ hR₀) (A.pp R₀ hR₀) (fun i => (hS.E_st i).2 R₀ hR₀)
    have hgood : Good O := ⟨hO, hOX, le_trans (le_of_mem_spec hR₀O) hR₀ξ, φ₀, hφ₀, p, hp, x, hx, gφ, gπ, gE⟩
    have hmem : R₀ ∈ ⋃ i, U i := Set.mem_iUnion.2 ⟨some ⟨O, hgood⟩, hR₀O⟩
    rw [hcov] at hmem
    obtain ⟨i, hi, hR₀i⟩ := Set.mem_iUnion₂.1 hmem
    cases i with
    | none => exact absurd hR₀ξ hR₀i.2
    | some O' => exact ⟨O'.1, O'.2, hi, hR₀i⟩
  let P : Option {O // Good O} → ℕ → ℕ → ℕ → Prop := fun i s d e =>
    ∀ O (h : Good O), i = some ⟨O, h⟩ →
      ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup A.space
          (globalWeightedBlowupIdeal A E F' ρ a s d e),
        O ≤ R → R ≤ ξ → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R ∧
          (r = 0 → IsTransverseCut A.uniformizerIdeal ξ R c)
  have hP : ∀ i ∈ hsfin.toFinset, ∃ s₀ d₀ : ℕ, ∀ s ≥ s₀, ∀ d ≥ d₀, ∃ e₀ : ℕ, ∀ e ≥ e₀, P i s d e := by
    intro i _
    cases i with
    | none => exact ⟨0, 0, fun _ _ _ _ => ⟨0, fun _ _ O h heq => absurd heq (by simp)⟩⟩
    | some O =>
      obtain ⟨hO, hOX, hOξ, φ₀, hφ₀, p, hp, x, hx, gφ, gπ, gE⟩ := O.2
      obtain ⟨s₀, d₀, H⟩ := transversal_chart_step hB hI hId hN hRB hCS hS hR ha hsnc hc hO hOX hOξ hφ₀ hp x hx
        gφ gπ gE
      refine ⟨s₀, d₀, fun s hs d hd => ?_⟩
      obtain ⟨e₀, He⟩ := H s hs d hd
      refine ⟨e₀, fun e he O' h' heq => ?_⟩
      have hOO : O.1 = O' := congrArg Subtype.val (Option.some.inj heq)
      subst hOO
      exact He e he
  obtain ⟨s', d', e', hall⟩ := exists_uniform_chart_bounds hsfin.toFinset P hP
  refine ⟨s', d', e', fun R hRb hRξ => ?_⟩
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := id hRb
  obtain ⟨O, h, hmem, hR₀O⟩ := hcover R₀ hR₀ (le_trans hdom.1 hRξ)
  exact hall (some ⟨O, h⟩) (hsfin.mem_toFinset.2 hmem) O h rfl R hRb (le_trans (le_of_mem_spec hR₀O) hdom.1) hRξ

end Desingularization.LogResolution.RegularSystemMonomials
