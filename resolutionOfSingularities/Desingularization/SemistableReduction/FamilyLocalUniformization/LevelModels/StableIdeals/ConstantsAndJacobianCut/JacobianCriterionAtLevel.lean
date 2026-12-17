import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelCut
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.JacobianWitnessOpen
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFormDerivation
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MinimalGeneratorsExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrameBoundaryImage
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

universe u

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem isEssentialPoint_and_isLocalRing_of_mem (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {R : Subalgebra g.vE.integer A.K} (hR : R ∈ A.variety) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType R ∧ IsLocalRing R := by
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := A.F.var
  have hR' : R ∈ ⋃ A₀ ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := hW ▸ hR
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A₀, hA₀, hRA₀⟩ := hR'
  refine ⟨⟨A₀, (hch A₀ hA₀).1, (hch A₀ hA₀).2.1, hRA₀⟩, ?_⟩
  obtain ⟨p, hp, rfl⟩ := hRA₀
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isLocalRing_localizationAt hp

theorem jacobianUnit_of_isCutOutByBoundary [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hJC : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE) (hCB : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE)
    (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (hξ : ξ ∈ A.variety) (h1 : (1 : A.K) ∈ A.F.π ξ)
    (hCut : ∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) :
    ∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterion R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R) c := by
  intro R hR hle hR1
  obtain ⟨K', _, _, ρ, hρ, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.residueField_isFunctionField g A ξ hξ h1
  obtain ⟨hess, hloc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isEssentialPoint_and_isLocalRing_of_mem A hξ
  have htr := (hCB A.F.π ξ ξ ρ 0 c hess (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spec_self ξ) hρ (hCut ξ hξ le_rfl h1) h1).1
  rw [Nat.zero_add] at htr
  have hC := hCut R hR hle hR1
  obtain ⟨C, -⟩ := id hC
  exact (hJC A.F.π ξ R ρ c (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isEssentialPoint_and_isLocalRing_of_mem A hR).1 ((hV.gen A.F.var hR).2 ⟨hξ, hle⟩) hρ hR1 ⟨C⟩ htr).2 hC

abbrev JacobianCoverIndex {K : Type u} [Field K] [Algebra g.Eb K] (ξ : Subalgebra g.vE.integer K) (c : ℕ) : Type u :=
  {t : K // t ∉ ξ} ⊕ {elemsAndDerivations : (Fin c → K) × (Fin c → Derivation g.Eb K K) // ∀ i, elemsAndDerivations.1 i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ}

def JacobianCoverIndex.openSet {K : Type u} [Field K] [Algebra g.Eb K] {ξ : Subalgebra g.vE.integer K} {c : ℕ} (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex ξ c → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K
  | Sum.inl t => {R | R ∈ X ∧ Algebra.adjoin g.vE.integer {t.1} ≤ R}
  | Sum.inr elemsAndDerivations => {R | R ∈ X ∧ Desingularization.SemistableReduction.LevelSubrings.IsJacobianWitnessOverValuationRing R elemsAndDerivations.1.1 elemsAndDerivations.1.2}

theorem exists_finite_jacobianIndices_cover (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) {K : Type u} [Field K] [Algebra g.Eb K]
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (ξ : Subalgebra g.vE.integer K) (c : ℕ) :
    ∃ s : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex ξ c), s.Finite ∧ ∀ R ∈ X, (R ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterion R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R) c) → ∃ i ∈ s, R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.openSet X i := by
  have hop : ∀ i : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex ξ c, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.openSet X i) X := by
    rintro (t | elemsAndDerivations)
    · exact (hV.above hX (Subalgebra.fg_adjoin_finset {t.1} |> fun h => by simpa using h)).1
    · exact Desingularization.SemistableReduction.LevelSubrings.isOpenSubspace_setOf_isJacobianWitnessOverValuationRing hB hV hX elemsAndDerivations.1.1 elemsAndDerivations.1.2
  obtain ⟨s, hs, he⟩ := hV.subcover (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.openSet X) hX hop
  refine ⟨s, hs, fun R hR hJ => ?_⟩
  have hmem : R ∈ ⋃ i : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex ξ c, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.openSet X i := by
    by_cases hle : R ≤ ξ
    · obtain ⟨f, D, hf, hD, hU⟩ := hJ hle
      exact Set.mem_iUnion.2 ⟨Sum.inr ⟨(f, D), fun i => (hf i).2 hle⟩, hR, fun i => (hf i).1, hD, hU⟩
    · obtain ⟨t, htR, htξ⟩ := SetLike.not_le_iff_exists.1 hle
      exact Set.mem_iUnion.2 ⟨Sum.inl ⟨t, htξ⟩, hR, Algebra.adjoin_le (Set.singleton_subset_iff.2 htR)⟩
  rw [he] at hmem
  obtain ⟨i, hi, hRi⟩ := Set.mem_iUnion₂.1 hmem
  exact ⟨i, hi, hRi⟩

def JacobianCoverIndex.IsOfLevel {K : Type u} [Field K] [Algebra g.Eb K] {ξ : Subalgebra g.vE.integer K} {c : ℕ} (i : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex ξ c) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : Prop :=
  match i with
  | Sum.inl t => t.1 ∈ L.incl.fieldRange
  | Sum.inr elemsAndDerivations => (∀ j, elemsAndDerivations.1.1 j ∈ L.incl.fieldRange) ∧
      ∀ l, ∃ D' : Derivation kk L.formField L.formField, ∀ x, L.incl (D' x) = elemsAndDerivations.1.2 l (L.incl x)

theorem JacobianCoverIndex.eventually_level {K : Type u} [Field K] [Algebra g.Eb K] (hn : Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)) {ξ : Subalgebra g.vE.integer K} {c : ℕ}
    (i : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex ξ c) : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => i.IsOfLevel L := by
  have hd := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g K).1
  rcases i with t | elemsAndDerivations
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_mem_fieldRange_embedding hn t.1
  · obtain ⟨L, hL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hd
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite hn hd (Set.finite_univ (α := Fin c)) (P := fun j L => elemsAndDerivations.1.1 j ∈ L.incl.fieldRange) fun j _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_mem_fieldRange_embedding hn _)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite hn hd (Set.finite_univ (α := Fin c))
        (P := fun l L => ∃ D' : Derivation kk L.formField L.formField, ∀ x, L.incl (D' x) = elemsAndDerivations.1.2 l (L.incl x)) fun l _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.forAllLargeForms_exists_derivation_restrict hn _)
    exact ⟨L, fun L' h => ⟨fun j => (hL L' h).1 j (Set.mem_univ j), fun l => (hL L' h).2 l (Set.mem_univ l)⟩⟩

theorem JacobianCoverIndex.jacobianUnit_of_mem {K : Type u} [Field K] [Algebra g.Eb K] {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {ξ : Subalgebra g.vE.integer K} {c : ℕ}
    (i : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex ξ c) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (hi : i.IsOfLevel L) {R : Subalgebra g.vE.integer K} (hR : R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.openSet X i) (hle : L.comapSubalgebra R ≤ L.comapSubalgebra ξ) :
    Desingularization.SemistableReduction.SingularLocusIdeals.SatisfiesJacobianCriterion (L.comapSubalgebra R) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) (L.comapSubalgebra R)) c := by
  rcases i with t | elemsAndDerivations
  · exfalso
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 hi
    have h1 : y ∈ L.comapSubalgebra R := by
      show L.incl y ∈ R
      rw [hy]
      exact hR.2 (Algebra.subset_adjoin rfl)
    have h2 : L.incl y ∈ ξ := hle h1
    rw [hy] at h2
    exact t.2 h2
  · obtain ⟨hf, hD⟩ := hi
    obtain ⟨-, hfR, hDR, hU⟩ := hR
    choose f' hf' using fun j => RingHom.mem_fieldRange.1 (hf j)
    choose D' hD' using hD
    refine ⟨f', D', fun j => ⟨?_, fun _ => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L ξ _).2 (by rw [hf']; exact elemsAndDerivations.2 j)⟩, fun l x hx => ?_, ?_⟩
    · show L.incl (f' j) ∈ R
      rw [hf']
      exact hfR j
    · show L.incl (D' l x) ∈ R
      rw [hD']
      exact hDR l _ hx
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_integer_iff, RingHom.map_det]
      convert hU using 2
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [hD', hf']

theorem jacobianCriterionAtLargeLevels_of_offBoundary (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties g.vE) (hCB : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE)
    (hJC : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCriterionAtLargeLevels g := by
  intro A ξ c hξ h1 hCut
  have hn := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFractionField g A
  have hd := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1
  have hJ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.jacobianUnit_of_isCutOutByBoundary hJC hCB hV A ξ c hξ h1 hCut
  obtain ⟨s, hs, hcov⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finite_jacobianIndices_cover hB hV A.F.var ξ c
  obtain ⟨L₀, hL₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.forall_mem_of_finite hn hd hs (P := fun i L => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.IsOfLevel i L) fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.eventually_level hn i
  refine ⟨L₀, fun L hL R hR hR1 hle => ?_⟩
  obtain ⟨i, hi, hRi⟩ := hcov R hR fun h => hJ R hR h hR1
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCoverIndex.jacobianUnit_of_mem i L (hL₀ L hL i hi) hRi hle

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
