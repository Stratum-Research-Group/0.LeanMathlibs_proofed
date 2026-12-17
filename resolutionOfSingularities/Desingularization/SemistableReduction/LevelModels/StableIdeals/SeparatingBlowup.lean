import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

def closureIdealProd {kk K : Type u} [Field kk] [Field K] [Algebra kk K] : List (Subalgebra kk K) → Desingularization.LogRegularModels.IdealSheaf kk K
  | [] => oneIdeal
  | ξ' :: l => mulIdeal (closureIdeal ξ') (closureIdealProd l)

abbrev pullbackClosureIdealProd {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K)) : Desingularization.LogRegularModels.IdealSheaf kk B.K :=
  Desingularization.LogRegularModels.pullback (Desingularization.LogRegularModels.normalizedBlowup B.space I) (closureIdealProd l)

abbrev phiLeClosureLocus {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K)) (I₂ : Desingularization.LogRegularModels.IdealSheaf kk B.K) :
    Desingularization.LogRegularModels.Model kk B.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂ | pullback B.space φ R ⊆ pullbackClosureIdealProd B I l R}

abbrev closureLePhiLocus {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K)) (I₂ : Desingularization.LogRegularModels.IdealSheaf kk B.K) :
    Desingularization.LogRegularModels.Model kk B.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂ | pullbackClosureIdealProd B I l R ⊆ Desingularization.LogRegularModels.pullback B.space φ R}

structure IsSeparatingBlowup {kk : Type u} [Field kk] (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K)) (ξ : Subalgebra kk B.K)
    (I₂ : Desingularization.LogRegularModels.IdealSheaf kk B.K) : Prop where
  st : B.IsStableIdeal I₂
  iso : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I₂
  ovr : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, ∃ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, Desingularization.LogRegularModels.Dominates R' R
  sncN : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R'
  princ : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, IsPrincipalAt (addIdeal (pullbackClosureIdealProd B I l) (Desingularization.LogRegularModels.pullback B.space φ)) R
  cover : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, R ∈ phiLeClosureLocus B φ I l I₂ ∨ R ∈ closureLePhiLocus B φ I l I₂
  openP : Desingularization.LogRegularModels.IsOpenSubspace (phiLeClosureLocus B φ I l I₂) (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) ∧ B.F.G.IsCoveredByInvariantCharts (phiLeClosureLocus B φ I l I₂)
  openM : Desingularization.LogRegularModels.IsOpenSubspace (closureLePhiLocus B φ I l I₂) (Desingularization.LogRegularModels.normalizedBlowup B.space I₂) ∧ B.F.G.IsCoveredByInvariantCharts (closureLePhiLocus B φ I l I₂)
  fa : ∀ R ∈ closureLePhiLocus B φ I l I₂, Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R ∧ Desingularization.LogRegularModels.IsMonomialIdeal B.piIdeal (pullbackClosureIdealProd B I l) R ∧ Desingularization.LogRegularModels.IsMonomialIdeal B.piIdeal (Desingularization.LogRegularModels.pullback B.space φ) R
  fb : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I₂, ∀ ξ' ∈ l, R ≤ ξ' → R ∉ phiLeClosureLocus B φ I l I₂
  familyProperties : ξ ∈ phiLeClosureLocus B φ I l I₂
  fd : ∀ R ∈ phiLeClosureLocus B φ I l I₂, IsPrincipalAt (pullbackClosureIdealProd B I l) R ∧ ((1 : B.K) ∉ pullbackClosureIdealProd B I l R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R)

def SeparatingBlowupExists (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K))
    (ξ : Subalgebra kk B.K) (r : ℕ), SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r →
    (∀ ξ' ∈ l, (∃ r', 0 < r' ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r') ∧ ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R) →
    (∀ ξ' ∈ l, ¬ ξ ≤ ξ') → ∃ I₂, IsSeparatingBlowup B φ I l ξ I₂

def VerticalSettingOnPhiLeClosureLocus (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K))
    (ξ : Subalgebra kk B.K) (r : ℕ) (I₂ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F')
    (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ) (fx : FixesUniformizer c' B.ϖ) (uv : RelativeLogSubmersiveAtVertical c' B.ϖ) (α : Fin r → Fin N),
    SemistableUnitLocusSetting B φ E → B.IsStableIdeal I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → 0 < r →
    (∀ ξ' ∈ l, ∃ r', 0 < r' ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r') → (∀ ξ' r', r < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ξ' ∈ l) →
    IsSeparatingBlowup B φ I l ξ I₂ → F'.X = phiLeClosureLocus B φ I l I₂ → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I₂ →
    SemistableUnitLocusSetting (sameUniformizerFrame B F' c' pp hπ fx uv) (Desingularization.LogRegularModels.pullback B.space φ) (fun m => Desingularization.LogRegularModels.pullback B.space (E m)) →
    B.ϖ ∈ Desingularization.LogRegularModels.nonUnits ξ → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (closureIdeal ξ) →
    (∀ R ∈ B.space, R ≤ ξ → (1 : B.K) ∈ φ R → (∀ ξ' r', r < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ¬ R ≤ ξ') →
      IsSncCutWithBoundaryIdeals B.F.π B.ϖ ξ R (fun i => E (α i))) →
    VerticalSetting (sameUniformizerFrame B F' c' pp hπ fx uv) ξ r (fun i => Desingularization.LogRegularModels.pullback B.space (E (α i))) (Desingularization.LogRegularModels.pullback B.space φ) (pullbackClosureIdealProd B I l)

def ClosureUpMonomialOnClosureLePhiLocus (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (N : ℕ) (E : Fin N → Desingularization.LogRegularModels.IdealSheaf kk B.K) (I : Desingularization.LogRegularModels.IdealSheaf kk B.K) (l : List (Subalgebra kk B.K))
    (ξ : Subalgebra kk B.K) (I₂ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair kk B.K B.j) (c' : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F' F'.X) (hπ : F'.π = Desingularization.SemistableReduction.Cubes.principalIdeal B.ϖ)
    (J : Desingularization.LogRegularModels.IdealSheaf kk B.K), SemistableUnitLocusSetting B φ E → IsSeparatingBlowup B φ I l ξ I₂ → F'.X = phiLeClosureLocus B φ I l I₂ → Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.IsLocalizedFrame B.F F' B.c c' I₂ →
    c'.IsStable F'.X J → (∀ R ∈ F'.X, (1 : B.K) ∈ Desingularization.LogRegularModels.pullback B.space φ R → (1 : B.K) ∈ J R) →
    (∀ R ∈ F'.X, pullbackClosureIdealProd B I l R ⊆ Desingularization.LogRegularModels.pullback B.space φ R → Desingularization.LogRegularModels.IsMonomialIdeal F'.π J R) →
    ∀ R ∈ closureLePhiLocus B φ I l I₂, Desingularization.LogRegularModels.IsMonomialIdeal B.piIdeal (Desingularization.LogRegularModels.extendByClosure F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J)) R

theorem dominates_trans_of_dominates {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R₁ R₂ R₃ : Subalgebra kk K}
    (h₁ : Desingularization.LogRegularModels.Dominates R₁ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₃) : Desingularization.LogRegularModels.Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isRegularWithNormalCrossings_of_eq {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {π π' : Desingularization.LogRegularModels.IdealSheaf kk K} {R : Subalgebra kk K}
    (h : π' R = π R) (hs : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at *; rw [h]; exact hs

theorem pullback_principalIdeal_of_dominates {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (W : Desingularization.LogRegularModels.Model kk K) (ϖ : K) (R' : Subalgebra kk K)
    (h : ∃ R ∈ W, Desingularization.LogRegularModels.Dominates R' R) : Desingularization.LogRegularModels.pullback W (Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) R' = Desingularization.LogRegularModels.spanIn R' {ϖ} := by
  obtain ⟨R, hR, hd⟩ := h
  apply Set.Subset.antisymm
  · show ((Submodule.span R' _ : Submodule R' K) : Set K) ⊆ ((Submodule.span R' {ϖ} : Submodule R' K) : Set K)
    apply Submodule.span_le.mpr
    rintro f ⟨R₁, -, hd₁, hf⟩
    have hf' : f ∈ Submodule.span R₁ ({ϖ} : Set K) := hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf'
    have e : ((⟨(a : K), hd₁.1 a.2⟩ : R') • ϖ) = a • ϖ := rfl
    rw [← e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · show ((Submodule.span R' {ϖ} : Submodule R' K) : Set K) ⊆ ((Submodule.span R' _ : Submodule R' K) : Set K)
    apply Submodule.span_mono
    rintro f rfl
    exact ⟨R, hR, hd, Submodule.subset_span rfl⟩

end Desingularization.SemistableReduction.LevelSubrings
