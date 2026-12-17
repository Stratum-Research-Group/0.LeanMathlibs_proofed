import Desingularization.WeakFactorization.BirationalCobordism.BirationalCobordisms
import Desingularization.SemistableReduction.SeriesFamilies.TorusAction
import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def pullbackIdeal (i : K →ₐ[k] L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.IdealSheaf k L :=
  fun R' => _root_.Desingularization.LogRegularModels.spanIn R' {f | ∃ R ∈ Y, LiesOver i R' R ∧ ∃ g ∈ I R, f = i g}

def twistedIdeal (i : K →ₐ[k] L) (z : L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : _root_.Desingularization.LogRegularModels.IdealSheaf k L :=
  fun R' => {f | f ∈ R' ∧ f ∈ _root_.Desingularization.LogRegularModels.spanIn R' ({z} ∪ {h | ∃ R ∈ Y, LiesOver i R' R ∧ ∃ g ∈ I R, h = i g / z})}

end

def ExistsTorusStableChain (k : Type u) [Field k] : Prop := ∀ {L : Type u} [Field L] [Algebra k L] {j : ℕ} (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k L j)
  (V : _root_.Desingularization.LogRegularModels.Model k L), ∃ c : Desingularization.SemistableReduction.BallPresentations.PresentationChain F V, c.M = [] ∧ ∀ W J, c.IsStable W J ↔ F.IsAdmissibleIdeal W J

theorem exists_torus_stable_chain (k : Type u) [Field k] : ExistsTorusStableChain k := by
  intro L _ _ j F V
  refine ⟨⟨Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.torusPresentation F.G,
    Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.isTorusPresentation_torusPresentation F.G,
    [], ?_, ?_, ?_, List.Pairwise.nil, ?_⟩, rfl, ?_⟩
  all_goals simp [PresentationChain.IsStable]

variable (k : Type u) [Field k]

def ExistsProductFrame : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I →
  ∃ F0 : _root_.Desingularization.LogRegularModels.TorusInvariantPair k L 1, F0.X = productWithProjectiveLine F.embedding F.gradingElement Y ∧ F0.G = F.grading ∧ F0.π = pullbackIdeal F.embedding Y I ∧
    F0.IsAdmissibleIdeal F0.X (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) ∧ IsRegularSpace F0.X

def TwistedFrameProperties : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) →
  ∀ F0 : _root_.Desingularization.LogRegularModels.TorusInvariantPair k L 1, F0.X = productWithProjectiveLine F.embedding F.gradingElement Y → F0.G = F.grading → F0.π = pullbackIdeal F.embedding Y I →
  F0.IsAdmissibleIdeal (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) ∧
  (∀ R' ∈ blowupOfProduct F.embedding F.gradingElement Y I, (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R' ↔ MemLocalRings F.embedding F.gradingElement Y I R') ∧
  (∀ R₂ ∈ blowupOfProduct F.embedding F.gradingElement Y I, ∀ R' : Subalgebra k L, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' → _root_.Desingularization.LogRegularModels.Dominates R' R₂ → MemLocalRings F.embedding F.gradingElement Y I R' →
    MemLocalRings F.embedding F.gradingElement Y I R₂) ∧
  (∀ R ∈ blowupOfProduct F.embedding F.gradingElement Y I, (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R → IsRegularLocalRing R) ∧
  ∃ (F1 : _root_.Desingularization.LogRegularModels.TorusInvariantPair k L 1), Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F1 ∧ F1.X = _root_.Desingularization.LogRegularModels.normalizedBlowup (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) ∧ F1.G = F.grading ∧
    F1.π = _root_.Desingularization.LogRegularModels.pullback (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) ∧
    ∀ R ∈ F1.X, _root_.Desingularization.LogRegularModels.pullback F0.X F0.π R ⊆ _root_.Desingularization.LogRegularModels.radical R (F1.π R)

def GradedIdealShape : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (F0 : _root_.Desingularization.LogRegularModels.TorusInvariantPair k L 1), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I →
  F0.X = productWithProjectiveLine F.embedding F.gradingElement Y → F0.G = F.grading → F0.π = pullbackIdeal F.embedding Y I → ∀ J, F0.IsAdmissibleIdeal F0.X J →
  ∃ (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K), (∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (J0 a)) ∧ (∀ b, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (Jinf b)) ∧
    (∀ a, ∀ R ∈ Y, J0 a R ⊆ J0 (a + 1) R) ∧ (∀ b, ∀ R ∈ Y, Jinf b R ⊆ Jinf (b + 1) R) ∧
    (∀ a, a₀ ≤ a → ∀ R ∈ Y, J0 a R = J0 a₀ R) ∧ (∀ b, b₀ ≤ b → ∀ R ∈ Y, Jinf b R = Jinf b₀ R) ∧
    (∀ R ∈ Y, J0 a₀ R = Jinf b₀ R) ∧ (∃ N : ℕ, ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.powIdeal I N R ⊆ J0 0 R ∧ Desingularization.SemistableReduction.BallPresentations.powIdeal I N R ⊆ Jinf 0 R) ∧
    ∀ R' ∈ productWithProjectiveLine F.embedding F.gradingElement Y, gradedIdeal F.embedding F.gradingElement Y J0 Jinf R' = J R'

def EquivariantResolution : Prop := ∀ [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K L : Type u) [Field K] [Algebra k K]
  [Field L] [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) →
  ∀ F0 : _root_.Desingularization.LogRegularModels.TorusInvariantPair k L 1, F0.X = productWithProjectiveLine F.embedding F.gradingElement Y → F0.G = F.grading → F0.π = pullbackIdeal F.embedding Y I →
  ∃ J D : _root_.Desingularization.LogRegularModels.IdealSheaf k L, F0.IsAdmissibleIdeal F0.X J ∧
    _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J) ∧ F.grading.IsCoveredByInvariantCharts (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J) ∧ IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J) ∧
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J) D ∧ F.grading.IsInvariantIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J) D ∧ (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J, (1 : L) ∈ D R' ↔ MemLocalRings F.embedding F.gradingElement Y I R') ∧
    (∀ R' ∈ blowupOfProduct F.embedding F.gradingElement Y I, MemLocalRings F.embedding F.gradingElement Y I R' → R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J) ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J, MemLocalRings F.embedding F.gradingElement Y I R' → R' ∈ blowupOfProduct F.embedding F.gradingElement Y I) ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J, ∃ R₁ ∈ blowupOfProduct F.embedding F.gradingElement Y I, _root_.Desingularization.LogRegularModels.Dominates R' R₁)

def EquivariantResolutionOfFrames : Prop := ExistsTorusStableChain k → ExistsProductFrame k → TwistedFrameProperties k → EquivariantResolution k

theorem normalizedBlowup_congr {K : Type u} [Field K] [Algebra k K] {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) : _root_.Desingularization.LogRegularModels.normalizedBlowup W J = _root_.Desingularization.LogRegularModels.normalizedBlowup W J' := by
  refine Set.ext fun R' => ?_
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, rest⟩
    exact ⟨R, hR, by rwa [← h R hR]⟩
  · rintro ⟨R, hR, rest⟩
    exact ⟨R, hR, by rwa [h R hR]⟩

theorem exists_cobordism_of_equivariantResolution (hY : ExistsProductFrame k) (hS : GradedIdealShape k) (hE : EquivariantResolution k) : CobordismExists k := by
  intro _ p _ _ K L _ _ _ _ F Y I hN hR hI hX
  obtain ⟨F0, hX0, hG0, hπ0, -, -⟩ := hY K L F Y I hN hR hI
  obtain ⟨J, D, hJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    hE p K L F Y I hN hR hI hX F0 hX0 hG0 hπ0
  obtain ⟨a₀, b₀, J0, Jinf, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ :=
    hS K L F Y I F0 hN hR hI hX0 hG0 hπ0 J hJ
  have hB : _root_.Desingularization.LogRegularModels.normalizedBlowup F0.X J =
      _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y)
        (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) := by
    rw [← hX0]
    exact normalizedBlowup_congr k (fun R hR' => (s9 R (hX0 ▸ hR')).symm)
  rw [hB] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨a₀, b₀, J0, Jinf, D, ⟨hN, hR, hI, hX, s1, s2, s3, s4, s5, s6, s7, s8, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

theorem exists_cobordism_of_frames (hY : ExistsProductFrame k) (hB : TwistedFrameProperties k) (hS : GradedIdealShape k) (hG : EquivariantResolutionOfFrames k) : CobordismExists k := by
  exact exists_cobordism_of_equivariantResolution k hY hS (hG (exists_torus_stable_chain k) hY hB)

end Desingularization.WeakFactorization.CobordismExistence
