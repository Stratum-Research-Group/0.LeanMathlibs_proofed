import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominationSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LowerDegreeCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_dominates_of_mem_normalizedBlowup {W : ModelSpace vk K} {J : IdealSheaf vk K} {R' : Subalgebra vk.integer K} (h : R' ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem subset_and_exists_ne_zero_of_isCoherentIdealSheaf (hV : VarietyProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) :
    ∀ R ∈ W, J R ⊆ R ∧ ∃ f ∈ J R, f ≠ 0 := by
  intro R hR
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAW
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  rw [hJS R hRA]
  exact ⟨span_subset_of_subset R hSR, f, mem_span_of_mem R hfS, hf0⟩

theorem isPoint_of_mem_of_isSeparatedVariety (hV : VarietyProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem pullback_boundaryIdeal_subset_and_exists_ne_zero (hV : VarietyProperties vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {R R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ F.X)
    (hd : Dominates R R₀) : pullback F.X F.π R ⊆ R ∧ ∃ f ∈ pullback F.X F.π R, f ≠ 0 := by
  have h := subset_and_exists_ne_zero_of_isCoherentIdealSheaf hV F.var F.idl
  refine ⟨pullback_subset _ _ (fun R' hR' => (h R' hR').1) R, ?_⟩
  obtain ⟨f, hf, hf0⟩ := (h R₀ hR₀).2
  exact ⟨f, mem_span_of_mem R ⟨R₀, hR₀, hd, hf⟩, hf0⟩

theorem map_mem_span_of_map_mem_span (i : K →ₐ[k] K') (y : Subalgebra vk.integer K) (x : Subalgebra vk.integer K') (G : Set K) (Q : Set K')
    (hy : ∀ a ∈ y, i a ∈ x) (hG : ∀ g ∈ G, i g ∈ span x Q) : ∀ f ∈ span y G, i f ∈ span x Q := by
  intro f hf
  change f ∈ Submodule.span y G at hf
  change i f ∈ Submodule.span x Q
  induction hf using Submodule.span_induction with
  | mem g h => exact hG g h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a g _ hg =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have : (⟨i a, hy a a.2⟩ : x) • i g ∈ Submodule.span x Q := Submodule.smul_mem _ _ hg
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem degree_equivMapDomain {σ σ' : Type} (e : σ ≃ σ') (d : σ →₀ ℕ) :
    Finsupp.degree (Finsupp.equivMapDomain e d) = Finsupp.degree d := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

theorem equivMapDomain_equivMapDomain_symm {σ σ' : Type} (e : σ ≃ σ') (d : σ' →₀ ℕ) :
    Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm d) = d := by
  ext a; simp [Finsupp.equivMapDomain_apply]

def CoeffsInSpanOfLowerDegree {σ₀ σ : Type} (R : Subalgebra vk.integer K) (H : MvPowerSeries σ₀ K) (F : MvPowerSeries σ K) : Prop :=
  ∀ d', coeff d' F ∈ span R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d H}

theorem coeffsInSpanOfLowerDegree_self {σ₀ : Type} (R : Subalgebra vk.integer K) (H : MvPowerSeries σ₀ K) : CoeffsInSpanOfLowerDegree R H H :=
  fun d' => mem_span_of_mem (G := {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d H}) R ⟨d', le_rfl, rfl⟩

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem coeffsInSpanOfLowerDegree_subst (hBallPresentationProperties : BallPresentationProperties vk) {σ₀ σ σ' : Type} [Finite σ] {R : Subalgebra vk.integer K} {H : MvPowerSeries σ₀ K}
    {F : MvPowerSeries σ K} (c : σ → MvPowerSeries σ' K) (hc : HasCoeffsInWithoutConstant (R : Set K) c) (hF : CoeffsInSpanOfLowerDegree R H F) :
    CoeffsInSpanOfLowerDegree R H (subst c F) := by
  intro d'
  refine span_subset_span_of_subset_span R ?_ (hBallPresentationProperties.deg c F hc d')
  rintro g ⟨d, hd, rfl⟩
  refine span_mono R ?_ (hF d)
  rintro g' ⟨d₀, h0, e⟩
  exact ⟨d₀, h0.trans hd, e⟩

theorem exists_isLogTranslation_isLogCoordSystem (hBallPresentationProperties : BallPresentationProperties vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (c : LogCoordinates R (π R)) (hpt : IsPoint R)
    (hsub : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) :
    ∃ τ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformationMap τ ∧ IsLogTranslation c 1 τ ∧
      IsLogCoordSystem π R (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ := by
  obtain ⟨⟨τ, hL⟩, hiff⟩ := hBallPresentationProperties.pt π R c hpt hsub hne
  exact ⟨τ, hL.move, (hiff τ hL.move).2 hL, hL⟩

theorem isLogCoordSystem_of_isLogTranslation (hBallPresentationProperties : BallPresentationProperties vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (c : LogCoordinates R (π R)) (hpt : IsPoint R)
    (hsub : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) (τ : PowerSeriesHom vk K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (h0 : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) :
    IsLogCoordSystem π R (logCoords c.e c.y c.W) (logCoordIsMonomial c.r c.c c.d) τ :=
  ((hBallPresentationProperties.pt π R c hpt hsub hne).2 τ h0).1 ht

end

theorem isPureTranscendentalGeneratedBy_of_isCubeInOneVariable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {A B : CubeTowers.LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    (h : CubeTowers.IsCubeInOneVariable A B i T N) : IsPureTranscendentalGeneratedBy i ![T] := by
  have e : (![T] : Fin 1 → B.K) = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext a; fin_cases a; rfl
  have hs : Function.Surjective (fun _ : Fin 1 => ()) := fun _ => ⟨0, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [e]; exact h.indep.comp _ (fun a b _ => Subsingleton.elim a b)
  · rw [e, hs.range_comp]; exact h.gen

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LowerDegreeCoefficients
