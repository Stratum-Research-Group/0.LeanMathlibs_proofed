import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.Dominates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LowerDegreeSpans
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_dominates_of_mem_normalizedBlowup {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R ∈ W, Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem ideal_subset_and_exists_ne_zero (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal W J) :
    ∀ R ∈ W, J R ⊆ R ∧ ∃ f ∈ J R, f ≠ 0 := by
  intro R hR
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAW
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  rw [hJS R hRA]
  exact ⟨spanIn_subset R hSR, f, mem_spanIn_of_mem R hfS, hf0⟩

theorem isPoint_of_mem_variety (hV : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem pull_subset_and_exists_ne_zero_of_dominates (hV : NormalVarietyProperties k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ F.X)
    (hd : Desingularization.LogRegularModels.Dominates R R₀) : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R ∧ ∃ f ∈ Desingularization.LogRegularModels.pullback F.X F.π R, f ≠ 0 := by
  have h := ideal_subset_and_exists_ne_zero hV F.var F.idl
  refine ⟨pull_subset _ _ (fun R' hR' => (h R' hR').1) R, ?_⟩
  obtain ⟨f, hf, hf0⟩ := (h R₀ hR₀).2
  exact ⟨f, mem_spanIn_of_mem R ⟨R₀, hR₀, hd, hf⟩, hf0⟩

theorem map_mem_spanIn_of_map_mem (i : K →ₐ[k] K') (y : Subalgebra k K) (x : Subalgebra k K') (G : Set K) (Q : Set K')
    (hy : ∀ a ∈ y, i a ∈ x) (hG : ∀ g ∈ G, i g ∈ Desingularization.LogRegularModels.spanIn x Q) : ∀ f ∈ Desingularization.LogRegularModels.spanIn y G, i f ∈ Desingularization.LogRegularModels.spanIn x Q := by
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

def CoeffInSpanOfLowerDegree {σ₀ σ : Type} (R : Subalgebra k K) (H : MvPowerSeries σ₀ K) (F : MvPowerSeries σ K) : Prop :=
  ∀ d', coeff d' F ∈ Desingularization.LogRegularModels.spanIn R {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d H}

theorem coeffInSpanOfLowerDegree_self {σ₀ : Type} (R : Subalgebra k K) (H : MvPowerSeries σ₀ K) : CoeffInSpanOfLowerDegree R H H :=
  fun d' => mem_spanIn_of_mem (G := {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d H}) R ⟨d', le_rfl, rfl⟩

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem coeffInSpanOfLowerDegree_subst (hLogChartBallPresentationProps : LogChartBallPresentationProperties k) {σ₀ σ σ' : Type} [Finite σ] {R : Subalgebra k K} {H : MvPowerSeries σ₀ K}
    {F : MvPowerSeries σ K} (c : σ → MvPowerSeries σ' K) (hc : HasZeroConstantCoeffIn (R : Set K) c) (hF : CoeffInSpanOfLowerDegree R H F) :
    CoeffInSpanOfLowerDegree R H (subst c F) := by
  intro d'
  refine spanIn_subset_spanIn_of_subset R ?_ (hLogChartBallPresentationProps.deg c F hc d')
  rintro g ⟨d, hd, rfl⟩
  refine spanIn_mono R ?_ (hF d)
  rintro g' ⟨d₀, h0, e⟩
  exact ⟨d₀, h0.trans hd, e⟩

theorem exists_isDeformation_isLogTranslation (hLogChartBallPresentationProps : LogChartBallPresentationProperties k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hpt : IsPoint R)
    (hsub : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) :
    ∃ τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformation τ ∧ IsLogTranslation c 1 τ ∧
      IsLogCoordSystem π R (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ := by
  obtain ⟨⟨τ, hL⟩, hiff⟩ := hLogChartBallPresentationProps.pt π R c hpt hsub hne
  exact ⟨τ, hL.move, (hiff τ hL.move).2 hL, hL⟩

theorem isLogCoordSystem_of_isLogTranslation (hLogChartBallPresentationProps : LogChartBallPresentationProperties k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (hpt : IsPoint R)
    (hsub : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) (τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (h0 : ∀ f, constantCoeff (τ f) = f) (ht : IsLogTranslation c 1 τ) :
    IsLogCoordSystem π R (logChartCoords c.e c.y c.W) (logChartFlags c.r c.c c.d) τ :=
  ((hLogChartBallPresentationProps.pt π R c hpt hsub hne).2 τ h0).1 ht

end

theorem isPureTranscendentalBasis_of_isOneVariableCube {k : Type u} [Field k] {A B : Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}
    (h : Cubes.IsOneVariableCube A B i T N) : IsPureTranscendentalBasis i ![T] := by
  have e : (![T] : Fin 1 → B.K) = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext a; fin_cases a; rfl
  have hs : Function.Surjective (fun _ : Fin 1 => ()) := fun _ => ⟨0, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [e]; exact h.indep.comp _ (fun a b _ => Subsingleton.elim a b)
  · rw [e, hs.range_comp]; exact h.gen

end Desingularization.SemistableReduction.BallFamilies.LowerDegreeSpans
