import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterLocalization
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K]

theorem exists_finite_generators_of_isCoherentIdealSheaf {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf Y J) :
    ∃ H : Set K, H.Finite ∧ ∀ R ∈ Y, J R ⊆ span R (H ∩ J R) ∧ span R (J R) ⊆ J R := by
  obtain ⟨⟨s, hsf, -, hch, hYeq⟩, -⟩ := hY
  have hsub : ∀ A ∈ s, spec A ⊆ Y := fun A hA R hR => by
    rw [hYeq]; exact Set.mem_biUnion hA hR
  have ex : ∀ A : s, ∃ S : Set K, S.Finite ∧ ∀ R ∈ spec (A : Subalgebra vk.integer K), J R = span R S := fun A => by
    obtain ⟨S, h1, -, -, h2⟩ := hJ A (hch A A.2) (hsub A A.2)
    exact ⟨S, h1, h2⟩
  choose S hSf hS using ex
  have := hsf.to_subtype
  refine ⟨⋃ A : s, S A, Set.finite_iUnion hSf, fun R hR => ?_⟩
  rw [hYeq] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have e := hS ⟨A, hA⟩ R hRA
  have hSJ : S ⟨A, hA⟩ ⊆ J R := by rw [e]; exact Submodule.subset_span
  constructor
  · intro f hf
    rw [e] at hf
    exact Submodule.span_mono (show S ⟨A, hA⟩ ⊆ (⋃ A : s, S A) ∩ J R from fun y hy => ⟨Set.mem_iUnion.2 ⟨⟨A, hA⟩, hy⟩, hSJ hy⟩) hf
  · intro f hf
    rw [e] at hf ⊢
    simpa only [span, Submodule.span_eq] using hf
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
private theorem one_mem_integralClosureIdeal_of_one_mem_span {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ Submodule.span R I) : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal R I := by
  refine ⟨1, fun i => if i = 1 then -1 else 0, one_pos, fun i => ?_, by simp⟩
  by_cases hi : i = 1
  · subst hi; simpa using neg_mem h
  · simp [hi]
end

theorem one_mem_baseIdeal_of_one_mem_exceptionalIdeal {X : DilatationContext g} {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) (s d : ℕ) {R : Subalgebra X.L.valuation.integer X.L.FormField} (h1 : (1 : X.L.FormField) ∈ X.φ R) :
    (1 : X.L.FormField) ∈ X.baseIdeal s d R := by
  refine ⟨one_mem _, fun h R'' hR'' hb => ?_⟩
  have hR''X : R'' ∈ X.F'.X := by rw [hX.resV.X_eq]; exact hR''
  have e1 : X.ρ ⟨1, h⟩ = 1 := map_one X.ρ
  rw [e1]
  have hπ : (1 : X.K') ∈ X.F'.π R'' := by
    rw [hX.resV.π_eq R'' hR''X]
    exact Submodule.subset_span ⟨R, hb, ⟨1, h⟩, h1, e1⟩
  have hpull : (1 : X.K') ∈ Desingularization.LogRegularModels.pullback X.F'.X X.F'.π R'' :=
    Submodule.subset_span ⟨R'', hR''X, ⟨le_rfl, fun _ hx => hx⟩, hπ⟩
  obtain ⟨-, n, hn⟩ := hX.st.1.2.2 R'' hR''X hpull
  rw [one_pow] at hn
  have ha : (1 : X.K') ∈ Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a R'' := one_mem_integralClosureIdeal_of_one_mem_span hn
  apply one_mem_integralClosureIdeal_of_one_mem_span
  apply Submodule.subset_span
  apply Submodule.subset_span
  refine ⟨1, ?_, 1, ?_, (mul_one 1).symm⟩
  · have := Submodule.pow_mem_pow (Submodule.span R'' (X.F'.π R'')) (Submodule.subset_span hπ) s
    rwa [one_pow] at this
  · have := Submodule.pow_mem_pow (Submodule.span R'' (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a R'')) (Submodule.subset_span ha) d
    rwa [one_pow] at this

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem idealPow_subset_dilatationSumIdeal (J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (e Lc : ℕ) (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)) (R : Subalgebra L.valuation.integer L.FormField) :
    idealPow J0 Lc R ⊆ dilatationSumIdeal J0 I e Lc hs R := by
  induction hs with
  | nil => exact fun y hy => Submodule.subset_span (Or.inr hy)
  | cons h t ih => exact fun y hy => Submodule.subset_span (Or.inr (ih hy))
end

theorem oneMemCenterIdealOffBoundary [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : OneMemCenterIdealOffBoundary g := by
  intro X D _ hX s d e R _ h1
  have h0 := one_mem_baseIdeal_of_one_mem_exceptionalIdeal hX s d h1
  refine Submodule.subset_span ⟨1, h0, 1, idealPow_subset_dilatationSumIdeal _ _ _ _ _ _ ?_, (mul_one 1).symm⟩
  have := Submodule.pow_mem_pow (Submodule.span R (X.baseIdeal s d R)) (Submodule.subset_span h0)
    (4 * e * ((D.monomialLevelList.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)).map Prod.snd).foldr max 0)
  rwa [one_pow] at this

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
