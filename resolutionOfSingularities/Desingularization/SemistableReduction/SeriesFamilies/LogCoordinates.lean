import Desingularization.SemistableReduction.SeriesFamilies.MaximalIdealGenerators
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

theorem radical_idealSpan_eq {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  unfold Desingularization.LogRegularModels.radical Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}
variable (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
  (Q'' : AddSubmonoid (Fin r₀ → ℤ))
  (hmem : ∀ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j)

include hmem in
theorem nonUnits_eq_idealSpan_maximalIdealGenerators (hB : SubalgebraSpectrumProperties k) (hL : IsLocalSubalgebra (R'.comap i)) :
    Desingularization.LogRegularModels.nonUnits (R'.comap i) = Desingularization.LogRegularModels.spanIn (R'.comap i) (maximalIdealGenerators D ψ Q'') := by
  apply Set.Subset.antisymm
  · intro t ht
    have h1 := D.maxl t ht
    let T0 : Set K := {t | ∃ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c ∧ x ≠ 0 ∧ t = weightZeroCharacter D x}
    have hS : {h | ∃ x ∈ augmentedMonoid D.Q D.c, D.wt x = 0 ∧ x ≠ 0 ∧ h = D.χ x} ⊆ i '' T0 := by
      rintro h ⟨x, hx, hw, h0, rfl⟩
      exact ⟨weightZeroCharacter D ⟨x, hw⟩, ⟨⟨x, hw⟩, hx, fun h => h0 (congrArg Subtype.val h), rfl⟩, apply_weightZeroCharacter D _⟩
    have h2 : i t ∈ Desingularization.LogRegularModels.spanIn ((R'.comap i).map i) (i '' T0) := Submodule.span_mono hS h1
    obtain ⟨y, hy, hyt⟩ := exists_eq_of_mem_idealSpan_map i _ _ h2
    rw [inj i hyt]
    have hT : T0 ⊆ Desingularization.LogRegularModels.spanIn (R'.comap i) (maximalIdealGenerators D ψ Q'') := by
      rintro t ⟨x, hx, h0, rfl⟩
      exact weightZeroCharacter_mem_idealSpan_maximalIdealGenerators D ψ Q'' hmem x hx h0
    exact (Submodule.span_le.mpr hT) hy
  · intro t ht
    rw [← hB.nonU_add hL]
    exact Submodule.span_mono (maximalIdealGenerators_subset_nonUnits D ψ Q'' hmem) ht

theorem weightZeroCharacter_eq_laurentMonomial_of_snd_eq_zero (a : D.wt.ker) (ha2 : (ψ a).2 = 0) : weightZeroCharacter D a = LogCharts.laurentMonomial (unitCoord D ψ) (ψ a).1 := by
  have h : ψ.symm ((ψ a).1, 0) = a := by rw [← ha2, Prod.mk.eta, ψ.symm_apply_apply]
  rw [← weightZeroCharacter_symm_fst, h]

include hmem in
noncomputable def logCoordinates (hB : SubalgebraSpectrumProperties k) (hL : IsLocalSubalgebra (R'.comap i)) (hfg : Q''.FG) (hsat : IsSaturated Q'')
    (hgen : AddSubgroup.closure (Q'' : Set (Fin r₀ → ℤ)) = ⊤) (a : D.wt.ker) (ha2 : (ψ a).2 = 0)
    (ha1 : (ψ a).1 ∈ Q'') (hun : ∀ b ∈ Q'', ∃ n : ℕ, n • (ψ a).1 - b ∈ Q'') :
    Desingularization.LogRegularModels.LogCoordinates (R'.comap i) (Desingularization.LogRegularModels.spanIn (R'.comap i) {weightZeroCharacter D a}) where
  r := r₀
  c := f
  d := D.d
  e := unitCoord D ψ
  Q := Q''
  y := regularCoord D ψ
  W := D.W
  fg := hfg
  sat := hsat
  gen := hgen
  maxl := nonUnits_eq_idealSpan_maximalIdealGenerators D ψ Q'' hmem hB hL
  res := D.res
  sep := D.sep
  dim := by rw [rank_add_eq_of_ker_equiv D.wt D.m₁ D.hm.2.2 ψ]; exact D.dim
  bdry := ⟨(ψ a).1, ha1, hun, by rw [radical_idealSpan_eq, weightZeroCharacter_eq_laurentMonomial_of_snd_eq_zero D ψ a ha2]; rfl⟩
end
end Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
