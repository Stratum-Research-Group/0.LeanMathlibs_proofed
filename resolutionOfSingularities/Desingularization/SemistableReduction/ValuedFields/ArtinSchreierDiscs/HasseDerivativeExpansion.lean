import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TransformedBasis
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TaylorExpansionTwoVariables
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.CoeffDerivation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RestrictToVars
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory

section
variable {n : ℕ} {R : Type u} [NormedField R]

noncomputable def exceptionalPart : series n R →+* MvPowerSeries (Fin n) (series n R) :=
  (curryEquiv (σ := Fin n) (τ := Fin n) (R := R)).toRingHom.comp (secondOrderTaylor (σ := Fin n) (R := R)).toRingHom

lemma coeff_hasseExpansion (f : series n R) (I : Fin n →₀ ℕ) : coeff I (exceptionalPart f) = hasseDeriv I f := by
  ext J
  show coeff J (coeff I (curryEquiv (secondOrderTaylor f))) = _
  rw [coeff_curryEquiv, coeff_taylorTwoVar]
  rfl

lemma hasseDeriv_zero (f : series n R) : hasseDeriv 0 f = f := by
  ext J
  show (∏ s, ((J s + (0 : Fin n →₀ ℕ) s).choose ((0 : Fin n →₀ ℕ) s) : R)) * coeff (J + 0) f = coeff J f
  simp

lemma hasseExpansion_X (i : Fin n) : exceptionalPart (X i : series n R) = C (X i) + X i := by
  classical
  ext I J
  show coeff J (coeff I (curryEquiv (secondOrderTaylor (X i : series n R)))) = _
  rw [coeff_curryEquiv, taylorTwoVar_X, map_add, map_add, map_add, coeff_X, coeff_X, coeff_C, coeff_X,
    single_inl_eq, single_inr_eq]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have hs : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
  by_cases hI : I = 0 <;> by_cases hJ : J = Finsupp.single i 1 <;> by_cases hJ0 : J = 0 <;>
    by_cases hIs : I = Finsupp.single i 1 <;> simp_all [coeff_X, coeff_one, eq_comm]

lemma norm_hasseDeriv_le [IsUltrametricDist R] (f : series n R) (I J : Fin n →₀ ℕ) :
    ‖coeff J (hasseDeriv I f)‖ ≤ ‖coeff (J + I) f‖ := by
  show ‖(∏ s, ((J s + I s).choose (I s) : R)) * coeff (J + I) f‖ ≤ _
  rw [norm_mul, norm_prod]
  refine (mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun s _ => IsUltrametricDist.norm_natCast_le_one R _) (norm_nonneg _)).trans (by rw [one_mul])

lemma hasBoundedCoeffs_hasseDeriv [IsUltrametricDist R] {f : series n R} (hf : IsBounded f) (I : Fin n →₀ ℕ) :
    IsBounded (hasseDeriv I f) := by
  obtain ⟨C', hC⟩ := hf
  exact ⟨C', fun J => (norm_hasseDeriv_le f I J).trans (hC _)⟩

end
section
variable {n : ℕ} {P₀ P : Type u} [NormedField P₀] [IsUltrametricDist P₀] [NormedField P]

theorem taylor_eq_sum_hasseDeriv (p : ℕ) [Fact p.Prime] [CharP P₀ p] [PerfectRing P₀ p] [CharP P p]
    (O : Subalgebra P₀ (series n P₀)) (O_eq : ∀ f, f ∈ O ↔ IsBounded f) (ξ : O →+* P)
    (L : Subfield P) (O_le : ∀ f, ξ f ∈ L) (τ : L →+* series n P)
    (τ_c : ∀ x, constantCoeff (τ x) = x)
    (τ_X : ∀ (i : Fin n) (f : O), (f : series n P₀) = X i → τ ⟨ξ f, O_le f⟩ = C (ξ f) + X i)
    (f : O) (I : Fin n →₀ ℕ) :
    coeff I (τ ⟨ξ f, O_le f⟩) = ξ ⟨hasseDeriv I f, (O_eq _).2 (hasBoundedCoeffs_hasseDeriv ((O_eq _).1 f.2) I)⟩ := by
  classical
  have hmem : ∀ (f : O) I, hasseDeriv I (f : series n P₀) ∈ O :=
    fun f I => (O_eq _).2 (hasBoundedCoeffs_hasseDeriv ((O_eq _).1 f.2) I)
  let Ψ : MvPowerSeries (Fin n) O →+* MvPowerSeries (Fin n) (series n P₀) :=
    MvPowerSeries.map O.val.toRingHom
  have hΨ : Function.Injective Ψ := fun a b h => by
    ext I : 1
    have := congrArg (coeff I) h
    simp only [Ψ, coeff_map] at this
    exact Subtype.ext this
  let e : O → MvPowerSeries (Fin n) O := fun f I => ⟨hasseDeriv I f, hmem f I⟩
  have he : ∀ f, Ψ (e f) = exceptionalPart (f : series n P₀) := fun f => by
    ext I : 1
    rw [coeff_map, coeff_hasseExpansion]; rfl
  let E' : O →+* MvPowerSeries (Fin n) O :=
    { toFun := e
      map_one' := hΨ (by rw [he, map_one, Subalgebra.coe_one, map_one])
      map_mul' := fun a b => hΨ (by rw [map_mul, he, he, he, Subalgebra.coe_mul, map_mul])
      map_zero' := hΨ (by rw [he, map_zero, Subalgebra.coe_zero, map_zero])
      map_add' := fun a b => hΨ (by rw [map_add, he, he, he, Subalgebra.coe_add, map_add]) }
  let G : O →+* series n P := (MvPowerSeries.map ξ).comp E'
  let F : O →+* series n P := τ.comp (ξ.codRestrict L O_le)
  let u : Fin n → O := fun i => ⟨X i, (O_eq _).2 ⟨1, fun J => by
    rw [coeff_X]; split_ifs <;> simp⟩⟩
  have hdec : ∀ x : O, ∃ a : (Fin n → Fin p) → O, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p := by
    intro x
    obtain ⟨g, hg, heq⟩ := TowerDefect.decomposition_eq (j := n) (p := p) (x : series n P₀) ((O_eq _).1 x.2)
    refine ⟨fun I => ⟨g I, (O_eq _).2 (hg I)⟩, Subtype.ext ?_⟩
    rw [heq]
    push_cast
    rfl
  have hu : ∀ i, F (u i) = G (u i) := by
    intro i
    have h1 : E' (u i) = C (u i) + X i :=
      hΨ (by rw [show E' (u i) = e (u i) from rfl, he, map_add, map_X]; simp [Ψ, u, hasseExpansion_X])
    show τ ⟨ξ (u i), O_le _⟩ = MvPowerSeries.map ξ (E' (u i))
    rw [τ_X i (u i) rfl, h1, map_add, map_C, map_X]
  have hc : ∀ x, constantCoeff (F x) = constantCoeff (G x) := by
    intro x
    show constantCoeff (τ ⟨ξ x, O_le x⟩) = constantCoeff (MvPowerSeries.map ξ (e x))
    rw [τ_c, constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply]
    show ξ x = ξ (⟨hasseDeriv 0 (x : series n P₀), hmem x 0⟩ : O)
    congr 1
    exact Subtype.ext (hasseDeriv_zero (x : series n P₀)).symm
  have key := eq_of_pBasis (τ := Fin n) (R := P) p u hdec F G hu hc
  exact congrArg (fun Φ => coeff I (Φ f)) key

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseExpansion
