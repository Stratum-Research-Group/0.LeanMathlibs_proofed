import Desingularization.SemistableReduction.WeightedGaussCompletion.LimitFieldMap
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

section
variable {κ : Type u} [Field κ] {m n : ℕ}

lemma map_aeval {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') {σ : Type*} (x : σ → R) (f : MvPolynomial σ κ) :
    j (aeval x f) = aeval (fun i => j (x i)) f := by
  rw [← comp_aeval]
  rfl

lemma mul_mem_points (T : UnipotentTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) : g * g' ∈ T.points R := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', rfl⟩ := hg'
  obtain ⟨x'', h, -⟩ := T.mul R x x'
  exact ⟨x'', h.symm⟩

lemma exists_mul_eq_one_of_mem_points (T : UnipotentTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) : ∃ g' ∈ T.points R, g * g' = 1 := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', h, -⟩ := T.inv R x
  exact ⟨_, ⟨x', rfl⟩, h⟩

lemma map_mem_points (T : UnipotentTower κ m n) {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R]
    [Algebra κ R'] (j : R →ₐ[κ] R') {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    g.map j ∈ T.points R' := by
  obtain ⟨x, rfl⟩ := hg
  refine ⟨fun i => j (x i), ?_⟩
  ext a l
  simp only [Matrix.map_apply]
  rw [map_aeval]

lemma aeval_entries_map {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R) (f : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entries (g.map j)) f = j (aeval (entries g) f) := by
  rw [map_aeval]
  rfl

lemma additivePolyEval_add (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [Algebra κ R] [CharP R p]
    {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y y' : Fin r → R) :
    additivePolyEval p d α (y + y') = additivePolyEval p d α y + additivePolyEval p d α y' := by
  simp only [additivePolyEval, ← Finset.sum_add_distrib, Pi.add_apply, add_pow_char_pow, mul_add]

lemma map_additivePolyEval (p : ℕ) {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y : Fin r → R) :
    j (additivePolyEval p d α y) = additivePolyEval p d α fun l => j (y l) := by
  simp only [additivePolyEval, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem map_character_eq_and_additivePolyEval_eq (p : ℕ) [Fact p.Prime] (T : UnipotentTower κ m n)
    (J : Set (MvPolynomial (Fin m) κ)) (c : MvPolynomial (Fin m × Fin m) κ) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) κ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (hchar : ∀ l, T.IsCharacter (χ l))
    {KM KP : Type u} [Field KM] [Field KP] [Algebra κ KM] [Algebra κ KP] [CharP KP p]
    (hstab : ∀ g ∈ T.points KP, StabilizesSpan (algebraMap κ KP) J g → aeval (entries g) c = 0)
    (hsplit : ∀ g ∈ T.points KP, aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (χ l))
    (j₁ j₂ : KM →ₐ[κ] KP) (a' : Matrix (Fin m) (Fin m) KM) (ha' : a' ∈ T.points KM)
    (τ : Matrix (Fin m) (Fin m) KP) (hτ : a'.map j₁ = τ * a'.map j₂)
    (hτS : StabilizesSpan (algebraMap κ KP) J τ) :
    (∀ l, j₁ (aeval (entries a') (χ l)) = aeval (entries τ) (χ l) + j₂ (aeval (entries a') (χ l))) ∧
    j₁ (additivePolyEval p d α fun l => aeval (entries a') (χ l)) =
      j₂ (additivePolyEval p d α fun l => aeval (entries a') (χ l)) := by
  have h1 := map_mem_points T j₁ ha'
  have h2 := map_mem_points T j₂ ha'
  obtain ⟨g', hg', hgg'⟩ := exists_mul_eq_one_of_mem_points T h2
  have hτT : τ ∈ T.points KP := by
    have e : τ = a'.map j₁ * g' := by rw [hτ, Matrix.mul_assoc, hgg', Matrix.mul_one]
    rw [e]
    exact mul_mem_points T h1 hg'
  have hE1 : ∀ l, j₁ (aeval (entries a') (χ l)) = aeval (entries τ) (χ l) + j₂ (aeval (entries a') (χ l)) :=
    fun l => by
      rw [← aeval_entries_map, ← aeval_entries_map, hτ]
      exact hchar l KP τ hτT _ h2
  refine ⟨hE1, ?_⟩
  have h0 : (additivePolyEval p d α fun l => aeval (entries τ) (χ l)) = 0 := by
    rw [← hsplit τ hτT]
    exact hstab τ hτT hτS
  rw [map_additivePolyEval, map_additivePolyEval]
  have e : (fun l => j₁ (aeval (entries a') (χ l))) =
      (fun l => aeval (entries τ) (χ l)) + fun l => j₂ (aeval (entries a') (χ l)) := funext hE1
  rw [e, additivePolyEval_add, h0, zero_add]

end
end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
