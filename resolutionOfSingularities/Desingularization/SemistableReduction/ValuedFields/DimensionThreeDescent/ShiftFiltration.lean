import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ComparisonLiftHom
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {κ : Type u} [Field κ] {m n : ℕ}

lemma algebraMap_aeval {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') {σ : Type*} (x : σ → R) (f : MvPolynomial σ κ) :
    j (aeval x f) = aeval (fun i => j (x i)) f := by
  rw [← comp_aeval]; rfl

lemma filtration_mul_mem (T : Tower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.image R) (hg' : g' ∈ T.image R) : g * g' ∈ T.image R := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', rfl⟩ := hg'
  obtain ⟨x'', h, -⟩ := T.mul R x x'
  exact ⟨x'', h.symm⟩

lemma filtration_inv_mem (T : Tower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.image R) : ∃ g' ∈ T.image R, g * g' = 1 := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨x', h, -⟩ := T.inv R x
  exact ⟨_, ⟨x', rfl⟩, h⟩

lemma filtration_map_mem (T : Tower κ m n) {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R]
    [Algebra κ R'] (j : R →ₐ[κ] R') {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.image R) :
    g.map j ∈ T.image R' := by
  obtain ⟨x, rfl⟩ := hg
  refine ⟨fun i => j (x i), ?_⟩
  ext a l
  simp only [Matrix.map_apply]
  rw [algebraMap_aeval]

lemma entry_map {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') (g : Matrix (Fin m) (Fin m) R) (f : MvPolynomial (Fin m × Fin m) κ) :
    aeval (entry (g.map j)) f = j (aeval (entry g) f) := by
  rw [algebraMap_aeval]; rfl

lemma shiftByOne_add (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [Algebra κ R] [CharP R p]
    {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y y' : Fin r → R) :
    addOne p d α (y + y') = addOne p d α y + addOne p d α y' := by
  simp only [addOne, ← Finset.sum_add_distrib, Pi.add_apply, add_pow_char_pow, mul_add]

lemma shiftByOne_map (p : ℕ) {R R' : Type u} [CommRing R] [CommRing R'] [Algebra κ R] [Algebra κ R']
    (j : R →ₐ[κ] R') {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y : Fin r → R) :
    j (addOne p d α y) = addOne p d α fun l => j (y l) := by
  simp only [addOne, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem pairing_algebraMap (p : ℕ) [Fact p.Prime] (T : Tower κ m n)
    (J : Set (MvPolynomial (Fin m) κ)) (c : MvPolynomial (Fin m × Fin m) κ) {r : ℕ}
    (χ : Fin r → MvPolynomial (Fin m × Fin m) κ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (hchar : ∀ l, T.IsCharacteristic (χ l))
    {KM KP : Type u} [Field KM] [Field KP] [Algebra κ KM] [Algebra κ KP] [CharP KP p]
    (hstab : ∀ g ∈ T.image KP, Stabilizer (algebraMap κ KP) J g → aeval (entry g) c = 0)
    (hsplit : ∀ g ∈ T.image KP, aeval (entry g) c = addOne p d α fun l => aeval (entry g) (χ l))
    (j₁ j₂ : KM →ₐ[κ] KP) (a' : Matrix (Fin m) (Fin m) KM) (ha' : a' ∈ T.image KM)
    (τ : Matrix (Fin m) (Fin m) KP) (hτ : a'.map j₁ = τ * a'.map j₂)
    (hτS : Stabilizer (algebraMap κ KP) J τ) :
    (∀ l, j₁ (aeval (entry a') (χ l)) = aeval (entry τ) (χ l) + j₂ (aeval (entry a') (χ l))) ∧
    j₁ (addOne p d α fun l => aeval (entry a') (χ l)) =
      j₂ (addOne p d α fun l => aeval (entry a') (χ l)) := by
  have h1 := filtration_map_mem T j₁ ha'
  have h2 := filtration_map_mem T j₂ ha'
  obtain ⟨g', hg', hgg'⟩ := filtration_inv_mem T h2
  have hτT : τ ∈ T.image KP := by
    have e : τ = a'.map j₁ * g' := by rw [hτ, Matrix.mul_assoc, hgg', Matrix.mul_one]
    rw [e]; exact filtration_mul_mem T h1 hg'
  have hE1 : ∀ l, j₁ (aeval (entry a') (χ l)) = aeval (entry τ) (χ l) + j₂ (aeval (entry a') (χ l)) :=
    fun l => by
      rw [← entry_map, ← entry_map, hτ]
      exact hchar l KP τ hτT _ h2
  refine ⟨hE1, ?_⟩
  have h0 : (addOne p d α fun l => aeval (entry τ) (χ l)) = 0 := by
    rw [← hsplit τ hτT]; exact hstab τ hτT hτS
  rw [shiftByOne_map, shiftByOne_map]
  have e : (fun l => j₁ (aeval (entry a') (χ l))) =
      (fun l => aeval (entry τ) (χ l)) + fun l => j₂ (aeval (entry a') (χ l)) := funext hE1
  rw [e, shiftByOne_add, h0, zero_add]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
