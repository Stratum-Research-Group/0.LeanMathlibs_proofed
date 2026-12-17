import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightRepresentatives
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal}

theorem pow_mem_of_pairMul_closed {Λ : Type} [AddCommGroup Λ] (Z : Set (k × Λ)) (hmul : ∀ x ∈ Z, ∀ y ∈ Z, pairMul x y ∈ Z)
    (hone : ((1 : k), (0 : Λ)) ∈ Z) {x : k × Λ} (hx : x ∈ Z) (n : ℕ) : (x.1 ^ n, n • x.2) ∈ Z := by
  induction n with
  | zero => simpa using hone
  | succ n ih => rw [pow_succ, succ_nsmul]; exact hmul _ ih _ hx

theorem prod_pow_mem_of_pairMul_closed {Λ : Type} [AddCommGroup Λ] (Z : Set (k × Λ)) (hmul : ∀ x ∈ Z, ∀ y ∈ Z, pairMul x y ∈ Z)
    (hone : ((1 : k), (0 : Λ)) ∈ Z) {ι : Type*} (T : Finset ι) (f : ι → k × Λ) (hf : ∀ i ∈ T, f i ∈ Z) (e : ι → ℕ) :
    (∏ i ∈ T, (f i).1 ^ e i, ∑ i ∈ T, e i • (f i).2) ∈ Z := by
  induction T using Finset.induction_on with
  | empty => simpa using hone
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hmul _ (pow_mem_of_pairMul_closed Z hmul hone (hf a (Finset.mem_insert_self a T)) _) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_polytopeMonoid_of_characters {r' : ℕ} {ι : Type} [Fintype ι] (ρ : ι → ((Fin r' → ℤ) →+ Additive kˣ)) :
    ∃ (m' : ℕ) (t' : Fin m' → Fin r' → kˣ), m' = Fintype.card ι ∧
      ∀ q : k × (Fin r' → ℤ), q ∈ polytopeMonoid vk t' ↔ ∀ s, vk (q.1 * ((Additive.toMul (ρ s q.2) : kˣ) : k)) ≤ 1 := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun s i => Additive.toMul (ρ (e.symm s) (Pi.single i 1)), rfl, fun q => ?_⟩
  have key : ∀ s : ι, (∏ i, (Additive.toMul (ρ s (Pi.single i 1))) ^ q.2 i : kˣ) = Additive.toMul (ρ s q.2) := by
    intro s
    conv_rhs => rw [← Finset.univ_sum_single q.2]
    rw [map_sum, toMul_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : (Pi.single i (q.2 i) : Fin r' → ℤ) = q.2 i • Pi.single i 1 := by
      ext j; by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    rw [this, map_zsmul, toMul_zsmul]
  change (∀ s, vk (q.1 * ((∏ i, (Additive.toMul (ρ (e.symm s) (Pi.single i 1))) ^ q.2 i : kˣ) : k)) ≤ 1) ↔ _
  simp only [key]
  exact ⟨fun h s => by simpa using h (e s), fun h s => h _⟩

def vertexCharacter {r : ℕ} (t : Fin r → kˣ) : (Fin r → ℤ) →+ Additive kˣ where
  toFun a := Additive.ofMul (∏ i, t i ^ a i)
  map_zero' := by simp
  map_add' a a' := by simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; rfl

theorem exists_polytopeMonoid_comap {r r' m : ℕ} (t : Fin m → Fin r → kˣ) (φ : (Fin r' → ℤ) →+ (Fin r → ℤ)) :
    ∃ t' : Fin m → Fin r' → kˣ, ∀ q : k × (Fin r' → ℤ), q ∈ polytopeMonoid vk t' ↔ (q.1, φ q.2) ∈ polytopeMonoid vk t := by
  obtain ⟨m', t', hm', h⟩ := exists_polytopeMonoid_of_characters (vk := vk) (fun s : Fin m => (vertexCharacter (t s)).comp φ)
  simp only [Fintype.card_fin] at hm'
  subst hm'
  exact ⟨t', fun q => (h q).trans Iff.rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
