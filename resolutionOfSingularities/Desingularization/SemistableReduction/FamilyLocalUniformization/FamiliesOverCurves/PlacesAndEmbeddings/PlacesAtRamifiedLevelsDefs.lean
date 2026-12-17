import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.SimultaneousSemistableReductionDefs
import Desingularization.SemistableReduction.LevelModels.RationalCones.AdjoinUniformizerRoot
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def IsEmbeddingOver {k : Type u} [Field k] {F : Type u} [Field F] {O : Type u} [CommRing O] [Algebra k O] [Algebra O F]
    {E : Type u} [Field E] [Algebra F E] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb) (τ : E →+* g.Eb) : Prop :=
  ∀ a : O, τ (algebraMap F E (algebraMap O F a)) = ι a

def IsUniformizerAt {k : Type u} [Field k] {E : Type u} [Field E] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (τ : E →+* g.Eb) (ϖ : E) : Prop :=
  ϖ ≠ 0 ∧ g.vE (τ ϖ) < 1 ∧ ∀ x : E, g.vE (τ x) < 1 → g.vE (τ x) ≤ g.vE (τ ϖ)

def FiniteEmbeddingsOver : Prop :=
  ∀ (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra k O] [Algebra O F] [IsScalarTower k O F] [IsFractionRing O F] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
      Finite {τ : E →+* g.Eb // Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) g ι τ}

def ExistsFiniteExtensionContainingLevels : Prop :=
  ∀ (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F]
    (m : ℕ) (O : Fin m → Type u) [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, IsDiscreteValuationRing (O i)]
    [∀ i, Algebra k (O i)] [∀ i, Algebra (O i) F] [∀ i, IsScalarTower k (O i) F] [∀ i, IsFractionRing (O i) F]
    (g : Fin m → Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : ∀ i, O i →ₐ[k] (g i).Eb),
    (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsGroundOf (O i) (g i) (ι i)) → ∀ La : ∀ i, Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield (g i),
    ∃ (E₂ : Type u) (_ : Field E₂) (_ : Algebra F E₂) (_ : FiniteDimensional F E₂),
      ∀ (i : Fin m) (τ : E₂ →+* (g i).Eb), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) (g i) (ι i) τ → ∀ x ∈ (La i).E, ∃ y : E₂, τ y = x

def ExistsCommonUniformizer : Prop :=
  ∀ (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F]
    (m : ℕ) (O : Fin m → Type u) [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, IsDiscreteValuationRing (O i)]
    [∀ i, Algebra k (O i)] [∀ i, Algebra (O i) F] [∀ i, IsScalarTower k (O i) F] [∀ i, IsFractionRing (O i) F]
    (g : Fin m → Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : ∀ i, O i →ₐ[k] (g i).Eb),
    (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsGroundOf (O i) (g i) (ι i)) → ∀ (E₂ : Type u) [Field E₂] [Algebra F E₂] [FiniteDimensional F E₂],
    ∃ ϖ : E₂, ∀ (i : Fin m) (τ : E₂ →+* (g i).Eb), Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) (g i) (ι i) τ → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsUniformizerAt (g i) τ ϖ

def ExistsLevelOfEmbeddingOfUniformizer : Prop :=
  ∀ (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra k O] [Algebra O F] [IsScalarTower k O F] [IsFractionRing O F] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] (τ : E →+* g.Eb) (ϖ : E),
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) g ι τ → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsUniformizerAt g τ ϖ → ∃ L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g, (∀ x : g.Eb, x ∈ L.E ↔ ∃ y : E, τ y = x) ∧ L.ϖ = τ ϖ

def ExistsExtensionAdjoiningRoot : Prop :=
  ∀ (F : Type u) [Field F] (E₂ : Type u) [Field E₂] [Algebra F E₂] [FiniteDimensional F E₂] (ϖ : E₂) (c : ℕ), 1 ≤ c →
    ∃ (E' : Type u) (_ : Field E') (_ : Algebra F E') (_ : FiniteDimensional F E') (ρ : E₂ →+* E') (z : E'),
      (∀ a : F, ρ (algebraMap F E₂ a) = algebraMap F E' a) ∧ z ^ c = ρ ϖ ∧
      ∀ x : E', ∃ a : ℕ → E₂, x = ∑ t ∈ Finset.range c, ρ (a t) * z ^ t

def PrimesConjugateInNormalExtension : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (F : Type u) [Field F] [Algebra O F] [IsFractionRing O F]
    (N : Type u) [Field N] [Algebra F N] [Algebra O N] [IsScalarTower O F N] [FiniteDimensional F N] [Normal F N]
    (P Q : Ideal (integralClosure O N)), P.IsPrime → Q.IsPrime →
    P.comap (algebraMap O (integralClosure O N)) = Q.comap (algebraMap O (integralClosure O N)) →
    ∃ σ : N ≃ₐ[F] N, ∀ b b' : integralClosure O N, (b' : N) = σ (b : N) → (b ∈ Q ↔ b' ∈ P)

def PlaceInducedByEmbedding : Prop :=
  ∀ (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra k O] [Algebra O F] [IsScalarTower k O F] [IsFractionRing O F] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → ∀ (E' : Type u) [Field E'] [Algebra F E'] [FiniteDimensional F E']
      (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (e : O' →+* E'),
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsDominatingDVR (O := O) (F := F) O' e →
      ∃ τ : E' →+* g.Eb, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) g ι τ ∧ ∀ x : E', (∃ y : O', e y = x) ↔ g.vE (τ x) ≤ 1

def PlaceInducedByEmbeddingOfPrimesConjugate : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbedding.{u}

def ExistsLevelAdjoiningRoot : Prop :=
  ∀ (k : Type u) [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (L₂ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (c : ℕ) (z : g.Eb), 1 ≤ c → z ^ c = L₂.ϖ →
    ∃ L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g, L₀.ϖ = z ∧ L₀.E = L₂.E ⊔ IntermediateField.adjoin k {z}

theorem exists_places_at_ramified_levels_of_placeInducedByEmbedding (ha : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FiniteEmbeddingsOver.{u}) (hb : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsFiniteExtensionContainingLevels.{u}) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.{u}) (hd : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsLevelOfEmbeddingOfUniformizer.{u}) (he : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsExtensionAdjoiningRoot.{u})
    (hf : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbedding.{u}) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsLevelAdjoiningRoot.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsExtensionWithPlacesAtRamifiedLevels.{u} := by
  intro p _ k _ _ _ F _ _ m O _ _ _ _ _ _ _ g ι _ _ hG La
  obtain ⟨E₂, i1, i2, i3, hN⟩ := hb k F m O g ι hG La
  obtain ⟨ϖ, hϖ⟩ := hc k F m O g ι hG E₂
  choose L₂ hL₂E hL₂ϖ using fun (i : Fin m) (a : {τ : E₂ →+* (g i).Eb // Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) (g i) (ι i) τ}) =>
    hd k F (O i) (g i) (ι i) (hG i) E₂ a.1 ϖ a.2 (hϖ i a.1 a.2)
  refine ⟨fun i => {τ : E₂ →+* (g i).Eb // Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) (g i) (ι i) τ}, fun i => ha k F (O i) (g i) (ι i) (hG i) E₂, L₂,
    fun i a x hx => (hL₂E i a x).2 (hN i a.1 a.2 x hx), fun c hc1 => ?_⟩
  obtain ⟨E', j1, j2, j3, ρ, z, hρ, hz, hgen⟩ := he F E₂ ϖ c hc1
  refine ⟨E', j1, j2, j3, fun i O' _ _ _ _ e hO' => ?_⟩
  obtain ⟨τ', hτ', hval⟩ := hf k F (O i) (g i) (ι i) (hG i) E' O' e hO'
  have hτ : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) (g i) (ι i) (τ'.comp ρ) := fun a => by
    rw [RingHom.comp_apply, hρ]; exact hτ' a
  have hpow : (τ' z) ^ c = (L₂ i ⟨τ'.comp ρ, hτ⟩).ϖ := by
    rw [hL₂ϖ, ← map_pow, hz]; rfl
  obtain ⟨L₀, h0ϖ, h0E⟩ := hg k (g i) (L₂ i ⟨τ'.comp ρ, hτ⟩) c (τ' z) hc1 hpow
  have hrange : ∀ x : (g i).Eb, x ∈ L₀.E ↔ ∃ w : E', τ' w = x := by
    intro x
    rw [h0E]
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_eq_sum_pow_of_mem_sup_adjoin (L₂ i ⟨τ'.comp ρ, hτ⟩).E (τ' z) c (by omega)
        (by rw [hpow]; exact (L₂ i ⟨τ'.comp ρ, hτ⟩).mem) x hx
      choose b hb using fun t => (hL₂E i ⟨τ'.comp ρ, hτ⟩ (a t)).1 (ha t)
      refine ⟨∑ t ∈ Finset.range c, ρ (b t) * z ^ t, ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, map_pow, ← hb t]; rfl
    · rintro ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := hgen w
      rw [map_sum]
      refine sum_mem fun t _ => ?_
      rw [map_mul, map_pow]
      refine mul_mem ((le_sup_left : (L₂ i ⟨τ'.comp ρ, hτ⟩).E ≤ _) ((hL₂E i ⟨τ'.comp ρ, hτ⟩ _).2 ⟨a t, rfl⟩)) (pow_mem ?_ t)
      exact (le_sup_right : IntermediateField.adjoin k {τ' z} ≤ _) (IntermediateField.mem_adjoin_simple_self k (τ' z))
  refine ⟨⟨τ'.comp ρ, hτ⟩, L₀, τ'.comp e, by rw [h0ϖ]; exact hpow, by rw [h0ϖ]; exact h0E,
    τ'.injective.comp hO'.1, fun a => ?_, fun x => ?_⟩
  · rw [RingHom.comp_apply, hO'.2.2.1 a]; exact hτ' a
  · constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(hrange _).2 ⟨e y, rfl⟩, (hval (e y)).1 ⟨y, rfl⟩⟩
    · rintro ⟨hx, hx1⟩
      obtain ⟨w, rfl⟩ := (hrange x).1 hx
      obtain ⟨y, rfl⟩ := (hval w).2 hx1
      exact ⟨y, rfl⟩

theorem exists_places_at_ramified_levels_of_primesConjugate (ha : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FiniteEmbeddingsOver.{u}) (hb : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsFiniteExtensionContainingLevels.{u}) (hc : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.{u}) (hd : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsLevelOfEmbeddingOfUniformizer.{u}) (he : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsExtensionAdjoiningRoot.{u})
    (hf1 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension.{u}) (hf2 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate.{u}) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsLevelAdjoiningRoot.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsExtensionWithPlacesAtRamifiedLevels.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.exists_places_at_ramified_levels_of_placeInducedByEmbedding ha hb hc hd he (hf2 hf1) hg

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
