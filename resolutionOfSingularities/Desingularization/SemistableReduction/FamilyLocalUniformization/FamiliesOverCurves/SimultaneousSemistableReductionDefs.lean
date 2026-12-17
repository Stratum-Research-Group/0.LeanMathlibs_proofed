import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ComponentFunctionFields
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def SemistableReductionAtLargeLevels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra k O] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb),
    Algebra.EssFiniteType k O → Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE → Desingularization.SemistableReduction.LevelSubrings.ExistsLogCoordinateBlowup g →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ La : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g, ∀ L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g, La ≤ L₂₀ →
        ∃ (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)) (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ)
          (le : Fin n → Fin n → Prop) (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)),
          Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex n r Vc ℓ le gm ∧
          ∀ (c : ℕ) (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ),
            Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
            ∀ L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g, L₀.ϖ ^ c = L₂₀.ϖ → L₀.E = L₂₀.E ⊔ IntermediateField.adjoin k {L₀.ϖ} →
              ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (j : O' →+* g.Eb),
                Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield g ι L₀ O' j → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrictlySemistableBlowup O' f

def KnudsenMumfordWatermanFiniteFamily : Prop :=
  Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → ∀ (A : Type u) [Finite A] (n : A → ℕ) (r : (a : A) → Fin (n a) → ℕ)
    (Vc : (a : A) → (j : Fin (n a)) → Finset (Fin (r a j) → ℤ)) (ℓ : (a : A) → (j : Fin (n a)) → (Fin (r a j) → ℤ) →+ ℤ)
    (le : (a : A) → Fin (n a) → Fin (n a) → Prop)
    (gm : (a : A) → (j' j : Fin (n a)) → (Fin (r a j') → ℤ) →+ (Fin (r a j) → ℤ)),
    (∀ a, Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsConicalPolyhedralComplex (n a) (r a) (Vc a) (ℓ a) (le a) (gm a)) →
    ∃ c : ℕ, 1 ≤ c ∧ ∀ a, ∃ (T : (j : Fin (n a)) → Finset (Finset (Fin (r a j) → ℤ))) (ω : (j : Fin (n a)) → (Fin (r a j) → ℤ) → ℤ),
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation (n a) (r a) (Vc a) (ℓ a) (le a) (gm a) c T ω

def IsDominatingDVR {O F E' : Type u} [CommRing O] [Field F] [Algebra O F] [Field E'] [Algebra F E']
    (O' : Type u) [CommRing O'] [Algebra O O'] (e : O' →+* E') : Prop :=
  Function.Injective e ∧ (∀ x : E', ∃ a b : O', b ≠ 0 ∧ x = e a / e b) ∧
    (∀ a : O, e (algebraMap O O' a) = algebraMap F E' (algebraMap O F a)) ∧ IsLocalHom (algebraMap O O')

def ExistsExtensionWithPlacesAtRamifiedLevels : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (F : Type u) [Field F] [Algebra k F]
    (m : ℕ) (O : Fin m → Type u) [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, IsDiscreteValuationRing (O i)]
    [∀ i, Algebra k (O i)] [∀ i, Algebra (O i) F] [∀ i, IsScalarTower k (O i) F] [∀ i, IsFractionRing (O i) F]
    (g : Fin m → Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : ∀ i, O i →ₐ[k] (g i).Eb),
    (∀ i, Algebra.EssFiniteType k (O i)) → (∀ i, Function.Surjective (algebraMap k (IsLocalRing.ResidueField (O i)))) →
    (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsGroundOf (O i) (g i) (ι i)) → ∀ La : ∀ i, Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield (g i),
    ∃ (J : Fin m → Type u) (_ : ∀ i, Finite (J i)) (L₂ : ∀ i, J i → Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield (g i)), (∀ i a, La i ≤ L₂ i a) ∧
      ∀ c : ℕ, 1 ≤ c → ∃ (E' : Type u) (_ : Field E') (_ : Algebra F E') (_ : FiniteDimensional F E'),
        ∀ (i : Fin m) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (O i) O'] (e : O' →+* E'),
          Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsDominatingDVR (O := O i) (F := F) O' e →
          ∃ (a : J i) (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield (g i)) (j : O' →+* (g i).Eb), L₀.ϖ ^ c = (L₂ i a).ϖ ∧
            L₀.E = (L₂ i a).E ⊔ IntermediateField.adjoin k {L₀.ϖ} ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsValuationRingOfDiscretelyValuedSubfield (g i) (ι i) L₀ O' j

def SimultaneousSemistableReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (F : Type u) [Field F] [Algebra k F]
    (m : ℕ) (O : Fin m → Type u) [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)] [∀ i, IsDiscreteValuationRing (O i)]
    [∀ i, Algebra k (O i)] [∀ i, Algebra (O i) F] [∀ i, IsScalarTower k (O i) F] [∀ i, IsFractionRing (O i) F]
    (X : Fin m → Scheme.{u}) (f : ∀ i, X i ⟶ Spec (CommRingCat.of (O i)))
    [∀ i, IsSeparated (f i)] [∀ i, LocallyOfFiniteType (f i)] [∀ i, QuasiCompact (f i)] [∀ i, Flat (f i)],
    (∀ i, Algebra.EssFiniteType k (O i)) → (∀ i, Function.Surjective (algebraMap k (IsLocalRing.ResidueField (O i)))) →
    (∀ i, Smooth (Limits.pullback.snd (f i) (Spec.map (CommRingCat.ofHom (algebraMap (O i) (FractionRing (O i))))))) →
    ∃ (E' : Type u) (_ : Field E') (_ : Algebra F E') (_ : FiniteDimensional F E'),
      ∀ (i : Fin m) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra (O i) O'] (e : O' →+* E'),
        Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsDominatingDVR (O := O i) (F := F) O' e → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStrictlySemistableBlowup O' (f i)

def GoodModelForAllGrounds : Prop :=
  Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u} → Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE ∧ Desingularization.SemistableReduction.LevelSubrings.ExistsLogCoordinateBlowup g

theorem simultaneousSemistableReduction_of_goodModels (hG : Desingularization.SemistableReduction.LevelSubrings.ExistsValuedGroundOfDVR.{u}) (hM : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.GoodModelForAllGrounds.{u}) (hP : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SemistableReductionAtLargeLevels.{u}) (hC : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.KnudsenMumfordWatermanFiniteFamily.{u}) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsExtensionWithPlacesAtRamifiedLevels.{u})
    (hTR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) (hK : Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousSemistableReduction.{u} := by
  intro p _ k _ _ _ F _ _ m O _ _ _ _ _ _ _ X f _ _ _ _ hft hres hsm
  choose g ι hg using fun i => hG p k (O i) (hft i) (hres i)
  choose La hLa using fun i => hP p k (O i) (g i) (ι i) (hft i) (hg i) (hM hTR hK p k (g i)).1 (hM hTR hK p k (g i)).2 (X i) (f i) (hsm i)
  obtain ⟨J, hJ, L₂, hle, hE⟩ := hF p k F m O g ι hft hres hg La
  choose n r Vc ℓ le gm hCC hout using fun (x : Σ i, J i) => hLa x.1 (L₂ x.1 x.2) (hle x.1 x.2)
  obtain ⟨c, hc, hT⟩ := hC hK (Σ i, J i) n r Vc ℓ le gm hCC
  obtain ⟨E', i1, i2, i3, hE'⟩ := hE c hc
  refine ⟨E', i1, i2, i3, fun i O' _ _ _ _ e he => ?_⟩
  obtain ⟨a, L₀, j, h1, h2, h3⟩ := hE' i O' e he
  obtain ⟨T, ω, hO⟩ := hT ⟨i, a⟩
  exact hout ⟨i, a⟩ c T ω hO L₀ h1 h2 O' j h3

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
