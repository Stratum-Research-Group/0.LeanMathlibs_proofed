import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

open Desingularization.FunctorialResolution

variable {A : Type u} [CommRing A]

theorem le_normalizedBlowupChart (X : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A) :
    X ≤ normalizedBlowupSubalgebra (X : Set (FractionRing A)) G g := by
  intro x hx
  unfold normalizedBlowupSubalgebra integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact (isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ :
    Algebra.adjoin A ((X : Set (FractionRing A)) ∪ (fun n => n * Ring.inverse g) '' G))))

end Desingularization.FunctorialResolution.BlowupTowerSchemes

namespace Desingularization.FunctorialResolution.Ingredients

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.BlowupTowerSchemes

def BlowupTowerChartsGlue : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [IsReduced A] [Algebra k A]
    [Algebra.FiniteType k A] (m : ℕ) (cc : Fin m → A) (mn : Fin m → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing A)
    (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → FractionRing A),
    let K := FractionRing A
    let ι : A →ₐ[A] K := Algebra.ofId _ _
    let X : Fin m → Subalgebra A K := fun i => normalizedBlowupSubalgebra (Set.range ι) (Set.range (ι ∘ cc)) (ι (cc i))
    let X' : ∀ i, Fin (mn i) → Subalgebra A K := fun i l => normalizedBlowupSubalgebra (X i) (Set.range (nnG i)) (nnG i l)
    let Xp : ∀ i l, Fin (mJ i l) → Subalgebra A K := fun i l l' => normalizedBlowupSubalgebra (X' i l) (Set.range (JG i l)) (JG i l l')
    0 < m → (∀ i, 0 < mn i) → (∀ i l, 0 < mJ i l) →
    (∀ i, cc i ∈ nonZeroDivisors A) →
    (∀ i l, nnG i l ∈ X i ∧ nnG i l ∈ nonZeroDivisors K) →
    (∀ i l l', JG i l l' ∈ X' i l ∧ JG i l l' ∈ nonZeroDivisors K) →
    (∀ i i', Submodule.span (Algebra.adjoin A ((X i : Set K) ∪ X i')) (Set.range (nnG i)) =
      Submodule.span (Algebra.adjoin A ((X i : Set K) ∪ X i')) (Set.range (nnG i'))) →
    (∀ i l i' l', Submodule.span (Algebra.adjoin A ((X' i l : Set K) ∪ X' i' l')) (Set.range (JG i l)) =
      Submodule.span (Algebra.adjoin A ((X' i l : Set K) ∪ X' i' l')) (Set.range (JG i' l'))) →
    ∃ (XX : Scheme.{u}) (π₁ : XX ⟶ Spec (CommRingCat.of A)) (η₁ : Spec (CommRingCat.of K) ⟶ XX)
      (e₁ : ∀ i, Spec (CommRingCat.of (X i)) ⟶ XX),
      IsNormalizedBlowup π₁ (specIdealSheafOfIdeal (Ideal.span (Set.range cc))) ∧ (∀ i, IsOpenImmersion (e₁ i)) ∧
      (⋃ i, Set.range (e₁ i).base) = Set.univ ∧
      η₁ ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap A K)) ∧
      (∀ i, Spec.map (CommRingCat.ofHom (X i).val.toRingHom) ≫ e₁ i = η₁) ∧
      (∀ i, e₁ i ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap A (X i)))) ∧
    ∃ nn : XX.IdealSheafData,
      (∀ i, nn.comap (e₁ i) = specIdealSheafOfIdeal (Ideal.span (((↑) : X i → K) ⁻¹' Set.range (nnG i)))) ∧
    ∃ (X₂ : Scheme.{u}) (π₂ : X₂ ⟶ XX) (η₂ : Spec (CommRingCat.of K) ⟶ X₂)
      (e₂ : ∀ i l, Spec (CommRingCat.of (X' i l)) ⟶ X₂),
      IsNormalizedBlowup π₂ nn ∧ (∀ i l, IsOpenImmersion (e₂ i l)) ∧
      (⋃ i, ⋃ l, Set.range (e₂ i l).base) = Set.univ ∧
      η₂ ≫ π₂ = η₁ ∧
      (∀ i l, Spec.map (CommRingCat.ofHom (X' i l).val.toRingHom) ≫ e₂ i l = η₂) ∧
      (∀ i l, e₂ i l ≫ π₂ =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_normalizedBlowupChart (X i) (Set.range (nnG i)) (nnG i l)))) ≫ e₁ i) ∧
    ∃ J' : X₂.IdealSheafData,
      (∀ i l, J'.comap (e₂ i l) = specIdealSheafOfIdeal (Ideal.span (((↑) : X' i l → K) ⁻¹' Set.range (JG i l)))) ∧
    ∃ (X₃ : Scheme.{u}) (π₃ : X₃ ⟶ X₂) (η₃ : Spec (CommRingCat.of K) ⟶ X₃)
      (e₃ : ∀ i l l', Spec (CommRingCat.of (Xp i l l')) ⟶ X₃),
      IsNormalizedBlowup π₃ J' ∧ (∀ i l l', IsOpenImmersion (e₃ i l l')) ∧
      (⋃ i, ⋃ l, ⋃ l', Set.range (e₃ i l l').base) = Set.univ ∧
      η₃ ≫ π₃ = η₂ ∧
      (∀ i l l', Spec.map (CommRingCat.ofHom (Xp i l l').val.toRingHom) ≫ e₃ i l l' = η₃) ∧
      (∀ i l l', e₃ i l l' ≫ π₃ = Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (le_normalizedBlowupChart (X' i l) (Set.range (JG i l)) (JG i l l')))) ≫ e₂ i l)

end Desingularization.FunctorialResolution.Ingredients
