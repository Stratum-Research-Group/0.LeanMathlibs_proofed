import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

variable {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

def SatisfiesValuationBound (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (X : Subalgebra A K) (f : X) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ)
    (P₀ : X →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
    ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) →
      hahnNorm (P₀ f) ≤ setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d

lemma normOnSet_nonneg {R : Type u} [CommRing R] [Algebra k R] {κ : Type u} [Field κ] [Algebra k κ]
    (z : R →ₐ[k] HahnRing κ) (s : Set R) : 0 ≤ setNorm z s := by
  unfold setNorm
  apply Real.sSup_nonneg
  rintro _ ⟨r, -, rfl⟩
  exact hahnNorm_nonneg _

def boundedValuationIdeal (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (X : Subalgebra A K) : Ideal X where
  carrier := {f | SatisfiesValuationBound S Ach J d X f}
  add_mem' {a b} ha hb := by
    intro κ _ _ hκ P t P₀ hP hO i₀ y hy
    rw [map_add]
    exact (hahnNorm_add_le_max _ _).trans (max_le (ha κ hκ P t P₀ hP hO i₀ y hy) (hb κ hκ P t P₀ hP hO i₀ y hy))
  zero_mem' := by
    intro κ _ _ hκ P t P₀ hP hO i₀ y hy
    rw [map_zero, hahnNorm_zero]; exact pow_nonneg (normOnSet_nonneg _ _) _
  smul_mem' c x hx := by
    intro κ _ _ hκ P t P₀ hP hO i₀ y hy
    rw [smul_eq_mul, map_mul, hahnNorm_mul]
    calc hahnNorm (P₀ c) * hahnNorm (P₀ x) ≤ 1 * hahnNorm (P₀ x) := mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hx κ hκ P t P₀ hP hO i₀ y hy

lemma mem_boundedValuationIdeal {S : JetSetup k A K Q q m} {ι : Type} {Ach : ι → Subalgebra k S.AmbientFunctionField} {J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {d : ℕ}
    {X : Subalgebra A K} {f : X} : f ∈ boundedValuationIdeal S Ach J d X ↔ SatisfiesValuationBound S Ach J d X f := by
  exact Iff.rfl

def BoundAttainedAndSpansAgree : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      (∀ (i : Fin mc) (l : Fin (mn i)) (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (P₀ : secondChart (K := K) cc nnG i l →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
        ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
          ∃ f ∈ boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l),
            setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ hahnNorm (P₀ f)) ∧
      ∀ (i : Fin mc) (l : Fin (mn i)) (i' : Fin mc) (l' : Fin (mn i')),
        Submodule.span (Algebra.adjoin A ((secondChart (K := K) cc nnG i l : Set K) ∪ secondChart cc nnG i' l'))
            (Subtype.val '' (boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l) : Set (secondChart (K := K) cc nnG i l))) =
          Submodule.span (Algebra.adjoin A ((secondChart (K := K) cc nnG i l : Set K) ∪ secondChart cc nnG i' l'))
            (Subtype.val '' (boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i' l') : Set (secondChart (K := K) cc nnG i' l')))

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
