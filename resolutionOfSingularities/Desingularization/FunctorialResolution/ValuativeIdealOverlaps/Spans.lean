import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealOverlaps

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

def SpansAgreeOnOverlaps : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (i' : Fin mc) (l' : Fin (mn i')),
        Submodule.span (Algebra.adjoin A ((secondChart (K := K) cc nnG i l : Set K) ∪ secondChart cc nnG i' l'))
            (Subtype.val '' (boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l) : Set (secondChart (K := K) cc nnG i l))) =
          Submodule.span (Algebra.adjoin A ((secondChart (K := K) cc nnG i l : Set K) ∪ secondChart cc nnG i' l'))
            (Subtype.val '' (boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i' l') : Set (secondChart (K := K) cc nnG i' l')))

def IdealLocalizes : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (h : K) (_ : h ∈ secondChart (K := K) cc nnG i l), h ∈ nonZeroDivisors K →
        ∀ f ∈ boundedValuationIdeal S Ach J d (adjoinInverse (secondChart (K := K) cc nnG i l) h),
          (f : K) ∈ Submodule.span (adjoinInverse (secondChart (K := K) cc nnG i l) h)
            (Subtype.val '' (boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l) : Set (secondChart (K := K) cc nnG i l)))

def OverlapIsLocalization : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K] (IS : Ideal A)
    (mc : ℕ) (cc : Fin mc → A), (∀ i, cc i ∈ nonZeroDivisors A) → ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K),
    SecondGeneratorsCover IS cc nnG → ∀ (i : Fin mc) (l : Fin (mn i)) (i' : Fin mc) (l' : Fin (mn i')),
      ∃ h ∈ secondChart (K := K) cc nnG i l, h ∈ nonZeroDivisors K ∧
        Algebra.adjoin A ((secondChart (K := K) cc nnG i l : Set K) ∪ secondChart cc nnG i' l') = adjoinInverse (secondChart (K := K) cc nnG i l) h

section

variable {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
  (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)

lemma boundedValuationIdeal_mono {X R : Subalgebra A K} (hXR : X ≤ R) {f : X} (hf : f ∈ boundedValuationIdeal S Ach J d X) :
    (⟨f, hXR f.2⟩ : R) ∈ boundedValuationIdeal S Ach J d R := by
  intro κ _ _ hκ P t P₀ hP hO i₀ y hy
  refine hf κ hκ P t (P₀.comp (Subalgebra.inclusion hXR).toRingHom) hP ⟨fun f' ν xa xb ha hb hfx hne =>
    hO.1 (Subalgebra.inclusion hXR f') ν xa xb ha hb hfx hne, fun f' => hO.2 (Subalgebra.inclusion hXR f')⟩ i₀ y hy

lemma image_boundedValuationIdeal_subset {X R : Subalgebra A K} (hXR : X ≤ R) :
    Subtype.val '' (boundedValuationIdeal S Ach J d X : Set X) ⊆ Subtype.val '' (boundedValuationIdeal S Ach J d R : Set R) := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨_, boundedValuationIdeal_mono S Ach J d hXR hf, rfl⟩

lemma span_boundedValuationIdeal_eq {X R : Subalgebra A K} (hXR : X ≤ R)
    (hloc : ∀ f ∈ boundedValuationIdeal S Ach J d R, (f : K) ∈ Submodule.span R (Subtype.val '' (boundedValuationIdeal S Ach J d X : Set X))) :
    Submodule.span R (Subtype.val '' (boundedValuationIdeal S Ach J d X : Set X)) =
      Submodule.span R (Subtype.val '' (boundedValuationIdeal S Ach J d R : Set R)) := by
  refine le_antisymm (Submodule.span_mono (image_boundedValuationIdeal_subset S Ach J d hXR)) (Submodule.span_le.2 ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact hloc f hf

lemma span_boundedValuationIdeal_localization {X R : Subalgebra A K} {h : K} (hR : R = adjoinInverse X h)
    (hloc : ∀ f ∈ boundedValuationIdeal S Ach J d (adjoinInverse X h),
      (f : K) ∈ Submodule.span (adjoinInverse X h) (Subtype.val '' (boundedValuationIdeal S Ach J d X : Set X))) :
    Submodule.span R (Subtype.val '' (boundedValuationIdeal S Ach J d X : Set X)) =
      Submodule.span R (Subtype.val '' (boundedValuationIdeal S Ach J d R : Set R)) := by
  subst hR
  exact span_boundedValuationIdeal_eq S Ach J d (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hloc

end

theorem spansAgreeOnOverlaps_of (hO : OverlapIsLocalization.{u}) (hL : IdealLocalizes.{u}) : SpansAgreeOnOverlaps.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd mn nnG hN hX i l i' l'
  obtain ⟨h, hhX, hhz, hRe⟩ := hO A K IS mc cc hnzd mn nnG hN i l i' l'
  obtain ⟨h', hhX', hhz', hRe'⟩ := hO A K IS mc cc hnzd mn nnG hN i' l' i l
  have hRe'' : Algebra.adjoin A ((secondChart (K := K) cc nnG i l : Set K) ∪ secondChart cc nnG i' l') =
      adjoinInverse (secondChart (K := K) cc nnG i' l') h' := by
    rw [Set.union_comm]; exact hRe'
  rw [span_boundedValuationIdeal_localization S Ach J d hRe (hL k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc
      cc hspan hnzd mn nnG hN hX i l h hhX hhz),
    span_boundedValuationIdeal_localization S Ach J d hRe'' (hL k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hFF hP mc
      cc hspan hnzd mn nnG hN hX i' l' h' hhX' hhz')]

end

end Desingularization.FunctorialResolution.ValuativeIdealOverlaps
