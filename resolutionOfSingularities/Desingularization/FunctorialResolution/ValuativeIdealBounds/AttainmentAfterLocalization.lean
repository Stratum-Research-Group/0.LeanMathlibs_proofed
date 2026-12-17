import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

def BoundAttainedOnRefinedCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (P₀ : secondChart (K := K) cc nnG i l →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
        ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
          ∃ f ∈ boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l), setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ hahnNorm (P₀ f)

def BoundedSetLocalizes : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (x : K), x ∈ secondChart (K := K) cc nnG i l → x ∈ nonZeroDivisors K →
        valuationBoundedSet S Ach J d (adjoinInverse (secondChart (K := K) cc nnG i l) x) ⊆
          (Submodule.span (adjoinInverse (secondChart (K := K) cc nnG i l) x)
            (Subtype.val '' (boundedValuationIdeal S Ach J d (secondChart (K := K) cc nnG i l) : Set (secondChart (K := K) cc nnG i l))) : Set K)

def BoundAttainedAfterLocalization : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), SecondGeneratorsCover IS cc nnG → SecondChartsLocalizeDoubleCharts k Q 𝔠 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (P₀ : secondChart (K := K) cc nnG i l →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
        ∃ (x : K) (hx : x ∈ secondChart (K := K) cc nnG i l), x ∈ nonZeroDivisors K ∧ IsUnit (P₀ ⟨x, hx⟩) ∧
          ∃ g ∈ valuationBoundedSet S Ach J d (adjoinInverse (secondChart (K := K) cc nnG i l) x), ∃ (N : ℕ) (hN : x ^ N * g ∈ secondChart (K := K) cc nnG i l),
          ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
            setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ hahnNorm (P₀ ⟨x ^ N * g, hN⟩)

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma exists_pow_mul_mem_span (X : Subalgebra A K) {x : K} (hx : x ∈ X) (hu : IsUnit x) (s : Set K) {g : K}
    (hg : g ∈ Submodule.span (adjoinInverse X x) s) : ∃ n : ℕ, x ^ n * g ∈ Submodule.span X s := by
  induction hg using Submodule.span_induction with
  | mem a ha => exact ⟨0, by simpa using Submodule.subset_span ha⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨n₁, h₁⟩ := iha
    obtain ⟨n₂, h₂⟩ := ihb
    refine ⟨n₁ + n₂, ?_⟩
    have e : x ^ (n₁ + n₂) * (a + b) =
        (⟨x ^ n₂, pow_mem hx _⟩ : X) • (x ^ n₁ * a) + (⟨x ^ n₁, pow_mem hx _⟩ : X) • (x ^ n₂ * b) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  | smul r a _ ih =>
    obtain ⟨n, h⟩ := ih
    have hr : (r : K) ∈ Algebra.adjoin A ((X : Set K) ∪ {Ring.inverse x}) := by
      rw [← adjoinInverse.eq_1]; exact r.2
    obtain ⟨b, hb, m, hbm⟩ := SubalgebraLocalization.exists_eq_mul_inverse_pow X hx hu hr
    refine ⟨m + n, ?_⟩
    have e : x ^ (m + n) * (r • a) = (⟨b, hb⟩ : X) • (x ^ n * a) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      rw [hbm]
      calc x ^ (m + n) * (b * Ring.inverse x ^ m * a)
          = b * (x ^ m * Ring.inverse x ^ m) * (x ^ n * a) := by ring
        _ = b * (x ^ n * a) := by rw [SubalgebraLocalization.pow_mul_inverse_pow hu, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ h

lemma mem_span_image_val_iff' (X : Subalgebra A K) (s : Set X) {f : K} (hf : f ∈ X) :
    f ∈ Submodule.span X (Subtype.val '' s) ↔ (⟨f, hf⟩ : X) ∈ Ideal.span s := by
  have himg : (Subtype.val '' s : Set K) = (Algebra.linearMap X K) '' s := rfl
  rw [himg, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyf⟩
    have hy' : y = ⟨f, hf⟩ := Subtype.ext hyf
    subst hy'
    exact hy
  · intro h
    exact ⟨_, h, rfl⟩

private lemma mem_of_mem_span_image_val (X : Subalgebra A K) (s : Set X) {z : K}
    (hz : z ∈ Submodule.span X (Subtype.val '' s)) : z ∈ X := by
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b, _, rfl⟩ := ha
    exact b.2
  | zero => exact X.zero_mem
  | add a b _ _ ha hb => exact X.add_mem ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact X.mul_mem r.2 ha

end

theorem boundAttained_of_localizes (hL : BoundedSetLocalizes.{u}) (hA : BoundAttainedAfterLocalization.{u}) : BoundAttainedOnRefinedCharts.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hfin hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hArc hJet
    mc cc hspan hnzd mn nnG hcov hloc i l κ _ _ hκ P t P₀ hP hO
  obtain ⟨x, hx, hxnzd, hxu, g, hg, N, hN, i₀, y, hy, hbound⟩ :=
    hA k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hJet
      mc cc hspan hnzd mn nnG hcov hloc i l κ hκ P t P₀ hP hO
  have hgspan := hL k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hJet
      mc cc hspan hnzd mn nnG hcov hloc i l x hx hxnzd hg
  have hxU : IsUnit x := SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hxnzd
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_span _ hx hxU _ (SetLike.mem_coe.1 hgspan)
  have hnX := mem_of_mem_span_image_val _ _ hn
  have hI := (mem_span_image_val_iff' _ _ hnX).1 hn
  rw [Ideal.span_eq] at hI
  have hfeq : (⟨x ^ N, pow_mem hx N⟩ : secondChart (K := K) cc nnG i l) * ⟨x ^ n * g, hnX⟩ =
      ⟨x, hx⟩ ^ n * ⟨x ^ N * g, hN⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    ring
  refine ⟨i₀, y, hy, _, Ideal.mul_mem_left _ ⟨x ^ N, pow_mem hx N⟩ hI, ?_⟩
  rw [hfeq, map_mul, hahnNorm_mul, map_pow, isUnit_iff_hahnNorm_eq_one.1 (hxu.pow n), one_mul]
  exact hbound

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
