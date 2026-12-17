import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentAfterLocalization
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.JetTubes.TruncatedLifts.ReductionModuloPowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

noncomputable section

def PointExtendsToLocalization : Prop :=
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
      ∀ (x : K) (hx : x ∈ secondChart (K := K) cc nnG i l), x ∈ nonZeroDivisors K → IsUnit (P₀ ⟨x, hx⟩) →
        ∃ P₁ : adjoinInverse (secondChart (K := K) cc nnG i l) x →+* HahnRing κ,
          (∀ z : secondChart (K := K) cc nnG i l,
            P₁ ⟨(z : K), (Algebra.subset_adjoin (Set.mem_union_left _ z.2) : (z : K) ∈ adjoinInverse (secondChart (K := K) cc nnG i l) x)⟩ =
              P₀ z) ∧ PointLiesOver P P₁

def BoundAttainedOnGeneratorChart : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type)
    [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι)
    (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (s : Finset ℕ) (e : ℕ → K),
    IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e → ArcsLiftToCharts.{u} → JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    ∀ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔠 →
      c' ∈ 𝔠 * IS → ∀ (hnz : c * c' ∈ nonZeroDivisors A)
      (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'), IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ →
      ∀ g ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e),
        awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))) ∈ nonZeroDivisors K →
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (P₀ : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g →+* HahnRing κ), S.IsGoodPoint P t → PointLiesOver P P₀ →
        ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
          ∃ h : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g, (h : K) ∈ valuationBoundedSet S Ach J d (normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g) ∧ setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ hahnNorm (P₀ h)

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma integralOver_mul {I J : Ideal A} {a : A} (ha : a ∈ I) {x : K} (hx : IsIntegralOverIdeal J x) :
    IsIntegralOverIdeal (I * J) (algebraMap A K a * x) := by
  obtain ⟨n, c, hc, hsum⟩ := hx
  refine ⟨n, fun i => a ^ i * c i, fun i => ?_, ?_⟩
  · rw [mul_pow]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha i) (hc i)
  · have hterm : ∀ i ∈ Finset.range (n + 1),
        algebraMap A K (a ^ (i + 1) * c (i + 1)) * (algebraMap A K a * x) ^ (n - i) =
          algebraMap A K a ^ (n + 1) * (algebraMap A K (c (i + 1)) * x ^ (n - i)) := by
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hexp : n + 1 = (i + 1) + (n - i) := by omega
      rw [map_mul, map_pow, mul_pow, hexp, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, ← mul_add, hsum, mul_zero]

lemma homogeneousElement_congr (Q : BigradedData A K) {ν ν' : ℕ × ℕ} {x y : K} (hν : ν = ν') (hxy : x = y) (hx : x ∈ Q.piece ν)
    (hy : y ∈ Q.piece ν') : Q.generator hx = Q.generator hy := by
  subst hν
  subst hxy
  rfl

end

theorem valuation_lt_one_of_mem_centre {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m} {𝔠 IS : Ideal A} (hR : IsReesData Q 𝔠 IS)
    {κ : Type u} [Field κ] [Algebra k κ] {P : Q.FibrePoint (HahnRing κ)} {t : HahnRing κ} (hG : S.IsGoodPoint P t) {X : Subalgebra A K}
    {P₀ : X →+* HahnRing κ} (hO : PointLiesOver P P₀) {a : A} (ha : a ∈ IS) : hahnNorm (P₀ (algebraMap A X a)) < 1 := by
  obtain ⟨-, hpiece⟩ := hR
  obtain ⟨-, hpar, -, -, ht1⟩ := hG
  rw [PointLiesOver] at hO
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  have hu₁ : IsUnit (P.eval (Q.generator h₁)) := isUnit_of_mul_isUnit_left hu
  have hm₁ : m₁ ∈ (Q.piece (n + 1, 0) : Set K) := h₁
  rw [hpiece] at hm₁
  have hint : IsIntegralOverIdeal (IS * (𝔠 ^ (n + 1 + 0) * IS ^ 0)) (algebraMap A K a * m₁) :=
    integralOver_mul ha hm₁
  have hid : IS * (𝔠 ^ (n + 1 + 0) * IS ^ 0) = 𝔠 ^ (n + (0 + 1)) * IS ^ (0 + 1) := by ring
  rw [hid] at hint
  have hmemS : algebraMap A K a * m₁ ∈ (Q.piece (n, 0 + 1) : Set K) := by
    rw [hpiece]
    exact hint
  have hmem : algebraMap A K a * m₁ ∈ Q.piece (n, 0 + 1) := hmemS
  have hlie := hO.1 (algebraMap A X a) (n + 1, 0) (algebraMap A K a * m₁) m₁ (Q.piece_step n 0 hmem) h₁
    (by simp) hu₁.ne_zero
  have hstep := hpar n 0 (algebraMap A K a * m₁) hmem
  have key := congrArg hahnNorm (hlie.symm.trans hstep)
  rw [hahnNorm_mul, hahnNorm_mul, isUnit_iff_hahnNorm_eq_one.mp hu₁, mul_one] at key
  rw [key]
  calc hahnNorm t * hahnNorm (P.eval (Q.generator hmem)) ≤ hahnNorm t * 1 :=
        mul_le_mul_of_nonneg_left (hahnNorm_le_one _) (hahnNorm_nonneg _)
    _ < 1 := by rw [mul_one]; exact ht1

private lemma pointLiesOver_comp_inclusion {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {κ : Type u} [Field κ] {P : Q.FibrePoint (HahnRing κ)} {X Y : Subalgebra A K}
    (hXY : X ≤ Y) {P₁ : Y →+* HahnRing κ} (hO : PointLiesOver P P₁) :
    PointLiesOver P (P₁.comp (Subalgebra.inclusion hXY).toRingHom) := by
  rw [PointLiesOver] at hO ⊢
  obtain ⟨h1, h2⟩ := hO
  exact ⟨fun f ν xa xb ha hb hf hne => h1 (Subalgebra.inclusion hXY f) ν xa xb ha hb hf hne,
    fun f => h2 (Subalgebra.inclusion hXY f)⟩

theorem boundedValuationSet_mono {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
    {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) {R R' : Subalgebra A K} (hRR : R ≤ R') {f : K}
    (hf : f ∈ valuationBoundedSet S Ach J d R) : f ∈ valuationBoundedSet S Ach J d R' := by
  unfold valuationBoundedSet at hf ⊢
  obtain ⟨hfR, hb⟩ := hf
  refine ⟨hRR hfR, ?_⟩
  intro κ _ _ hκ P t P₀ hG hO i₀ y hy
  exact hb κ hκ P t (P₀.comp (Subalgebra.inclusion hRR).toRingHom) hG (pointLiesOver_comp_inclusion hRR hO) i₀ y hy

private def normLtOneIdeal {κ : Type u} [Field κ] {R : Type u} [CommRing R] (φ : R →+* HahnRing κ) : Ideal R where
  carrier := {f | hahnNorm (φ f) < 1}
  add_mem' {a b} ha hb := by
    show hahnNorm (φ (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (hahnNorm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by
    show hahnNorm (φ 0) < 1
    rw [map_zero, hahnNorm_zero]
    exact zero_lt_one
  smul_mem' c x hx := by
    show hahnNorm (φ (c * x)) < 1
    have hx' : hahnNorm (φ x) < 1 := hx
    rw [map_mul, hahnNorm_mul]
    calc hahnNorm (φ c) * hahnNorm (φ x) ≤ 1 * hahnNorm (φ x) :=
          mul_le_mul_of_nonneg_right (hahnNorm_le_one _) (hahnNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx'

private lemma normLtOneIdeal_isPrime {κ : Type u} [Field κ] {R : Type u} [CommRing R] (φ : R →+* HahnRing κ) :
    (normLtOneIdeal φ).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    show ¬ hahnNorm (φ 1) < 1
    rw [map_one, hahnNorm_one]
    exact lt_irrefl 1
  · intro a b hab
    have hab' : hahnNorm (φ (a * b)) < 1 := hab
    rw [map_mul, hahnNorm_mul] at hab'
    show hahnNorm (φ a) < 1 ∨ hahnNorm (φ b) < 1
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    nlinarith [hcon.1, hcon.2, hahnNorm_nonneg (φ a), hahnNorm_nonneg (φ b)]

theorem boundAttainedAfterLocalization_of (hE : PointExtendsToLocalization.{u}) (hH : BoundAttainedOnGeneratorChart.{u}) : BoundAttainedAfterLocalization.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hArc hJet
    mc cc hspan hcc mn nnG hcov hloc i l κ _ _ hκ P t P₀ hG hO
  have hIS : Ideal.map (algebraMap A (secondChart (K := K) cc nnG i l)) IS ≤ normLtOneIdeal P₀ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact valuation_lt_one_of_mem_centre (S := S) hR hG hO ha
  obtain ⟨c, c', hc, hc', hc𝔠, hc'𝔠, hnz, ρ, hρinv, g, hg, hgK, x, hx, t', hxP, hxK, -, ht'X, hadj⟩ :=
    hloc i l (normLtOneIdeal P₀) (normLtOneIdeal_isPrime P₀) hIS
  have hxU : IsUnit (P₀ ⟨x, hx⟩) := by
    rw [isUnit_iff_hahnNorm_eq_one]
    exact le_antisymm (hahnNorm_le_one _) (not_lt.mp hxP)
  have hxUK : IsUnit x := SubalgebraLocalization.isUnit_of_mem_nonZeroDivisors (A := A) hxK
  obtain ⟨P₁, hP₁, hO₁⟩ := hE k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc hJet
    mc cc hspan hcc mn nnG hcov hloc i l κ hκ P t P₀ hG hO x hx hxK hxU
  have hXg : normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g ≤
      adjoinInverse (secondChart (K := K) cc nnG i l) x := by
    rw [hadj]
    intro z hz
    exact Algebra.subset_adjoin (Set.mem_union_left _ hz)
  obtain ⟨i₀, y, hy, h, hhB, hle⟩ := hH k p A K hft hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hArc
    hJet mc cc hspan hcc c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hρinv g hg hgK κ hκ P t
    (P₁.comp (Subalgebra.inclusion hXg).toRingHom) hG (pointLiesOver_comp_inclusion hXg hO₁)
  have hspanA : (h : K) ∈ Submodule.span (adjoinInverse (secondChart (K := K) cc nnG i l) x) {1} :=
    Submodule.mem_span_singleton.mpr ⟨⟨(h : K), hXg h.2⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  obtain ⟨N, hNspan⟩ := exists_pow_mul_mem_span (secondChart (K := K) cc nnG i l) hx hxUK {1} hspanA
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hNspan
  have hNX : x ^ N * (h : K) ∈ secondChart (K := K) cc nnG i l := by
    rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact r.2
  have hxA : x ∈ adjoinInverse (secondChart (K := K) cc nnG i l) x :=
    Algebra.subset_adjoin (Set.mem_union_left _ hx)
  refine ⟨x, hx, hxK, hxU, (h : K), boundedValuationSet_mono S Ach J d hXg hhB, N, hNX, i₀, y, hy, ?_⟩
  refine le_of_le_of_eq hle ?_
  have e1 : P₀ ⟨x ^ N * (h : K), hNX⟩ = P₁ (⟨x, hxA⟩ ^ N * ⟨(h : K), hXg h.2⟩) :=
    (hP₁ ⟨_, hNX⟩).symm.trans (congrArg P₁ (Subtype.ext (by simp)))
  have e3 : P₁ ⟨x, hxA⟩ = P₀ ⟨x, hx⟩ := hP₁ ⟨x, hx⟩
  rw [e1, map_mul, map_pow, e3, hahnNorm_mul, isUnit_iff_hahnNorm_eq_one.mp (hxU.pow N), one_mul]
  rfl

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
