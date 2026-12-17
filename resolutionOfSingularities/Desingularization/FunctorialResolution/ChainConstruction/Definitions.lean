import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def normalizedBlowupSubalgebra (X G : Set K) (g : K) : Subalgebra A K :=
  (integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) K).restrictScalars A

def centerChart {mc : ℕ} (cc : Fin mc → A) (b : A) : Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (Set.range (algebraMap A K)) (Set.range (algebraMap A K ∘ cc)) (algebraMap A K b)

def secondChart {mc : ℕ} (cc : Fin mc → A) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc) (l : Fin (mn i)) :
    Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (centerChart (K := K) cc (cc i) : Set K) (Set.range (nnG i)) (nnG i l)

def adjoinInverse (R : Subalgebra A K) (t : K) : Subalgebra A K :=
  Algebra.adjoin A ((R : Set K) ∪ {Ring.inverse t})

def awayToFraction [IsLocalization (nonZeroDivisors A) K] (x : A) (hx : x ∈ nonZeroDivisors A) :
    Localization.Away (algebraMap A K x) →+* K :=
  IsLocalization.Away.lift (S := Localization.Away (algebraMap A K x)) (algebraMap A K x) (g := RingHom.id K)
    (by simpa using IsLocalization.map_units K (⟨x, hx⟩ : nonZeroDivisors A))

open Classical in
def degreeZeroElement (Q : BigradedData A K) (x : K) : Q.bigradedAlgebra := if h : x ∈ Q.piece 0 then Q.generator h else 0

def weightedFittingIdeal (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (s : Finset ℕ) (e : ℕ → K) : Ideal (Q.Chart h₁ h₂) :=
  ∑ D ∈ s, Ideal.span {algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (degreeZeroElement Q (e D))} *
    (Ideal.span {Q.chartParameter h₁ h₂} * chartFittingIdeal k Q h₁ h₂ D)

def IsDimensionDecomposition (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) (s : Finset ℕ) (e : ℕ → K) : Prop :=
  (∀ D ∈ s, e D ∈ Q.piece 0 ∧ IsIdempotentElem (e D)) ∧ (∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → e D * e D' = 0) ∧
    ∑ D ∈ s, e D = 1 ∧ ∀ D ∈ s, ∀ Qe : BigradedData A (Localization.Away (e D)), IsRestriction Q (e D) Qe → HasRelativeDimension k Qe D

def IsInvariantChartEmbedding (Q : BigradedData A K) (𝔠 IS : Ideal A) (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc') :
    Prop :=
  Function.Injective ρ ∧
  (∀ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)) (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')),
    (y : Localization.Away (algebraMap A K (c * c'))) =
        algebraMap K _ x * IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ j →
      ρ y = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ∧
  ∀ z : Q.Chart hc hc', (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      z = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ↔
    z ∈ Set.range ρ

def SecondGeneratorsCover (IS : Ideal A) {mc : ℕ} (cc : Fin mc → A) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) : Prop :=
  (∀ i l, nnG i l ∈ centerChart (K := K) cc (cc i) ∧ nnG i l ∈ nonZeroDivisors K) ∧
  (∀ i l, nnG i l ∈ Submodule.span (centerChart (K := K) cc (cc i)) (algebraMap A K '' (IS : Set A))) ∧
  (∃ e : ℕ, ∀ i, ∀ s ∈ IS ^ e, algebraMap A K s ∈ Submodule.span (centerChart (K := K) cc (cc i)) (Set.range (nnG i))) ∧
  (∀ i i', Submodule.span (Algebra.adjoin A ((centerChart (K := K) cc (cc i) : Set K) ∪ centerChart (K := K) cc (cc i'))) (Set.range (nnG i)) =
    Submodule.span (Algebra.adjoin A ((centerChart (K := K) cc (cc i) : Set K) ∪ centerChart (K := K) cc (cc i'))) (Set.range (nnG i')))

def ThirdGeneratorsCover (IS : Ideal A) {mc : ℕ} (cc : Fin mc → A) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K)
    {mJ : ∀ i, Fin (mn i) → ℕ} (JG : ∀ i l, Fin (mJ i l) → K) : Prop :=
  (∀ i l l', JG i l l' ∈ secondChart cc nnG i l ∧ JG i l l' ∈ nonZeroDivisors K) ∧
  (∃ e : ℕ, ∀ i l, ∀ s ∈ IS ^ e, algebraMap A K s ∈ Submodule.span (secondChart cc nnG i l) (Set.range (JG i l))) ∧
  (∀ i l i' l', Submodule.span (Algebra.adjoin A ((secondChart cc nnG i l : Set K) ∪ secondChart cc nnG i' l')) (Set.range (JG i l)) =
    Submodule.span (Algebra.adjoin A ((secondChart cc nnG i l : Set K) ∪ secondChart cc nnG i' l')) (Set.range (JG i' l')))

def SecondGeneratorsMatchCharts (k : Type u) [Field k] [Algebra k A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (𝔠 IS : Ideal A)
    (s : Finset ℕ) (e : ℕ → K) {mc : ℕ} (cc : Fin mc → A) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) : Prop :=
  ∀ (i : Fin mc) (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)),
    c ∈ 𝔠 → c' ∈ 𝔠 * IS → ∀ (hnz : c * c' ∈ nonZeroDivisors A)
    (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc'), IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ →
      Submodule.span (Algebra.adjoin A ((centerChart (K := K) cc (cc i) : Set K) ∪ centerChart (K := K) cc (c * c'))) (Set.range (nnG i)) =
        Submodule.span (Algebra.adjoin A ((centerChart (K := K) cc (cc i) : Set K) ∪ centerChart (K := K) cc (c * c')))
          ((fun y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') =>
              awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c')))) ''
            (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e) : Set (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))))

def SecondChartsLocalizeDoubleCharts (k : Type u) [Field k] [Algebra k A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (𝔠 IS : Ideal A)
    (s : Finset ℕ) (e : ℕ → K) {mc : ℕ} (cc : Fin mc → A) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) : Prop :=
  ∀ (i : Fin mc) (l : Fin (mn i)) (𝔓 : Ideal (secondChart cc nnG i l)), 𝔓.IsPrime →
    IS.map (algebraMap A (secondChart cc nnG i l)) ≤ 𝔓 →
    ∃ (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (_ : c ∈ 𝔠)
      (_ : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
      (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc') (_ : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ)
      (g : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) (_ : g ∈ Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e))
      (_ : awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))) ∈ nonZeroDivisors K)
      (t : K) (ht : t ∈ secondChart cc nnG i l) (t' : K),
      (⟨t, ht⟩ : secondChart cc nnG i l) ∉ 𝔓 ∧ t ∈ nonZeroDivisors K ∧ t' ∈ nonZeroDivisors K ∧
      let Xg : Subalgebra A K := _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (centerChart (K := K) cc (c * c') : Set K)
        ((fun y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') =>
            awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c')))) ''
          (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e) : Set (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'))))
        (awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c'))))
      t' ∈ Xg ∧ adjoinInverse (secondChart cc nnG i l) t = adjoinInverse Xg t'

end

def DoubleChartLocalization : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K] (𝔠 IS : Ideal A)
    (mc : ℕ) (cc : Fin mc → A), Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS) → (∀ i, cc i ∈ nonZeroDivisors A) →
    (∀ (a b : ℕ) (cg : Fin a → A) (cg' : Fin b → A), Ideal.span (Set.range cg) = 𝔠 →
      Ideal.span (Set.range cg') = 𝔠 * IS → (∀ j j', cg j * cg' j' ∈ nonZeroDivisors A) →
      ∀ (i : Fin mc) (𝔮 : Ideal (centerChart (K := K) cc (cc i))), 𝔮.IsPrime →
        ∃ (j : Fin a) (j' : Fin b) (t : K) (ht : t ∈ centerChart (K := K) cc (cc i)) (t' : K),
          (⟨t, ht⟩ : centerChart (K := K) cc (cc i)) ∉ 𝔮 ∧ t ∈ nonZeroDivisors K ∧ t' ∈ nonZeroDivisors K ∧
          t' ∈ centerChart (K := K) cc (cg j * cg' j') ∧ adjoinInverse (centerChart (K := K) cc (cc i)) t = adjoinInverse (centerChart (K := K) cc (cg j * cg' j')) t') ∧
    ∀ (i : Fin mc) (R : Subalgebra A K), centerChart (K := K) cc (cc i) ≤ R → ∀ (P : Ideal R) [P.IsPrime],
      ∃ t ∈ nonZeroDivisors (Localization.AtPrime P), IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}

def IntegralClosureFiniteType : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K], Algebra.FiniteType k A → IsReduced A →
    ∀ R : Subalgebra A K, R.FG → ((integralClosure R K).restrictScalars A).FG

end

end Desingularization.FunctorialResolution.ChainConstruction
