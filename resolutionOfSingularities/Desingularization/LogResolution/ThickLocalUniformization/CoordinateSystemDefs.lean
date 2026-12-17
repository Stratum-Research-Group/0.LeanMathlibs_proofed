import Desingularization.LogResolution.ThickLocalUniformization.ThickPBasisRing
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationDefs
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

structure IsCoordinateSystem (p : ℕ) {F : Type u} [Field F] (w : Valuation F ℝ≥0) (Kf R : Set F) {r c s : ℕ} (x : Fin r → F)
    (y : Fin c → F) (W : Fin s → F) : Prop where
  x_mem : ∀ i, x i ∈ R ∧ w (x i) < 1
  y_mem : ∀ j, y j ∈ R ∧ w (y j) < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, w f < 1 → ∃ (a : Fin r → F) (b : Fin c → F), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
    f = ∑ i, a i * x i + ∑ j, b j * y j
  res_pb : ∀ f ∈ R, ∃ g : (Fin s → Fin p) → F, (∀ I, g I ∈ R) ∧ w (f - ∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ p) < 1
  res_pind : ∀ g : (Fin s → Fin p) → F, (∀ I, g I ∈ R) → w (∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ p) < 1 → ∀ I, w (g I) < 1
  pb : ∀ f ∈ Kf, ∃! a : (Fin r ⊕ Fin c ⊕ Fin s → Fin p) → F, (∀ I, a I ∈ Kf) ∧
    f = ∑ I, (∏ j, (Sum.elim x (Sum.elim y W) j) ^ (I j : ℕ)) * a I ^ p
  span : PSpansWithin p R (Sum.elim x (Sum.elim y W))

def PSpansWithinBasicOpen : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g K : Type u) [Field g] [CharP g p] [Field K] [CharP K p] [Algebra g K], IsFFinite g p →
    ∀ (v : Valuation K ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) (O : Subalgebra g K), O.FG →
    (∀ i, t i ∈ centerLocalizationSet v (O : Set K)) → PSpansWithin p (centerLocalizationSet v (O : Set K)) t →
    ∃ h ∈ O, v h = 1 ∧ ∃ O' : Subalgebra g K, O'.FG ∧ O ≤ O' ∧ (∀ f, f ∈ O' ↔ ∃ n : ℕ, f * h ^ n ∈ O) ∧
      (∀ i, t i ∈ O') ∧ PSpansWithin p (O' : Set K) t

def IsRingOfFractionsIn {g F : Type u} [Field g] [Field F] [Algebra g F] (A B : Subalgebra g F) : Prop :=
  A ≤ B ∧ ∀ f ∈ B, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ B ∧ f * b ∈ A

def PSpansWithinRingOfFractions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g F : Type u) [Field g] [Field F] [CharP F p] [Algebra g F] (A : Subalgebra g F),
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → F) (B : Subalgebra g F), IsRingOfFractionsIn A B → PSpansWithin p (A : Set F) t →
      PSpansWithin p (B : Set F) t) ∧
    (∀ B : Subalgebra g F, A.FG → IsRingOfFractionsIn A B → IsNoetherianRing B) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → F) (N : ℕ) (a : Fin N → F), (∀ i, t i ∈ A) →
      PSpansWithin p (A : Set F) t → PSpansWithin p ((A ⊔ Algebra.adjoin g (Set.range a) : Subalgebra g F) : Set F) (Sum.elim t a)) ∧
    ∀ (v : Valuation F ℝ≥0) (D N : ℕ) (t : Fin D → F) (a : Fin N → F) (B : Subalgebra g F), A.FG → (∀ i, t i ∈ A) →
      PSpansWithin p (A : Set F) t → IsRingOfFractionsIn (A ⊔ Algebra.adjoin g (Set.range a)) B → (∀ f ∈ B, v f ≤ 1) → IsThick p v →
      IsPBasis p (Fin.append t a) → IsThickPBasisRing p v B.toSubring (Fin.append t a)

def CoordinatesAtPointsOfVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g K : Type u) [Field g] [Field K] [CharP K p] [Algebra g K] (O : Subalgebra g K)
    (r c s : ℕ) (x : Fin r → K) (y : Fin c → K) (W : Fin s → K), O.FG → (∀ f : K, ∃ a ∈ O, ∃ b ∈ O, f = a / b) →
    (∀ i, Sum.elim x (Sum.elim y W) i ∈ O) → PSpansWithin p (O : Set K) (Sum.elim x (Sum.elim y W)) →
    IsPBasis p (Sum.elim x (Sum.elim y W)) → ∀ v : Valuation K ℝ≥0, (∀ f ∈ O, v f ≤ 1) → (∀ i, v (x i) < 1) →
    ∃ (c' s' : ℕ) (y' : Fin c' → K) (W' : Fin s' → K), c' + s' = c + s ∧
      IsCoordinateSystem p v Set.univ (centerLocalizationSet v (O : Set K)) x y' W'

def ExistsCoordinateSystemAtOtherCenters : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g K : Type u) [Field g] [CharP g p] [Field K] [CharP K p] [Algebra g K], IsFFinite g p →
    ∀ (O : Subalgebra g K) (v₁ : Valuation K ℝ≥0) (r c s : ℕ) (x : Fin r → K) (y : Fin c → K) (W : Fin s → K), O.FG →
    (∀ f : K, ∃ a ∈ O, ∃ b ∈ O, f = a / b) → (∀ i, Sum.elim x (Sum.elim y W) i ∈ centerLocalizationSet v₁ (O : Set K)) →
    PSpansWithin p (centerLocalizationSet v₁ (O : Set K)) (Sum.elim x (Sum.elim y W)) → IsPBasis p (Sum.elim x (Sum.elim y W)) →
    ∃ h ∈ O, v₁ h = 1 ∧
      (∀ v : Valuation K ℝ≥0, (∀ f ∈ O, v f ≤ 1) → v h = 1 → (∀ i, v (x i) < 1) →
        ∃ (c' s' : ℕ) (y' : Fin c' → K) (W' : Fin s' → K), c' + s' = c + s ∧
          IsCoordinateSystem p v Set.univ (centerLocalizationSet v (O : Set K)) x y' W') ∧
      ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) (ϑ : K →+* Ω), (∀ f ∈ O, w (ϑ f) ≤ 1) → w (ϑ h) = 1 →
        (∀ i, w (ϑ (x i)) < 1) → ∃ (c' s' : ℕ) (y' : Fin c' → Ω) (W' : Fin s' → Ω), c' + s' = c + s ∧
          IsCoordinateSystem p w (Set.range ϑ) (centerLocalizationSet w (ϑ '' (O : Set K))) (fun i => ϑ (x i)) y' W'

def IsResidueIntegral {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Set Ω) (f : Ω) : Prop :=
  ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1

def IsResidueIntegralOfTower : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) (Kf L : Set Ω) (R T : Subring Ω), (∀ f ∈ R, w f ≤ 1) →
    (∀ f ∈ T, w f ≤ 1) → InValuationClosure w Kf L → (∀ l ∈ L, w l ≤ 1 → IsResidueIntegral w T l) →
    (∀ τ ∈ T, (∃ ρ ∈ R, w (τ - ρ) < 1) ∨ IsResidueIntegral w R τ) → ∀ f ∈ Kf, w f ≤ 1 → IsResidueIntegral w R f

end Desingularization.LogResolution.ThickLocalUniformization
