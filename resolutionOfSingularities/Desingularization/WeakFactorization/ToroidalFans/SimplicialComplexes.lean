import Desingularization.WeakFactorization.ModelsAndZigzags
import Desingularization.WeakFactorization.RegularSchemesAndFans
import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def ComponentsListed (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) : Prop :=
  Function.Injective ξ ∧ (∀ i, ξ i ∈ X ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent D (ξ i)) ∧ ∀ η ∈ X, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent D η → ∃ i, ξ i = η

noncomputable def coneAt {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) : Finset (Fin m → ℤ) := by
  classical
  exact (Finset.univ.filter (fun i => R ≤ ξ i)).image (fun i => Pi.single i 1)

def IsSimplicialComplex (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) : Prop :=
  ∀ R ∈ X, ∀ R' ∈ X, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D R → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint D R' → coneAt ξ R = coneAt ξ R' → R = R'

def IsFanOf (X : _root_.Desingularization.LogRegularModels.Model k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) (Δ : RegularFan m) : Prop :=
  ∀ σ, σ ∈ Δ.cones ↔ ∃ R ∈ X, σ = coneAt ξ R

def dualConeMonomials (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K)
    (σ : Finset (Fin m → ℤ)) : Set K :=
  {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.monomials D R, ∃ b ∈ _root_.Desingularization.LogRegularModels.monomials D R, f = a / b ∧
    ∀ v ∈ σ, 0 ≤ ∑ i, v i * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) a - Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord D (ξ i) b)}

def toricModel (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) (Δ : RegularFan m) : _root_.Desingularization.LogRegularModels.Model k K :=
  {R' | ∃ R ∈ X, ∃ σ ∈ Δ.cones, rationalCone σ ⊆ rationalCone (coneAt ξ R) ∧
    R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ dualConeMonomials D ξ R σ)) ∧ _root_.Desingularization.LogRegularModels.Dominates R' R}

theorem toricModel_congr (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) {Δ Δ' : RegularFan m}
    (h : Δ.cones = Δ'.cones) : toricModel X D ξ Δ = toricModel X D ξ Δ' := by
  unfold toricModel
  rw [h]

structure SncSimplicial (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {m : ℕ} (ξ : Fin m → Subalgebra k K) : Prop where
  is_variety : _root_.Desingularization.LogRegularModels.IsNormalVariety X
  is_ideal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D
  reg : IsRegularSpace X
  snc : ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R
  components : ComponentsListed X D ξ
  simplicial : IsSimplicialComplex X D ξ

end

variable (k : Type u) [Field k]

def GoodMonomials : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : _root_.Desingularization.LogRegularModels.Model k K) (D KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular D R) → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W KK → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) →
  _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup W KK) ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup W KK) (_root_.Desingularization.LogRegularModels.pullback W D) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W KK, _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback W D) R

def ModelComparison : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (X : _root_.Desingularization.LogRegularModels.Model k K)
  (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsModel Y I X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X (_root_.Desingularization.LogRegularModels.pullback Y I) J →
  IsModel Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup X J)

def FanExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K), SncSimplicial X D ξ → ∃ Δ : RegularFan m, IsFanOf X ξ Δ

def ToricModelOfOwnFan : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K) (Δ₀ : RegularFan m), SncSimplicial X D ξ → IsFanOf X ξ Δ₀ → toricModel X D ξ Δ₀ = X

def ToricModelRealization : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K) (Δ₀ Δ : RegularFan m), SncSimplicial X D ξ → IsFanOf X ξ Δ₀ → Δ.IsRefinement Δ₀ → Δ.IsProjectiveOver Δ₀ →
  ∃ KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK ∧ (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) ∧ toricModel X D ξ Δ = _root_.Desingularization.LogRegularModels.normalizedBlowup X KK ∧ IsRegularSpace (toricModel X D ξ Δ)

def StarSubdivisionStep : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K) (Δ₀ Δ₁ Δ₂ : RegularFan m) (τ : Finset (Fin m → ℤ)), SncSimplicial X D ξ → IsFanOf X ξ Δ₀ →
  Δ₁.IsRefinement Δ₀ → Δ₁.IsProjectiveOver Δ₀ → Δ₂.IsRefinement Δ₀ → Δ₂.IsProjectiveOver Δ₀ → Δ₂.IsStarSubdivision Δ₁ τ →
  ∃ C : _root_.Desingularization.LogRegularModels.IdealSheaf k K, IsRegularCenter (toricModel X D ξ Δ₁) C ∧
    (∀ R ∈ toricModel X D ξ Δ₁, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X D R → (1 : K) ∈ C R) ∧
    toricModel X D ξ Δ₂ = _root_.Desingularization.LogRegularModels.normalizedBlowup (toricModel X D ξ Δ₁) C

def CoordinateCenter {K : Type u} [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal X C ∧ ∀ R ∈ X, C R ⊆ R ∧ ((1 : K) ∈ C R ∨ ∃ Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (D R), (∀ a, a ∈ Cd.Q ↔ ∀ i, 0 ≤ a i) ∧
    ∃ S : Finset (Fin Cd.r), 2 ≤ S.card ∧ C R = _root_.Desingularization.LogRegularModels.spanIn R ((fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r))))

def BarycentricTowerExists : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D → IsRegularSpace X → (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R) →
  ∃ (n : ℕ) (Xs : Fin (n + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Cs : Fin n → _root_.Desingularization.LogRegularModels.IdealSheaf k K), Xs 0 = X ∧
    (∀ i : Fin n, CoordinateCenter k (Xs i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X D) (Cs i) ∧ IsRegularCenter (Xs i.castSucc) (Cs i) ∧
      Xs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i)) ∧
    (∀ i, _root_.Desingularization.LogRegularModels.IsNormalVariety (Xs i) ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Xs i) (_root_.Desingularization.LogRegularModels.pullback X D) ∧ IsRegularSpace (Xs i) ∧ ∀ R ∈ Xs i, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R) ∧
    ∃ (m : ℕ) (ξ : Fin m → Subalgebra k K), SncSimplicial (Xs (Fin.last n)) (_root_.Desingularization.LogRegularModels.pullback X D) ξ

def TowerZigzag : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ)
  (Xs : Fin (n + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Cs : Fin n → _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsModel Y I (Xs 0) →
  (∀ i, _root_.Desingularization.LogRegularModels.IsNormalVariety (Xs i) ∧ IsRegularSpace (Xs i)) → (∀ R ∈ Xs 0, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R) →
  (∀ i : Fin n, IsRegularCenter (Xs i.castSucc) (Cs i) ∧
    (∀ R ∈ Xs i.castSucc, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback (Xs 0) D R → (1 : K) ∈ Cs i R) ∧ Xs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i)) →
  Zigzag Y I (Xs (Fin.last n)) (Xs 0)

def TowerComparison : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ)
  (Xs : Fin (n + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Cs : Fin n → _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D → (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsLogRegular D R) →
  Xs 0 = X → (∀ i : Fin n, _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Xs i.castSucc) (Cs i) ∧ (∀ R ∈ Xs i.castSucc, _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback X D) (Cs i) R) ∧
    Xs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i)) →
  ∃ M : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X M ∧ (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D M R) ∧ Xs (Fin.last n) = _root_.Desingularization.LogRegularModels.normalizedBlowup X M

def ToricChartOver {K : Type u} [Field K] [Algebra k K] (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R R' : Subalgebra k K) : Prop :=
  ∃ T : Set K, T ⊆ {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.monomials D R, ∃ b ∈ _root_.Desingularization.LogRegularModels.monomials D R, f = a / b} ∧
    R' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ T)) ∧ _root_.Desingularization.LogRegularModels.Dominates R' R

def MonomialAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : _root_.Desingularization.LogRegularModels.Model k K) (D J : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular D R) → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J →
  (∀ R ∈ W, (1 : K) ∈ D R → (1 : K) ∈ J R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) →
  (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J, ∀ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R → ToricChartOver k D R R') →
  ∃ M : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal W M ∧ (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D M R) ∧ _root_.Desingularization.LogRegularModels.normalizedBlowup W M = _root_.Desingularization.LogRegularModels.normalizedBlowup W J

def CentersOffComponents : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (Z : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ)
  (Xs : Fin (n + 1) → _root_.Desingularization.LogRegularModels.Model k K) (Cs : Fin n → _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Z → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Z D → Xs 0 = Z →
  (∀ i : Fin n, _root_.Desingularization.LogRegularModels.IsNormalVariety (Xs i.castSucc) ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Xs i.castSucc) (Cs i) ∧
    (∀ R ∈ Xs i.castSucc, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Z D R → (1 : K) ∈ Cs i R) ∧ Xs i.succ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Xs i.castSucc) (Cs i)) →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Z J ∧ (∀ R ∈ Z, (1 : K) ∈ D R → (1 : K) ∈ J R) ∧ Xs (Fin.last n) = _root_.Desingularization.LogRegularModels.normalizedBlowup Z J

def NormalizedBlowupFan' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K) (Δ₀ : RegularFan m) (KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K), SncSimplicial X D ξ → IsFanOf X ξ Δ₀ →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK → (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X KK) → (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R) →
  ∃ Δ : RegularFan m, Δ.IsRefinement Δ₀ ∧ Δ.IsProjectiveOver Δ₀ ∧ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK = toricModel X D ξ Δ

def ToricLink' : Prop := ToricWeakFactorization → ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
  (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ) (ξ : Fin m → Subalgebra k K) (KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → SncSimplicial X D ξ → IsModel Y I X → (∀ R ∈ X, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK → (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X KK) → (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R) →
  Zigzag Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup X KK) X

def RefinementLink' : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : _root_.Desingularization.LogRegularModels.Model k K) (D K₁ K₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular D R) → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W K₁ → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D K₁ R) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W K₂ → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D K₂ R) →
  ∃ K' : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal W K' ∧ (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D K' R) ∧ IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W K') ∧
    (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W K', _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback W D) R) ∧
    (∃ L₁ : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup W K₁) L₁ ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W K₁, _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback W D) L₁ R) ∧
      _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup W K₁) L₁ = _root_.Desingularization.LogRegularModels.normalizedBlowup W K') ∧
    (∃ L₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup W K₂) L₂ ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W K₂, _root_.Desingularization.LogRegularModels.IsMonomialIdeal (_root_.Desingularization.LogRegularModels.pullback W D) L₂ R) ∧
      _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup W K₂) L₂ = _root_.Desingularization.LogRegularModels.normalizedBlowup W K')

def WallZigzagOfFans' : Prop := ToricWeakFactorization → ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
  (W : _root_.Desingularization.LogRegularModels.Model k K) (D Jp Jm : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I →
  _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular D R) → IsModel Y I W →
  (∀ R ∈ W, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W Jp → (∀ R ∈ W, (1 : K) ∈ D R → (1 : K) ∈ Jp R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jp) →
  (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jp, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback W D) R) →
  (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jp, ∀ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R → ToricChartOver k D R R') →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W Jm → (∀ R ∈ W, (1 : K) ∈ D R → (1 : K) ∈ Jm R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jm) →
  (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jm, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback W D) R) →
  (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jm, ∀ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R → ToricChartOver k D R R') →
  Zigzag Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jp) (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jm)

end Desingularization.WeakFactorization.ToroidalFans
