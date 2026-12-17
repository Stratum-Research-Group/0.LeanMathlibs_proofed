import Desingularization.NormalizedBlowupModels.ToricLogRegularity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def CoeffsIn {σ : Type} (S : Set K) (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ S

structure Presentation (k K : Type u) [Field k] [Field K] [Algebra k K] where
  N : ℕ
  τ : K →ₐ[k] MvPowerSeries (Fin N) K
  id0 : ∀ f, constantCoeff (τ f) = f
  T : K
  ε : Fin N → Bool
  expand_radius : τ T = C T

noncomputable def expandTwice {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f)))

def Presentation.SatisfiesGroupLaw (p : Presentation k K) : Prop := ∀ f, expandTwice p.τ p.τ f =
  subst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) (p.τ f)

def Presentation.IsAlgebraicOn (p : Presentation k K) (A : Subalgebra k K) : Prop :=
  p.T ∈ A ∧ ∃ (B : Subalgebra k (MvPowerSeries (Fin p.N) K)) (s t : MvPolynomial (Fin p.N) A →+* B),
    (∀ b ∈ B, CoeffsIn A b) ∧ (∀ i, (s (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K)) ∧
    (∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ a) ∧ s.Etale ∧ t.Etale ∧
    ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ q) → ∀ b : B,
      (∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) ∧ (∃ n d, t d ∉ q ∧ t d * b - t n ∈ q)

def IsReparametrization (R : Subalgebra k K) {N N' : ℕ} (c : Fin N → MvPowerSeries (Fin N') K) : Prop :=
  (∀ i, CoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : N' = N,
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l : Fin N => coeff (Finsupp.single (Fin.cast h.symm l) 1) (c i)))

structure PresentationFamily (V : Desingularization.LogRegularModels.Model k K) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  p : ι → Presentation k K
  chart : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ Desingularization.LogRegularModels.spec (A i) ⊆ V ∧ (p i).IsAlgebraicOn (A i) ∧ (p i).SatisfiesGroupLaw
  cover : ∀ R ∈ V, ∃ i, R ∈ Desingularization.LogRegularModels.spec (A i)
  compat : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), (p i).T = (p l).T ∧
    ∃ c, IsReparametrization R c ∧ ∀ f, (p l).τ f = subst c ((p i).τ f)

def PresentationFamily.presentationsAt {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) (R : Subalgebra k K) : Set (Presentation k K) :=
  {p | ∃ i, p = M.p i ∧ ∃ R₀ ∈ Desingularization.LogRegularModels.spec (M.A i), Desingularization.LogRegularModels.Dominates R R₀}

def PresentationFamily.IsStable {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, CoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (p.τ f)

def PresentationsCommute (R : Subalgebra k K) (p q : Presentation k K) : Prop :=
  ∃ g : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K,
    (∀ i, CoeffsIn R (g i) ∧ ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => expandTwice q.τ p.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (expandTwice p.τ q.τ f)

def IsTorusPresentation {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (p : Presentation k K) : Prop :=
  p.T = 1 ∧ (∀ i, p.ε i = true) ∧ ∃ h : p.N = j, ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l,
    p.τ f * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat

def IsLogTranslation {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (T : K)
    (τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) : Prop :=
  (∀ i, τ (c.e i) = C (c.e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (c.y i) = C (c.y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (c.W i) = C (c.W i) + C T * X (Sum.inr (Sum.inr i)))

structure WordSeries (K : Type u) [Field K] where
  σ : Type
  fin : Finite σ
  τ : K → MvPowerSeries σ K

noncomputable def wordSeries : List (Presentation k K) → WordSeries K
  | [] => ⟨Empty, inferInstance, fun f => C f⟩
  | p :: l => ⟨Fin p.N ⊕ (wordSeries l).σ, by have := (wordSeries l).fin; infer_instance, expandTwice p.τ (wordSeries l).τ⟩

def WordAbsorbs (l : List (Presentation k K)) (p : Presentation k K) : Prop :=
  (∃ φ : (wordSeries l).σ → MvPowerSeries ((wordSeries l).σ ⊕ Fin p.N) K,
      (∀ i, CoeffsIn ((⊥ : Subalgebra k K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0) ∧
      ∀ f, expandTwice (wordSeries l).τ p.τ f = subst φ ((wordSeries l).τ f)) ∧
  (∃ φ' : (wordSeries l).σ → MvPowerSeries (Fin p.N ⊕ (wordSeries l).σ) K,
      (∀ i, CoeffsIn ((⊥ : Subalgebra k K) : Set K) (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, expandTwice p.τ (wordSeries l).τ f = subst φ' ((wordSeries l).τ f))

def IsLogSubmersive (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (s : WordSeries K) : Prop :=
  ∃ (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → s.σ),
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)))

structure PresentationChain {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (V : Desingularization.LogRegularModels.Model k K) where
  tor : Presentation k K
  isTor : IsTorusPresentation F.G tor
  M : List (PresentationFamily V)
  πst : ∀ m ∈ M, m.IsStable V (Desingularization.LogRegularModels.pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R
  commT : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, PresentationsCommute R tor q
  blk : ℕ := 0
  blk_le : blk ≤ M.length := by simp
  comm : (M.drop blk).Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, PresentationsCommute R p q
  commB : ∀ m ∈ M.take blk, ∀ m' ∈ M.drop blk, ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, PresentationsCommute R p q := by
    intro m hm; simp at hm
  abs : 0 < blk → ∀ R ∈ V, ∀ l', List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) (M.take blk) l' →
    ∀ p ∈ tor :: l', WordAbsorbs (tor :: l') p := by
    intro h; exact absurd h (Nat.lt_irrefl 0)
  unit : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R q.T →
    IsLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) R (wordSeries [tor, q])

def PresentationChain.IsWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (R : Subalgebra k K)
    (l : List (Presentation k K)) : Prop :=
  ∃ l', l = c.tor :: l' ∧ List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M l'

def PresentationChain.IsStable {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  F.IsAdmissibleIdeal W J ∧ ∀ m ∈ c.M, m.IsStable W J

noncomputable def gaussNorm {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K) (F : MvPowerSeries σ K) : ℝ := ⨆ d, w.v (coeff d F)

def PresentationChain.IsGaussPoint {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (w η : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  ∃ R ∈ V, w.HasCenter R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsWordAt R l ∧ ∀ f ∈ R, η.v f = gaussNorm w ((wordSeries l).τ f)

end Desingularization.LogResolution.BallPresentations
