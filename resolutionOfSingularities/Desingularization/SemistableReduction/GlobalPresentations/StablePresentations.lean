import Desingularization.NormalizedBlowupModels.ToricLogRegularity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasCoeffsIn {σ : Type} (S : Set K) (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ S

structure LocalPresentation (k K : Type u) [Field k] [Field K] [Algebra k K] where
  N : ℕ
  τ : K →ₐ[k] MvPowerSeries (Fin N) K
  id0 : ∀ f, constantCoeff (τ f) = f
  T : K
  ε : Fin N → Bool
  expand_radius : τ T = C T

noncomputable def compExpand {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f)))

def LocalPresentation.IsGroupLaw (p : LocalPresentation k K) : Prop := ∀ f, compExpand p.τ p.τ f =
  subst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) (p.τ f)

def LocalPresentation.IsDefinedOver (p : LocalPresentation k K) (R : Subalgebra k K) : Prop := ∀ f ∈ R, HasCoeffsIn R (p.τ f)

def LocalPresentation.IsAlgebraicOn (p : LocalPresentation k K) (A : Subalgebra k K) : Prop :=
  p.T ∈ A ∧ ∃ (B : Subalgebra k (MvPowerSeries (Fin p.N) K)) (s t : MvPolynomial (Fin p.N) A →+* B),
    (∀ b ∈ B, HasCoeffsIn A b) ∧ (∀ i, (s (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K)) ∧
    (∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ a) ∧ s.Etale ∧ t.Etale ∧
    ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ q) → ∀ b : B,
      (∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) ∧ (∃ n d, t d ∉ q ∧ t d * b - t n ∈ q)

def IsReparametrization (R : Subalgebra k K) {N N' : ℕ} (c : Fin N → MvPowerSeries (Fin N') K) : Prop :=
  (∀ i, HasCoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : N' = N,
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l : Fin N => coeff (Finsupp.single (Fin.cast h.symm l) 1) (c i)))

structure PresentationFamily (V : Desingularization.LogRegularModels.Model k K) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  p : ι → LocalPresentation k K
  chart : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ Desingularization.LogRegularModels.spec (A i) ⊆ V ∧ (p i).IsAlgebraicOn (A i) ∧ (p i).IsGroupLaw
  cover : ∀ R ∈ V, ∃ i, R ∈ Desingularization.LogRegularModels.spec (A i)
  compat : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), (p i).T = (p l).T ∧
    ∃ c, IsReparametrization R c ∧ ∀ f, (p l).τ f = subst c ((p i).τ f)

def PresentationFamily.presentationsAt {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) (R : Subalgebra k K) : Set (LocalPresentation k K) :=
  {p | ∃ i, p = M.p i ∧ ∃ R₀ ∈ Desingularization.LogRegularModels.spec (M.A i), Desingularization.LogRegularModels.Dominates R R₀}

def PresentationFamily.IsStable {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (p.τ f)

def PresentationFamily.IsStrictlyStable {V : Desingularization.LogRegularModels.Model k K} (M : PresentationFamily V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (J R) (p.τ f)

def Commutes (R : Subalgebra k K) (p q : LocalPresentation k K) : Prop :=
  ∃ g : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K,
    (∀ i, HasCoeffsIn R (g i) ∧ ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => compExpand q.τ p.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpand p.τ q.τ f)

def IsTorusPresentation {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (p : LocalPresentation k K) : Prop :=
  p.T = 1 ∧ (∀ i, p.ε i = true) ∧ ∃ h : p.N = j, ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l,
    p.τ f * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat

def IsLogTranslation {R : Subalgebra k K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) (T : K)
    (τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) : Prop :=
  (∀ i, τ (c.e i) = C (c.e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (c.y i) = C (c.y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (c.W i) = C (c.W i) + C T * X (Sum.inr (Sum.inr i)))

structure PowerSeriesMap (K : Type u) [Field K] where
  σ : Type
  fin : Finite σ
  τ : K → MvPowerSeries σ K

noncomputable def composeList : List (LocalPresentation k K) → PowerSeriesMap K
  | [] => ⟨Empty, inferInstance, fun f => C f⟩
  | p :: l => ⟨Fin p.N ⊕ (composeList l).σ, by have := (composeList l).fin; infer_instance, compExpand p.τ (composeList l).τ⟩

def IsLogSubmersive (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (s : PowerSeriesMap K) : Prop :=
  ∃ (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → s.σ),
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)))

structure PresentationChain {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (V : Desingularization.LogRegularModels.Model k K) where
  tor : LocalPresentation k K
  isTor : IsTorusPresentation F.G tor
  M : List (PresentationFamily V)
  πst : ∀ m ∈ M, m.IsStable V (Desingularization.LogRegularModels.pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R
  commT : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, Commutes R tor q
  comm : M.Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, Commutes R p q
  unit : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R q.T →
    IsLogSubmersive (Desingularization.LogRegularModels.pullback F.X F.π) R (composeList [tor, q])

def PresentationChain.IsPresentationWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (R : Subalgebra k K)
    (l : List (LocalPresentation k K)) : Prop :=
  ∃ l', l = c.tor :: l' ∧ List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M l'

def PresentationChain.IsStable {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  F.IsAdmissibleIdeal W J ∧ ∀ m ∈ c.M, m.IsStable W J

noncomputable def gaussNorm {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K) (F : MvPowerSeries σ K) : ℝ := ⨆ d, w.v (coeff d F)

def PresentationChain.IsGaussPoint {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (w η : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  ∃ R ∈ V, w.HasCenter R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∀ f ∈ R, η.v f = gaussNorm w ((composeList l).τ f)

def LeadingCoeffsAlgIndep {σ : Type} (w : Desingularization.LogRegularModels.SeminormPoint k K) {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) : Prop :=
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ w.R ∧ w.v (q.coeff α) ≤ 1) →
    (∃ α, w.v (q.coeff α) = 1) → (∀ i, q.degreeOf i ≤ D) →
    gaussNorm w (∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)) = 1

def PresentationChain.CodimLE {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (W : Desingularization.LogRegularModels.Model k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) (m : ℕ) : Prop :=
  ∃ R ∈ W, w.HasCenter R ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∃ η, c.IsGaussPoint w η ∧ ∃ ξ ∈ W, η.HasCenter ξ ∧
    ∃ (ρ : ℕ) (n d a b : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
      (∀ i, n i ∈ R ∧ d i ∈ R ∧ n i ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) ξ ∧ d i ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) ξ ∧
        Desingularization.LogRegularModels.IsUnitIn w.R (a i) ∧ Desingularization.LogRegularModels.IsUnitIn w.R (b i) ∧ w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i)) ∧
      LeadingCoeffsAlgIndep w (fun i => C (a i)⁻¹ * (composeList l).τ (n i)) (fun i => C (b i)⁻¹ * (composeList l).τ (d i))

end Desingularization.SemistableReduction.BallPresentations
