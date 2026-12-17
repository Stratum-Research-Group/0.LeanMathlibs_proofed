import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasCoeffsIn {σ : Type} (S : Set K) (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ S

structure LocalPresentation (k K : Type u) [Field k] [Field K] [Algebra k K] where
  N : ℕ
  τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K
  id0 : ∀ f, constantCoeff (τ f) = f
  T : K
  ε : Fin N → Bool
  apply_radius : τ T = C T

noncomputable def compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f)))

def LocalPresentation.IsGroupLaw (p : LocalPresentation k K) : Prop := ∀ f, compExpansion p.τ p.τ f =
  subst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) (p.τ f)

def LocalPresentation.PreservesSubalgebra (p : LocalPresentation k K) (R : Subalgebra k K) : Prop := ∀ f ∈ R, HasCoeffsIn R (p.τ f)

def IsRationalModulo {σ : Type} (S : Set K) (t : K) (F : MvPowerSeries σ K) : Prop :=
  ∃ (h P : MvPolynomial σ K) (G : MvPowerSeries σ K), (∀ d, h.coeff d ∈ S) ∧ (∀ d, P.coeff d ∈ S) ∧ h.coeff 0 = 1 ∧
    HasCoeffsIn S G ∧ (h : MvPowerSeries σ K) * F - (P : MvPowerSeries σ K) = C t * G

def LocalPresentation.IsAdaptedToChart (p : LocalPresentation k K) (A : Subalgebra k K) : Prop :=
  p.T ∈ A ∧ (∀ f ∈ A, HasCoeffsIn A (p.τ f)) ∧ (∀ f ∈ A, ∀ n : ℕ, IsRationalModulo A (p.T ^ n) (p.τ f)) ∧
    ∀ c : k, ∃ G, HasCoeffsIn A G ∧ p.τ (algebraMap k K c) - C (algebraMap k K c) = C p.T * G

def IsReparametrization (R : Subalgebra k K) {N N' : ℕ} (c : Fin N → MvPowerSeries (Fin N') K) : Prop :=
  (∀ i, HasCoeffsIn R (c i) ∧ constantCoeff (c i) = 0) ∧ ∃ h : N' = N,
    IsUnitIn R (Matrix.det (Matrix.of fun i l : Fin N => coeff (Finsupp.single (Fin.cast h.symm l) 1) (c i)))

structure PresentationFamily (V : BirationalSpace k K) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  p : ι → LocalPresentation k K
  chart : ∀ i, IsAffineChart (A i) ∧ spec (A i) ⊆ V ∧ (p i).IsAdaptedToChart (A i) ∧ (p i).IsGroupLaw
  cover : ∀ R ∈ V, ∃ i, R ∈ spec (A i)
  compat : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), (p i).T = (p l).T ∧
    ∃ c, IsReparametrization R c ∧ ∀ f, (p l).τ f = subst c ((p i).τ f)

def PresentationFamily.presentationsAt {V : BirationalSpace k K} (M : PresentationFamily V) (R : Subalgebra k K) : Set (LocalPresentation k K) :=
  {p | ∃ i, p = M.p i ∧ ∃ R₀ ∈ spec (M.A i), Dominates R R₀}

def PresentationFamily.StabilizesIdeal {V : BirationalSpace k K} (M : PresentationFamily V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (integralClosureIdeal R (J R)) (p.τ f)

def PresentationFamily.StrictlyStabilizesIdeal {V : BirationalSpace k K} (M : PresentationFamily V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (J R) (p.τ f)

def PresentationsCommute (R : Subalgebra k K) (p q : LocalPresentation k K) : Prop :=
  ∃ g : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K,
    (∀ i, HasCoeffsIn R (g i) ∧ ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => compExpansion q.τ p.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion p.τ q.τ f)

def IsTorusPresentation {j} (G : TorusGrading k K j) (p : LocalPresentation k K) : Prop :=
  p.T = 1 ∧ (∀ i, p.ε i = true) ∧ ∃ h : p.N = j, ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l,
    p.τ f * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat

def IsLogTaylorTranslation {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (T : K)
    (τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) : Prop :=
  (∀ i, τ (c.e i) = C (c.e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (c.y i) = C (c.y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (c.W i) = C (c.W i) + C T * X (Sum.inr (Sum.inr i)))

structure SeriesExpansion (K : Type u) [Field K] where
  σ : Type
  fin : Finite σ
  τ : K → MvPowerSeries σ K

noncomputable def wordExpansion : List (LocalPresentation k K) → SeriesExpansion K
  | [] => ⟨Empty, inferInstance, fun f => C f⟩
  | p :: l => ⟨Fin p.N ⊕ (wordExpansion l).σ, by have := (wordExpansion l).fin; infer_instance, compExpansion p.τ (wordExpansion l).τ⟩

def AbsorbsBySubstitution (l : List (LocalPresentation k K)) (p : LocalPresentation k K) : Prop :=
  (∃ φ : (wordExpansion l).σ → MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) K,
      (∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0) ∧
      ∀ f, compExpansion (wordExpansion l).τ p.τ f = subst φ ((wordExpansion l).τ f)) ∧
  (∃ φ' : (wordExpansion l).σ → MvPowerSeries (Fin p.N ⊕ (wordExpansion l).σ) K,
      (∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, compExpansion p.τ (wordExpansion l).τ f = subst φ' ((wordExpansion l).τ f))

def IsAdmissibleWord (R : Subalgebra k K) (b : ℕ) (l : List (LocalPresentation k K)) : Prop :=
  (l.drop (b + 1)).Pairwise (PresentationsCommute R) ∧ (∀ p ∈ l.take (b + 1), ∀ q ∈ l.drop (b + 1), PresentationsCommute R p q) ∧
    (0 < b → ∀ p ∈ l.take (b + 1), AbsorbsBySubstitution (l.take (b + 1)) p)

def IsLogSubmersive (π : IdealSheaf k K) (R : Subalgebra k K) (s : SeriesExpansion K) : Prop :=
  ∃ (c : LogCoordinates R (π R)) (a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → s.σ),
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)))

def IsRationalAt {σ : Type} (π : IdealSheaf k K) (R : Subalgebra k K) (τ : K → MvPowerSeries σ K) : Prop :=
  IsPGenerating R {f | f ∈ R ∧ IsRationalModulo R 0 (τ f)} ∧ ∀ m ∈ monomials π R, ∃ m', IsUnitIn R (m / m') ∧ IsRationalModulo R 0 (C m'⁻¹ * τ m')

def IsMonomialLocalizationOver (π : IdealSheaf k K) (R₀ R : Subalgebra k K) : Prop :=
  (∀ f ∈ R, ∃ a ∈ Algebra.adjoin k ((R₀ : Set K) ∪ {x | x ∈ R ∧ ∃ n ∈ monomials π R₀, ∃ n' ∈ monomials π R₀, x = n / n'}),
    ∃ b ∈ Algebra.adjoin k ((R₀ : Set K) ∪ {x | x ∈ R ∧ ∃ n ∈ monomials π R₀, ∃ n' ∈ monomials π R₀, x = n / n'}),
      b⁻¹ ∈ R ∧ f = a / b) ∧
  ∀ m ∈ monomials π R, ∃ n ∈ monomials π R₀, ∃ n' ∈ monomials π R₀, IsUnitIn R (m / (n / n'))

structure PresentationChain {j} (F : TorusVarietyWithBoundary k K j) (V : BirationalSpace k K) where
  tor : LocalPresentation k K
  isTor : IsTorusPresentation F.G tor
  M : List (PresentationFamily V)
  πst : ∀ m ∈ M, m.StabilizesIdeal V (pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ spec (m.A i), (m.p i).T ∈ monomials (pullback F.X F.π) R
  commT : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, PresentationsCommute R tor q
  blk : ℕ := 0
  blk_le : blk ≤ M.length := by simp
  comm : (M.drop blk).Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, PresentationsCommute R p q
  commB : ∀ m ∈ M.take blk, ∀ m' ∈ M.drop blk, ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, PresentationsCommute R p q := by
    intro m hm; simp at hm
  abs : 0 < blk → ∀ R ∈ V, ∀ l', List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) (M.take blk) l' →
    ∀ p ∈ tor :: l', AbsorbsBySubstitution (tor :: l') p := by
    intro h; exact absurd h (Nat.lt_irrefl 0)
  unit : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, IsUnitIn R q.T →
    IsLogSubmersive (pullback F.X F.π) R (wordExpansion [tor, q])
  rat : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, IsUnitIn R q.T → IsRationalAt (pullback F.X F.π) R q.τ

def PresentationChain.IsPresentationWordAt {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (R : Subalgebra k K)
    (l : List (LocalPresentation k K)) : Prop :=
  ∃ l', l = c.tor :: l' ∧ List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M l'

def PresentationChain.IsStableIdeal {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (W : BirationalSpace k K) (J : IdealSheaf k K) : Prop :=
  F.IsAdmissibleIdeal W J ∧ ∀ m ∈ c.M, m.StabilizesIdeal W J

noncomputable def gaussNorm {σ : Type} (w : SeminormPoint k K) (F : MvPowerSeries σ K) : ℝ := ⨆ d, w.v (coeff d F)

def PresentationChain.IsGaussPoint {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (w η : SeminormPoint k K) : Prop :=
  ∃ R ∈ V, w.HasCenterOn R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∀ f ∈ R, η.v f = gaussNorm w ((wordExpansion l).τ f)

def LeadingCoeffsAlgIndependent {σ : Type} (w : SeminormPoint k K) {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) : Prop :=
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ w.R ∧ w.v (q.coeff α) ≤ 1) →
    (∃ α, w.v (q.coeff α) = 1) → (∀ i, q.degreeOf i ≤ D) →
    gaussNorm w (∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)) = 1

def PresentationChain.HasUnitRadiusAt {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (R : Subalgebra k K) : Prop :=
  ∃ m ∈ c.M, ∃ p ∈ m.presentationsAt R, IsUnitIn R p.T

def PresentationChain.HasCodimLE {j} {F : TorusVarietyWithBoundary k K j} {V} (c : PresentationChain F V) (W : BirationalSpace k K) (w : SeminormPoint k K) (m : ℕ) : Prop :=
  (∃ R ∈ W, w.HasCenterOn R ∧ c.HasUnitRadiusAt R) ∨
  ∃ R ∈ W, w.HasCenterOn R ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∃ η, c.IsGaussPoint w η ∧ ∃ ξ ∈ W, η.HasCenterOn ξ ∧
    ∃ (ρ : ℕ) (n d a b : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
      (∀ i, n i ∈ R ∧ d i ∈ R ∧ n i ∈ monomials (pullback F.X F.π) ξ ∧ d i ∈ monomials (pullback F.X F.π) ξ ∧
        IsUnitIn w.R (a i) ∧ IsUnitIn w.R (b i) ∧ w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i)) ∧
      LeadingCoeffsAlgIndependent w (fun i => C (a i)⁻¹ * (wordExpansion l).τ (n i)) (fun i => C (b i)⁻¹ * (wordExpansion l).τ (d i))

end Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
