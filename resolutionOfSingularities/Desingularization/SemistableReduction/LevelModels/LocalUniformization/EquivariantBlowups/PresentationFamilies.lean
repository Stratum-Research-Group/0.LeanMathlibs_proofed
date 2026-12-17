import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def HasCoeffsIn {σ : Type} (S : Set K) (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ S

structure LocalPresentation {k : Type u} [Field k] (vk : Valuation k NNReal) [DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] where
  N : ℕ
  τ : K →ₐ[k] MvPowerSeries (Fin N) K
  id0 : ∀ f, constantCoeff (τ f) = f
  T : K
  ε : Fin N → Bool
  expansion_radius : τ T = C T
  lev : MapsFieldOfDefinitionToPowerSeries vk τ

noncomputable def composeExpansions {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (f : K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f)))

def LocalPresentation.HasGroupLaw (p : LocalPresentation vk K) : Prop := ∀ f, composeExpansions p.τ p.τ f =
  subst (fun i => (X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) (p.τ f)

def LocalPresentation.PreservesSubalgebra (p : LocalPresentation vk K) (R : Subalgebra vk.integer K) : Prop := ∀ f ∈ R, HasCoeffsIn R (p.τ f)

def LocalPresentation.IsAlgebraicOn (p : LocalPresentation vk K) (A : Subalgebra vk.integer K) : Prop :=
  p.T ∈ A ∧ ∃ (B : Subalgebra vk.integer (MvPowerSeries (Fin p.N) K)) (s t : MvPolynomial (Fin p.N) A →+* B),
    (∀ b ∈ B, HasCoeffsIn A b) ∧ (∀ i, (s (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) ∧
    (∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K)) ∧
    (∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ a) ∧ s.Etale ∧ t.Etale ∧
    ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ q) → ∀ b : B,
      (∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) ∧ (∃ n d, t d ∉ q ∧ t d * b - t n ∈ q)

def IsChangeOfParameters (R : Subalgebra vk.integer K) {N N' : ℕ} (c : Fin N → MvPowerSeries (Fin N') K) : Prop :=
  (∀ i, HasCoeffsIn R (c i) ∧ constantCoeff (c i) = 0 ∧ HasCoeffsInFieldOfDefinition vk (c i)) ∧ ∃ h : N' = N,
    IsUnitIn R (Matrix.det (Matrix.of fun i l : Fin N => coeff (Finsupp.single (Fin.cast h.symm l) 1) (c i)))

structure PresentationFamily (V : ModelSpace vk K) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra vk.integer K
  p : ι → LocalPresentation vk K
  chart : ∀ i, IsAffineChart (A i) ∧ spec (A i) ⊆ V ∧ (p i).IsAlgebraicOn (A i) ∧ (p i).HasGroupLaw
  cover : ∀ R ∈ V, ∃ i, R ∈ spec (A i)
  compat : ∀ i l, ∀ R ∈ spec (A i) ∩ spec (A l), (p i).T = (p l).T ∧
    ∃ c, IsChangeOfParameters R c ∧ ∀ f, (p l).τ f = subst c ((p i).τ f)

def PresentationFamily.presentationsAt {V : ModelSpace vk K} (M : PresentationFamily V) (R : Subalgebra vk.integer K) : Set (LocalPresentation vk K) :=
  {p | ∃ i, p = M.p i ∧ ∃ R₀ ∈ spec (M.A i), Dominates R R₀}

def PresentationFamily.StabilizesIdeal {V : ModelSpace vk K} (M : PresentationFamily V) (W : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (integralClosureIdeal R (J R)) (p.τ f)

def PresentationFamily.StrictlyStabilizesIdeal {V : ModelSpace vk K} (M : PresentationFamily V) (W : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presentationsAt R, ∀ f ∈ J R, HasCoeffsIn (J R) (p.τ f)

def CommuteUpToSubstitution (R : Subalgebra vk.integer K) (p q : LocalPresentation vk K) : Prop :=
  ∃ g : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K,
    (∀ i, HasCoeffsInFieldOfDefinition vk (g i) ∧ HasCoeffsIn R (g i) ∧ ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => composeExpansions q.τ p.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions p.τ q.τ f)

def CommuteUpToSubstitutionOverSubfield (K₀ : Subfield K) (R : Subalgebra vk.integer K) (p q : LocalPresentation vk K) : Prop :=
  ∃ g : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K,
    (∀ i, (∀ d, coeff d (g i) ∈ K₀) ∧ HasCoeffsIn R (g i) ∧ ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 → coeff d (g i) = coeff d (X (Sum.inr i))) ∧
    (∀ i, ∀ d : (Fin p.N ⊕ Fin q.N) →₀ ℕ, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 → coeff d (g i) = 0) ∧
    ∀ f, (fun d => composeExpansions q.τ p.τ f (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) g) (composeExpansions p.τ q.τ f)

def IsTorusPresentation {j} (G : TorusGrading vk K j) (p : LocalPresentation vk K) : Prop :=
  p.T = 1 ∧ (∀ i, p.ε i = true) ∧ ∃ h : p.N = j, ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l,
    p.τ f * ∏ i : Fin p.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin p.N, (1 + X i) ^ (l (Fin.cast h i)).toNat

def IsLogTranslation {R : Subalgebra vk.integer K} {πR : Set K} (c : LogCoordinates R πR) (T : K)
    (τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) : Prop :=
  (∀ i, τ (c.e i) = C (c.e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (c.y i) = C (c.y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (c.W i) = C (c.W i) + C T * X (Sum.inr (Sum.inr i)))

structure PowerSeriesExpansion (K : Type u) [Field K] where
  σ : Type
  fin : Finite σ
  τ : K → MvPowerSeries σ K

noncomputable def expansionOfList : List (LocalPresentation vk K) → PowerSeriesExpansion K
  | [] => ⟨Empty, inferInstance, fun f => C f⟩
  | p :: l => ⟨Fin p.N ⊕ (expansionOfList l).σ, by have := (expansionOfList l).fin; infer_instance, composeExpansions p.τ (expansionOfList l).τ⟩

def LogSubmersive (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (s : PowerSeriesExpansion K) : Prop :=
  ∃ (c : LogCoordinates R (π R)) (a : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → s.σ),
    IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)))

structure PresentationChain {j} (F : EquivariantVarietyWithBoundary vk K j) (V : ModelSpace vk K) where
  tor : LocalPresentation vk K
  isTor : IsTorusPresentation F.G tor
  M : List (PresentationFamily V)
  πst : ∀ m ∈ M, m.StabilizesIdeal V (pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, ∀ R ∈ spec (m.A i), (m.p i).T ∈ monomials (pullback F.X F.π) R
  commT : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, CommuteUpToSubstitution R tor q
  comm : M.Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, CommuteUpToSubstitution R p q
  unit : ∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, IsUnitIn R q.T →
    LogSubmersive (pullback F.X F.π) R (expansionOfList [tor, q])
  lev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ ∧ (∀ f ∈ K₀, ∀ d, coeff d (tor.τ f) ∈ K₀) ∧
    (∀ m ∈ M, ∀ i, (m.p i).T ∈ K₀ ∧ ∀ f ∈ K₀, ∀ d, coeff d ((m.p i).τ f) ∈ K₀) ∧
    (∀ m ∈ M, ∀ i l, ∀ R ∈ spec (m.A i) ∩ spec (m.A l), ∃ c, IsChangeOfParameters R c ∧ (∀ a d, coeff d (c a) ∈ K₀) ∧
      ∀ f, (m.p l).τ f = subst c ((m.p i).τ f)) ∧
    (∀ m ∈ M, ∀ R ∈ V, ∀ q ∈ m.presentationsAt R, CommuteUpToSubstitutionOverSubfield K₀ R tor q) ∧
    M.Pairwise fun m m' => ∀ R ∈ V, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, CommuteUpToSubstitutionOverSubfield K₀ R p q

def PresentationChain.IsPresentationWordAt {j} {F : EquivariantVarietyWithBoundary vk K j} {V} (c : PresentationChain F V) (R : Subalgebra vk.integer K)
    (l : List (LocalPresentation vk K)) : Prop :=
  ∃ l', l = c.tor :: l' ∧ List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt R) c.M l'

def PresentationChain.IsStableIdeal {j} {F : EquivariantVarietyWithBoundary vk K j} {V} (c : PresentationChain F V) (W : ModelSpace vk K) (J : IdealSheaf vk K) : Prop :=
  F.IsAdmissibleIdeal W J ∧ ∀ m ∈ c.M, m.StabilizesIdeal W J

noncomputable def gaussNorm {σ : Type} (w : SeminormPoint vk K) (F : MvPowerSeries σ K) : ℝ := ⨆ d, w.v (coeff d F)

def PresentationChain.IsGaussPoint {j} {F : EquivariantVarietyWithBoundary vk K j} {V} (c : PresentationChain F V) (w η : SeminormPoint vk K) : Prop :=
  ∃ R ∈ V, w.HasCenter R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∀ f ∈ R, η.v f = gaussNorm w ((expansionOfList l).τ f)

def LeadingCoeffsAlgIndependent {σ : Type} (w : SeminormPoint vk K) {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) : Prop :=
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) K), (∀ α, q.coeff α ∈ w.R ∧ w.v (q.coeff α) ≤ 1) →
    (∃ α, w.v (q.coeff α) = 1) → (∀ i, q.degreeOf i ≤ D) →
    gaussNorm w (∑ α ∈ q.support, C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)) = 1

def PresentationChain.CodimLE {j} {F : EquivariantVarietyWithBoundary vk K j} {V} (c : PresentationChain F V) (W : ModelSpace vk K) (w : SeminormPoint vk K) (m : ℕ) : Prop :=
  ∃ R ∈ W, w.HasCenter R ∧ ∃ l, c.IsPresentationWordAt R l ∧ ∃ η, c.IsGaussPoint w η ∧ ∃ ξ ∈ W, η.HasCenter ξ ∧
    ∃ (ρ : ℕ) (n d a b : Fin ρ → K), Algebra.trdeg k K ≤ (ρ + m : ℕ) ∧
      (∀ i, n i ∈ R ∧ d i ∈ R ∧ n i ∈ monomials (pullback F.X F.π) ξ ∧ d i ∈ monomials (pullback F.X F.π) ξ ∧
        IsUnitIn w.R (a i) ∧ IsUnitIn w.R (b i) ∧ w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i)) ∧
      LeadingCoeffsAlgIndependent w (fun i => C (a i)⁻¹ * (expansionOfList l).τ (n i)) (fun i => C (b i)⁻¹ * (expansionOfList l).τ (d i))

end Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
