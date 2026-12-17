import Mathlib
import Foliation.Algebra.EssentiallyEtaleDefs
import Foliation.Curves.LocalToGlobal.HenselisationFacts

universe u v w

namespace Foliation.AllRanks.Local.IndEtale

open Polynomial

def LieSubalgebraWithoutNilpotentsIsAbelian : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g : Submodule K (Module.End K V)),
    (∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g) → (∀ x ∈ g, IsNilpotent x → x = 0) →
    ∀ x ∈ g, ∀ y ∈ g, x * y = y * x

def IsJordanParts {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (x s n : Module.End K V) : Prop :=
  s + n = x ∧ s.IsSemisimple ∧ IsNilpotent n ∧ Commute s n

def JordanPartsLinearOnCommutingFamily : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (V : Type v) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (W : Submodule K (Module.End K V)) (js jn : Module.End K V → Module.End K V),
    (∀ x ∈ W, ∀ y ∈ W, Commute x y) → (∀ x ∈ W, IsJordanParts x (js x) (jn x)) →
    (∀ x ∈ W, ∀ y ∈ W, ∀ a b : K, js (a • x + b • y) = a • js x + b • js y ∧
        jn (a • x + b • y) = a • jn x + b • jn y) ∧
    (∀ x ∈ W, ∀ y ∈ W, Commute (js x) (js y) ∧ Commute (js x) (jn y) ∧ Commute (jn x) (jn y))

def SubmoduleAdicClosed : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (M : Type v) [AddCommGroup M]
    [Module R M] [Module.Finite R M] (N : Submodule R M),
    ⨅ n : ℕ, (N ⊔ (IsLocalRing.maximalIdeal R) ^ n • (⊤ : Submodule R M)) = N

def NewtonTougeronRootLift : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (J : Ideal R), J ≠ ⊤ →
    ∀ (P : R[X]) (b : R), P.eval b ∈ Ideal.span {(derivative P).eval b ^ 2} * J →
      ∃! c : R, P.eval c = 0 ∧ c - b ∈ Ideal.span {(derivative P).eval b} * J

def FreeOfFaithfullyFlatFree : Prop :=
  ∀ (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    [IsNoetherianRing O] [Algebra O O'] [IsLocalHom (algebraMap O O')] [Module.FaithfullyFlat O O']
    (M : Type w) [AddCommGroup M] [Module O M] [Module.Finite O M],
    Module.Free O' (TensorProduct O O' M) → Module.Free O M

def TorsionFreeFlatBaseChange : Prop :=
  ∀ (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [IsDomain O] [IsDomain O'] [IsNoetherianRing O]
    [Algebra O O'] [Module.Flat O O'], Function.Injective (algebraMap O O') →
    ∀ (M : Type w) [AddCommGroup M] [Module O M] [Module.Finite O M],
      Submodule.torsion O M = ⊥ → Submodule.torsion O' (TensorProduct O O' M) = ⊥

def FlatBaseChangeKernelInter : Prop :=
  ∀ (O : Type u) (O' : Type v) [CommRing O] [CommRing O'] [Algebra O O'] [Module.Flat O O']
    (M : Type w) [AddCommGroup M] [Module O M] (N : Type w) [AddCommGroup N] [Module O N],
    (∀ N₁ N₂ : Submodule O M, (N₁ ⊓ N₂).baseChange O' = N₁.baseChange O' ⊓ N₂.baseChange O') ∧
    (∀ f : M →ₗ[O] N, (LinearMap.ker f).baseChange O' = LinearMap.ker (f.baseChange O'))

def GradedDegreeZeroNormal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (ι : Type v) [DecidableEq ι]
    [AddCommMonoid ι] (𝒜 : ι → AddSubgroup R) [GradedRing 𝒜],
    IsIntegrallyClosed (SetLike.GradeZero.subring 𝒜)

def EmbeddingsOfIntegralClosureConjugate : Prop :=
  ∀ (B : Type u) (K : Type u) (L : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [Field K] [Field L] [Algebra B K] [IsFractionRing B K] [Algebra K L]
    [Algebra B L] [IsScalarTower B K L] [FiniteDimensional K L] [IsGalois K L]
    (Ω : Type v) [Field Ω] (φ₁ φ₂ : integralClosure B L →+* Ω),
    (∀ b : B, φ₁ (algebraMap B _ b) = φ₂ (algebraMap B _ b)) →
    ∃ σ : L ≃ₐ[K] L, ∀ x y : integralClosure B L, (y : L) = σ x → φ₂ x = φ₁ y

def IsFlatWithRegularFibres {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : Prop :=
  φ.Flat ∧ ∀ (q : Ideal S) [q.IsPrime],
    IsRegularLocalRing (Localization.AtPrime q ⧸
      (q.comap φ).map ((algebraMap S (Localization.AtPrime q)).comp φ))

def ExcellentLocalRegularMaps : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Type u) [CommRing A] [IsLocalRing A] [Algebra k A]
    [Algebra.EssFiniteType k A] (H : Type u) [CommRing H] [IsLocalRing H] [Algebra A H],
    Curves.LocalToGlobal.IsHenselization A H →
    IsFlatWithRegularFibres (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) ∧
    IsFlatWithRegularFibres (algebraMap A (PowerSeries A)) ∧
    IsFlatWithRegularFibres (algebraMap A H) ∧
    IsFlatWithRegularFibres (algebraMap H (AdicCompletion (IsLocalRing.maximalIdeal H) H)) ∧
    IsFlatWithRegularFibres (algebraMap H (PowerSeries H))

def FreeOfTorsionFreeOverValuationRing : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [ValuationRing O] (M : Type v) [AddCommGroup M] [Module O M]
    [Module.Finite O M], Submodule.torsion O M = ⊥ → Module.Free O M

def SaturationDirectSummand : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [ValuationRing O] (K : Type u) [Field K] [Algebra O K]
    [IsFractionRing O K] (ι : Type) [Fintype ι] (V : Submodule K (ι → K)),
    ∃ N' : Submodule O (ι → O),
      IsCompl ((V.restrictScalars O).comap
        (LinearMap.pi (fun i => (Algebra.linearMap O K).comp (LinearMap.proj i)))) N'

def NoNilpotentCombinationBaseChange : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (m N : ℕ) (A : Fin m → Matrix (Fin N) (Fin N) k₀),
    (∀ c : Fin m → AlgebraicClosure k₀,
      IsNilpotent (∑ i, c i • (A i).map (algebraMap k₀ (AlgebraicClosure k₀))) →
        ∑ i, c i • (A i).map (algebraMap k₀ (AlgebraicClosure k₀)) = 0) →
    ∀ (k₁ : Type v) [Field k₁] [Algebra k₀ k₁] (c : Fin m → k₁),
      IsNilpotent (∑ i, c i • (A i).map (algebraMap k₀ k₁)) → ∑ i, c i • (A i).map (algebraMap k₀ k₁) = 0

def SylvesterBijectiveIffCoprime : Prop :=
  ∀ (F : Type u) [Field F] (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A₁ : Matrix m m F) (A₂ : Matrix n n F),
    Function.Bijective (fun C : Matrix n m F => C * A₁ - A₂ * C) ↔ IsCoprime A₁.charpoly A₂.charpoly

def IsometryClosedRange : Prop :=
  ∀ (G : Type u) [NormedAddCommGroup G] [IsUltrametricDist G] [CompleteSpace G] (L : G →+ G),
    (∀ c, ‖L c‖ = ‖c‖) → IsClosed (Set.range L) ∧ (Dense (Set.range L) → Function.Bijective L)

def NeumannSeriesBijective : Prop :=
  ∀ (G : Type u) [NormedAddCommGroup G] [IsUltrametricDist G] [CompleteSpace G] (L₁ L₂ : G →+ G) (q : ℝ),
    q < 1 → Function.Bijective L₁ → (∀ c, ‖L₁ c‖ = ‖c‖) → (∀ c, ‖L₂ c‖ ≤ q * ‖c‖) →
    Function.Bijective (L₁ + L₂)

def ContractionUniqueFixedPoint : Prop :=
  ∀ (G : Type u) [NormedAddCommGroup G] [IsUltrametricDist G] [CompleteSpace G] (a : G) (r q : ℝ)
    (Ph : G → G), q < 1 → (∀ c ∈ Metric.closedBall a r, Ph c ∈ Metric.closedBall a r) →
    (∀ c ∈ Metric.closedBall a r, ∀ c' ∈ Metric.closedBall a r, ‖Ph c - Ph c'‖ ≤ q * ‖c - c'‖) →
    0 ≤ r → ∃! c, c ∈ Metric.closedBall a r ∧ Ph c = c

def CompleteLocalRingAdicComplete : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (I : Ideal R), I ≠ ⊤ → IsAdicComplete I R

def NakayamaResidueBasis : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (P : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P]
    (ι : Type u) (e : ι → P),
    (Submodule.span R (Set.range e) ⊔ (IsLocalRing.maximalIdeal R) • ⊤ = ⊤ → Submodule.span R (Set.range e) = ⊤) ∧
    (Module.Free R P → LinearIndependent (IsLocalRing.ResidueField R)
        (fun i => (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] e i) → LinearIndependent R e)

def IsHenselianInside {Ω : Type u} [NormedField Ω] (E : Subfield Ω) : Prop :=
  ∀ (L : IntermediateField E Ω), FiniteDimensional E L → ∀ (σ : L →ₐ[E] Ω) (x : L), ‖σ x‖ = ‖(x : Ω)‖

def HasResidueCharZero (Ω : Type u) [NormedField Ω] : Prop := ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1

def HasFiniteRationalRank {Ω : Type u} [NormedField Ω] (E : Subfield Ω) : Prop :=
  ∃ (r : ℕ) (s : Fin r → E), ∀ x : E, x ≠ 0 → ∃ (m : ℕ) (z : Fin r → ℤ), 0 < m ∧
    ‖(x : Ω)‖ ^ m = ∏ i, ‖((s i : E) : Ω)‖ ^ z i

def TameExtensionSeparatedBasis : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] (E : Subfield Ω),
    IsHenselianInside E → HasResidueCharZero Ω → HasFiniteRationalRank E →
    ∀ K' : IntermediateField E Ω, FiniteDimensional E K' → IsGalois E K' →
    ∃ (K'' : IntermediateField E Ω) (_ : FiniteDimensional E K'') (_ : IsGalois E K''), K' ≤ K'' ∧
      ∃ (n : ℕ) (π : Module.Basis (Fin n) E K''),
        (∀ a : Fin n → E, ‖((∑ i, a i • π i : K'') : Ω)‖ = ⨆ i, ‖((a i • π i : K'') : Ω)‖) ∧
        ∀ i, ‖((((Algebra.traceForm E K'').dualBasis (traceForm_nondegenerate E K'') π) i : K'') : Ω)‖ =
          ‖((π i : K'') : Ω)‖⁻¹

def TraceLogDerivativeDet : Prop :=
  ∀ (R : Type u) (F : Type v) [CommRing R] [Field F] [Algebra R F] (d : Derivation R F F) (n : Type)
    [Fintype n] [DecidableEq n] (T : Matrix n n F), T.det ≠ 0 →
    Matrix.trace (T.map d * T⁻¹) = d T.det / T.det

def ActsTriviallyOnResidueField {Ω : Type u} [NormedField Ω] {E : Subfield Ω} (K' : IntermediateField E Ω)
    (σ : K' ≃ₐ[E] K') : Prop :=
  ∀ x : K', ‖(x : Ω)‖ ≤ 1 → ‖((σ x : K') : Ω) - (x : Ω)‖ < 1

def TameRamificationStructure : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] (Kh : Subfield Ω),
    IsHenselianInside Kh → HasResidueCharZero Ω →
    ∀ K' : IntermediateField Kh Ω, FiniteDimensional Kh K' → IsGalois Kh K' →
    let I : Set (K' ≃ₐ[Kh] K') := {σ | ActsTriviallyOnResidueField K' σ}
    let Ku : Set K' := {y | ∀ σ ∈ I, σ y = y}

    (∀ σ ∈ I, ∀ τ ∈ I, σ * τ = τ * σ) ∧

    (∀ y ∈ Ku, y ≠ 0 → ∃ x : Kh, ‖(x : Ω)‖ = ‖(y : Ω)‖) ∧

    (∃ (f : ℕ) (ω : Fin f → K'), (∀ i, ‖((ω i : K') : Ω)‖ ≤ 1) ∧
      (∀ x : K', ‖(x : Ω)‖ ≤ 1 → ∃ a : Fin f → Kh, (∀ i, ‖(a i : Ω)‖ ≤ 1) ∧
        ‖(x : Ω) - ∑ i, (a i : Ω) * (ω i : Ω)‖ < 1) ∧
      (∀ a : Fin f → Kh, (∀ i, ‖(a i : Ω)‖ ≤ 1) → ‖∑ i, (a i : Ω) * (ω i : Ω)‖ < 1 → ∀ i, ‖(a i : Ω)‖ < 1) ∧
      Nat.card (K' ≃ₐ[Kh] K') = f * Nat.card I) ∧
    (∀ x : K', ‖(x : Ω)‖ ≤ 1 → (∀ σ : K' ≃ₐ[Kh] K', ‖((σ x : K') : Ω) - (x : Ω)‖ < 1) →
      ∃ a : Kh, ‖(x : Ω) - (a : Ω)‖ < 1) ∧

    (∀ n : ℕ, 0 < n → (∀ σ ∈ I, σ ^ n = 1) → (∀ n' : ℕ, 0 < n' → (∀ σ ∈ I, σ ^ n' = 1) → n ∣ n') →
      ∃ ζ ∈ Ku, IsPrimitiveRoot ζ n) ∧

    (∀ n : ℕ, (∀ σ ∈ I, σ ^ n = 1) ↔ ∀ y : K', y ≠ 0 → ∃ x : Kh, ‖(y : Ω)‖ ^ n = ‖(x : Ω)‖) ∧

    (∀ ψ : (K' ≃ₐ[Kh] K') → K', (∀ σ ∈ I, ∀ τ ∈ I, ψ (σ * τ) = ψ σ * ψ τ) →
      (∀ σ ∈ I, ψ σ ≠ 0) →
      ∃ π : K', π ≠ 0 ∧ ∀ σ ∈ I, ‖((σ π : K') : Ω) / (π : Ω) - (ψ σ : Ω)‖ < 1) ∧

    (∀ σ ∈ I, (∀ π : K', π ≠ 0 → ‖((σ π : K') : Ω) / (π : Ω) - 1‖ < 1) → σ = 1) ∧

    (∀ π : K', π ≠ 0 → (∀ σ ∈ I, ‖((σ π : K') : Ω) / (π : Ω) - 1‖ < 1) →
      ∃ x : Kh, ‖(x : Ω)‖ = ‖(π : Ω)‖)

def GaloisDescentInvariantBasis : Prop :=
  ∀ (k₀ : Type u) (k' : Type u) [Field k₀] [Field k'] [Algebra k₀ k'] [FiniteDimensional k₀ k']
    [IsGalois k₀ k'] (W : Type v) [AddCommGroup W] [Module k' W] [FiniteDimensional k' W]
    (ρ : (k' ≃ₐ[k₀] k') → W →+ W),
    (∀ w, ρ 1 w = w) → (∀ g h w, ρ (g * h) w = ρ g (ρ h w)) → (∀ g a w, ρ g (a • w) = g a • ρ g w) →
    ∃ b : Module.Basis (Fin (Module.finrank k' W)) k' W, ∀ g i, ρ g (b i) = b i

def localizationSet {R : Type u} [CommRing R] {X : Type v} [AddCommGroup X] [Module R X] (M : Submodule R X)
    (P : Ideal R) : Set X :=
  {x | ∃ s : R, s ∉ P ∧ s • x ∈ M}

def IsReflexive (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  Function.Bijective (Module.Dual.eval R M)

def ReflexiveEqInterHeightOne : Prop :=
  ∀ (R : Type u) (K : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] (ι : Type) [Fintype ι] (M : Submodule R (ι → K)),
    M.FG → IsReflexive R M →
    ∀ x : ι → K, (∃ s : R, s ≠ 0 ∧ s • x ∈ M) →
      (∀ P : Ideal R, P.IsPrime → P.height = 1 → x ∈ localizationSet M P) → x ∈ M

def SaturationReflexive : Prop :=
  ∀ (R : Type u) (K : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] (ι : Type) [Fintype ι] (W : Submodule K (ι → K)),
    IsReflexive R ↥((W.restrictScalars R) ⊓
      LinearMap.range (LinearMap.pi (fun i => (Algebra.linearMap R K).comp (LinearMap.proj i)) : (ι → R) →ₗ[R] (ι → K)))

def FreeSaturationEq : Prop :=
  ∀ (R : Type u) (K : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K] (ι : Type) [Fintype ι] (W : Submodule K (ι → K))
    (T : Submodule R (ι → K)),
    let M := (W.restrictScalars R) ⊓
      LinearMap.range (LinearMap.pi (fun i => (Algebra.linearMap R K).comp (LinearMap.proj i)) : (ι → R) →ₗ[R] (ι → K))
    Module.Free R T → Module.Finite R T → T ≤ M → (∀ x ∈ M, ∃ s : R, s ≠ 0 ∧ s • x ∈ T) →
    (∀ P : Ideal R, P.IsPrime → P.height = 1 → ∀ x ∈ M, x ∈ localizationSet T P) → T = M

def IsEssEtaleWide (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (E : Type v) (_ : CommRing E) (_ : Algebra A E), Algebra.Etale A E ∧
    ∃ S : Submonoid E, Nonempty (Localization S ≃ₐ[A] B)

def IsIndEtaleWide (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (ι : Type v) (S : ι → Subalgebra A B), Nonempty ι ∧ Directed (· ≤ ·) S ∧ (∀ b : B, ∃ i, b ∈ S i) ∧
    ∀ i, IsEssEtaleWide A (S i)

def IndEtaleCancellationEtale : Prop :=
  ∀ (B₁ : Type u) (B₂ : Type u) (B₃ : Type u) [CommRing B₁] [CommRing B₂] [CommRing B₃] [Algebra B₁ B₂]
    [Algebra B₁ B₃] (f : B₂ →ₐ[B₁] B₃), Algebra.Etale B₁ B₂ → IsIndEtaleWide B₁ B₃ →
    letI := f.toRingHom.toAlgebra; IsIndEtaleWide B₂ B₃

end Foliation.AllRanks.Local.IndEtale
