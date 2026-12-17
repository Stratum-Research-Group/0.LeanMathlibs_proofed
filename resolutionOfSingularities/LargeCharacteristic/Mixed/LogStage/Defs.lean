import LargeCharacteristic.StatementMixed
import LargeCharacteristic.Stage.Invariant

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

structure LogLocal (p₀ d : ℕ) (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type}
    [Fintype ι] (e : ι → O) : Prop where
  isDomain : IsDomain O
  excellent : IsExcellentRing O
  dim_le : ringKrullDim O ≤ ((d + 1 : ℕ) : WithBot ℕ∞)
  nonempty : Nonempty ι
  infinite_residueField : Infinite (ResidueField O)
  prime_residueChar : (ringChar (ResidueField O)).Prime
  le_residueChar : p₀ ≤ ringChar (ResidueField O)
  residueChar_mem : ∀ j, ((ringChar (ResidueField O) : ℕ) : O) ∈ Ideal.span {e j}
  mem_maximalIdeal : ∀ j, e j ∈ maximalIdeal O
  dim_quotient : ringKrullDim (O ⧸ Ideal.span (Set.range e)) + (Fintype.card ι : WithBot ℕ∞) =
    ringKrullDim O

abbrev LogValue : Type := Lex (ℝ≥0∞ × ℝ≥0∞)

def logIoValue (μ : ℕ) (v : LogValue) : Lex (ℕᵒᵈ × LogValue) :=
  toLex (OrderDual.toDual μ, v)

def logSub {O : Type u} [CommRing O] {ι : Type} (e : ι → O) (y : Ideal O) [y.IsPrime] :
    {j // e j ∈ y} → Localization.AtPrime y :=
  fun j => algebraMap O (Localization.AtPrime y) (e j.1)

def logMonomialIdeal {O : Type u} [CommRing O] {a : ℕ} {ι : Type} [Fintype ι] (Y : Fin a → O)
    (w : Fin a → ℚ) (e : ι → O) (ε : ι → ℚ) (r : ℝ) : Ideal O :=
  Ideal.span {g | ∃ (b : Fin a → ℕ) (c : ι → ℕ),
    r ≤ ∑ j, (b j : ℝ) * (w j : ℝ) + ∑ j, (c j : ℝ) * (ε j : ℝ) ∧
      g = (∏ j, Y j ^ b j) * ∏ j, e j ^ c j}

def IsLogLift {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι]
    (ideal : ℝ → Ideal O) (centre : Ideal O) (e : ι → O) (ε : ι → ℚ) {m a f : ℕ}
    (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ) : Prop :=
  (∀ j, 0 < w j ∧ w j ≤ 1) ∧
    Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal O ∧
    ringKrullDim O = ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞) ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 → ideal r = Ideal.span (Set.range x) ⊔ logMonomialIdeal Y w e ε r) ∧
    centre = Ideal.span (Set.range x ∪ Set.range Y ∪ {g | ∃ j, 0 < ε j ∧ g = e j}) ∧
    ∀ i, ∃ (n : ℕ) (c : ℕ → O), 1 ≤ n ∧ (∀ l : ℕ, c l ∈ logMonomialIdeal Y w e ε (l : ℝ)) ∧
      x i ^ n + ∑ l ∈ Finset.Icc 1 n, c l * x i ^ (n - l) = 0

def IsIndependentModulo {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} (e : ι → O)
    {m a f : ℕ} (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) : Prop :=
  ∀ (α : Fin m → O) (β : Fin a → O) (γ : Fin f → O),
    ∑ i, α i * x i + ∑ j, β j * Y j + ∑ k, γ k * u k ∈
        maximalIdeal O ^ 2 ⊔ Ideal.span (Set.range e) →
      (∀ i, α i ∈ maximalIdeal O) ∧ (∀ j, β j ∈ maximalIdeal O) ∧ ∀ k, γ k ∈ maximalIdeal O

def logVertexAlgebra {O : Type u} [CommRing O] {m a : ℕ} {ι : Type} (x : Fin m → O)
    (Y : Fin a → O) (e : ι → O) (N : ℕ) (nY : Fin a → ℕ) (nE : ι → ℕ) :
    Subalgebra O (Laurent O 1) :=
  Algebra.adjoin O ({Laurent.tau 0} ∪
    Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
    Set.range (fun j => Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j)) ∪
    Set.range (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (e j)))

section Vertex

variable {O : Type u} [CommRing O] {m a : ℕ} {ι : Type} (x : Fin m → O) (Y : Fin a → O)
  (e : ι → O) (N : ℕ) (nY : Fin a → ℕ) (nE : ι → ℕ)

def logVertexT : logVertexAlgebra x Y e N nY nE :=
  ⟨Laurent.tau 0, Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))⟩

def logVertexX (i : Fin m) : logVertexAlgebra x Y e N nY nE :=
  ⟨Laurent.monomial (fun _ => -(N : ℤ)) (x i),
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))⟩

def logVertexY (j : Fin a) : logVertexAlgebra x Y e N nY nE :=
  ⟨Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j), Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))⟩

def logVertexE (j : ι) : logVertexAlgebra x Y e N nY nE :=
  ⟨Laurent.monomial (fun _ => -(nE j : ℤ)) (e j), Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩

def logVertexFamily (q₁ : Ideal (logVertexAlgebra x Y e N nY nE)) [q₁.IsPrime] :
    Option {j // logVertexE x Y e N nY nE j ∈ q₁} → Localization.AtPrime q₁
  | none => algebraMap _ (Localization.AtPrime q₁) (logVertexT x Y e N nY nE)
  | some j => algebraMap _ (Localization.AtPrime q₁) (logVertexE x Y e N nY nE j.1)

end Vertex

structure LogStageInvariant (p₀ d : ℕ) where

  mu : (O : Type u) → [CommRing O] → [IsLocalRing O] → {ι : Type} → [Fintype ι] → (ι → O) → ℕ

  val : (O : Type u) → [CommRing O] → [IsLocalRing O] → {ι : Type} → [Fintype ι] → (ι → O) →
    LogValue

  ideal : (O : Type u) → [CommRing O] → [IsLocalRing O] → {ι : Type} → [Fintype ι] →
    (ι → O) → ℝ → Ideal O

  centre : (O : Type u) → [CommRing O] → [IsLocalRing O] → {ι : Type} → [Fintype ι] →
    (ι → O) → Ideal O

  weights : (O : Type u) → [CommRing O] → [IsLocalRing O] → {ι : Type} → [Fintype ι] →
    (e : ι → O) → ι → ℚ

  den : LogValue → ℕ

  den_pos : ∀ v, 0 < den v

  bound : LogValue → ℕ

  weights_nonneg_le : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι]
    (e : ι → O), LogLocal p₀ d O e → ∀ j, 0 ≤ weights O e j ∧ weights O e j ≤ bound (val O e)

  one_le_mu : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 ≤ mu O e

  reg : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e →
      (mu O e = 1 ↔
        IsRegularLocalRing O ∧ IsRegularLocalRing (O ⧸ Ideal.span (Set.range e)))

  supp : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < mu O e → weights O e = 0 →
      ∃ (y : Ideal O) (_ : y.IsPrime), (∀ j, e j ∉ y) ∧
        ¬ IsRegularLocalRing (Localization.AtPrime y)

  map_ringEquiv : ∀ (O O' : Type u) [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']
    {ι : Type} [Fintype ι] (e : ι → O) (φ : O ≃+* O'), LogLocal p₀ d O e →
      mu O' (fun j => φ (e j)) = mu O e ∧ val O' (fun j => φ (e j)) = val O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → ideal O' (fun j => φ (e j)) r = (ideal O e r).map φ) ∧
        centre O' (fun j => φ (e j)) = (centre O e).map φ ∧
        weights O' (fun j => φ (e j)) = weights O e

  reindex : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι ι' : Type} [Fintype ι] [Fintype ι']
    (e : ι → O) (σ : ι' ≃ ι), LogLocal p₀ d O e →
      mu O (e ∘ σ) = mu O e ∧ val O (e ∘ σ) = val O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → ideal O (e ∘ σ) r = ideal O e r) ∧
        centre O (e ∘ σ) = centre O e ∧ weights O (e ∘ σ) = weights O e ∘ σ

  unit_mul : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O)
    (c : ι → Oˣ), LogLocal p₀ d O e →
      mu O (fun j => (c j : O) * e j) = mu O e ∧ val O (fun j => (c j : O) * e j) = val O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → ideal O (fun j => (c j : O) * e j) r = ideal O e r) ∧
        centre O (fun j => (c j : O) * e j) = centre O e ∧
        weights O (fun j => (c j : O) * e j) = weights O e

  ineq : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) →
      LogLocal p₀ d (Localization.AtPrime y) (logSub e y) ∧
        logIoValue (mu O e) (val O e) ≤
          logIoValue (mu (Localization.AtPrime y) (logSub e y))
            (val (Localization.AtPrime y) (logSub e y))

  delta : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < mu O e → weights O e ≠ 0 →
      (centre O e).IsPrime ∧ (∀ j, e j ∈ centre O e ↔ 0 < weights O e j) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s g : O, s ∉ centre O e → s * g ∈ ideal O e r →
        g ∈ ideal O e r) ∧
      ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) →
        (logIoValue (mu (Localization.AtPrime y) (logSub e y))
            (val (Localization.AtPrime y) (logSub e y)) = logIoValue (mu O e) (val O e) ↔
          centre O e ≤ y) ∧
        (centre O e ≤ y →
          (∀ r : ℝ, 0 < r → r ≤ 1 → ideal (Localization.AtPrime y) (logSub e y) r =
            (ideal O e r).map (algebraMap O (Localization.AtPrime y))) ∧
          centre (Localization.AtPrime y) (logSub e y) =
            (centre O e).map (algebraMap O (Localization.AtPrime y)) ∧
          ∀ j : {j // e j ∈ y}, weights (Localization.AtPrime y) (logSub e y) j = weights O e j.1)

  lift : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < mu O e → weights O e ≠ 0 →
      ∃ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ),
        IsLogLift (ideal O e) (centre O e) e (weights O e) x Y u w ∧
          IsIndependentModulo e x Y u

  den_spec : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < mu O e → weights O e ≠ 0 →
      (∀ j, ∃ z : ℤ, (den (val O e) : ℚ) * weights O e j = z) ∧
      ∀ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ),
        IsLogLift (ideal O e) (centre O e) e (weights O e) x Y u w →
          IsIndependentModulo e x Y u → ∀ j, ∃ z : ℤ, (den (val O e) : ℚ) * w j = z

  vertex : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ringKrullDim O ≤ (d : WithBot ℕ∞) → 1 < mu O e → weights O e ≠ 0 →
    ∀ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (N : ℕ) (nY : Fin a → ℕ)
      (nE : ι → ℕ), 0 < N → (∀ j, weights O e j = (nE j : ℚ) / N) →
      IsLogLift (ideal O e) (centre O e) e (weights O e) x Y u (fun j => (nY j : ℚ) / N) →
      IsIndependentModulo e x Y u →
      ∀ (q₁ : Ideal (logVertexAlgebra x Y e N nY nE)) [q₁.IsPrime], IsHomogeneousIdealOf q₁ →
        logVertexT x Y e N nY nE ∈ q₁ →
        (maximalIdeal O).map (algebraMap O (logVertexAlgebra x Y e N nY nE)) ≤ q₁ →
        ¬ ((∀ i, logVertexX x Y e N nY nE i ∈ q₁) ∧ (∀ j, logVertexY x Y e N nY nE j ∈ q₁) ∧
            ∀ j, 0 < weights O e j → logVertexE x Y e N nY nE j ∈ q₁) →
          LogLocal p₀ d (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁) ∧
            logIoValue (mu O e) (val O e) <
              logIoValue (mu (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁))
                (val (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁))

  sep : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ∀ (P : Ideal (Polynomial O)) [P.IsPrime],
      P = (maximalIdeal O).map Polynomial.C →
      LogLocal p₀ d (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) ∧
      logIoValue (mu (Localization.AtPrime P) (fun j => algebraMap O _ (e j)))
          (val (Localization.AtPrime P) (fun j => algebraMap O _ (e j))) =
        logIoValue (mu O e) (val O e) ∧
      weights (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) = weights O e ∧
      (1 < mu O e → weights O e ≠ 0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ideal (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) r =
          (ideal O e r).map (algebraMap O (Localization.AtPrime P)))

  gen : ∀ (B : Type u) [CommRing B], IsExcellentRing B → ∀ {ι : Type} [Fintype ι] (e : ι → B)
    (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (mu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) = 1 ∨
        weights (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          logIoValue (mu (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              (val (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) =
            logIoValue (mu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
              (val (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))

  acc : ∀ (μ₀ : ℕ) (s : ℕ → LogValue),
    (∀ n, ∃ (O : Type u) (_ : CommRing O) (_ : IsLocalRing O) (ι : Type) (_ : Fintype ι)
      (e : ι → O), LogLocal p₀ d O e ∧ mu O e ≤ μ₀ ∧ val O e = s n) →
    Monotone s → ∃ N, ∀ n, N ≤ n → s n = s N

namespace LogStageInvariant

variable {p₀ d : ℕ} (I : LogStageInvariant.{u} p₀ d)

def io (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O) :
    Lex (ℕᵒᵈ × LogValue) :=
  logIoValue (I.mu O e) (I.val O e)

end LogStageInvariant

end LargeCharacteristic.Mixed

end
