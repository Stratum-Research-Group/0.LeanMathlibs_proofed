import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HomogeneousMatroidAction

open Set Pointwise
open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u v w

def relativeLowerCentralSeries {G : Type*} [Group G] (N W : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | j + 1 => ⁅relativeLowerCentralSeries N W j, W⁆

def iteratedCommutator {G : Type*} [Group G] (x : G) (l : List G) : G := l.foldl (fun a b => ⁅a, b⁆) x

def ExistsMultilinearCommutator : Prop :=
  ∀ (G : Type u) [Group G] (X Y : Set G) (N W : Subgroup G), N = Subgroup.closure X →
    W = Subgroup.closure Y → N ≤ W → (∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) → Group.IsNilpotent W →
    N ≠ ⊥ → ∃ m : ℕ, relativeLowerCentralSeries N W m ≠ ⊥ ∧ relativeLowerCentralSeries N W (m + 1) = ⊥ ∧ relativeLowerCentralSeries N W m ≤ W ∧
      (∃ x ∈ X, ∃ l : List G, l.length = m ∧ (∀ y ∈ l, y ∈ Y) ∧ iteratedCommutator x l ≠ 1) ∧
      ∀ l : List G, l.length = m → (∀ y ∈ l, y ∈ W) →
        (∀ x ∈ N, iteratedCommutator x l ∈ relativeLowerCentralSeries N W m) ∧
        ∀ x ∈ N, ∀ x' ∈ N, iteratedCommutator (x * x') l = iteratedCommutator x l * iteratedCommutator x' l

section
variable {κ : Type*} [Field κ] (p : ℕ)

noncomputable def evalAdditive (a : Polynomial κ) (x : κ) : κ := a.sum fun i c => c * x ^ p ^ i

noncomputable def evalCharacter {ι : Type*} [Fintype ι] (χ : ι → Polynomial κ) (z : ι → κ) : κ :=
  ∑ i, evalAdditive p (χ i) (z i)

noncomputable def characterDegree {ι : Type*} [Fintype ι] (χ : ι → Polynomial κ) : ℕ :=
  Finset.univ.sup fun i => (χ i).natDegree

def CoeffsMem (B : Set κ) (a : Polynomial κ) : Prop := ∀ i, a.coeff i ∈ B

end

def identityComponent {κ : Type*} (Γ : Type*) [Group Γ] [MulAction Γ κ] (M : Matroid κ) {G : Type*} [Group G]
    [MulDistribMulAction Γ G] (S : Subgroup G) : Subgroup G :=
  sSup {H | IsConnectedSubgroup Γ M H ∧ H ≤ S}

instance instMulDistribMulActionAlgEquivMultiplicativePi (L κ ι : Type*) [Field L] [Field κ] [Algebra L κ] :
    MulDistribMulAction (κ ≃ₐ[L] κ) (Multiplicative (ι → κ)) where
  smul σ z := Multiplicative.ofAdd fun i => σ (z.toAdd i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul σ x y := congrArg Multiplicative.ofAdd (funext fun i => map_add σ _ _)
  smul_one σ := congrArg Multiplicative.ofAdd (funext fun _ => map_zero σ)

def ConnectedSubgroupEqZeroLocus : Prop :=
  ∀ (L : Type u) (κ : Type v) [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ)
    [Fact p.Prime] [CharP κ p], ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ →
    ∀ (ι : Type) [Fintype ι] (C : Subgroup (Multiplicative (ι → κ))),
      IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C →
      ∀ z : ι → κ, (∀ χ : ι → Polynomial κ, (∀ c ∈ C, evalCharacter p χ c.toAdd = 0) → evalCharacter p χ z = 0) →
        Multiplicative.ofAdd z ∈ C

section
variable {κ G : Type*} [Field κ] [Group G] (p : ℕ) {N e : ℕ}

def IsAlgebraicallyGenericOver (L : Type*) [Field L] [Algebra L κ] (B : Set κ) (α : Fin N → κ) : Prop :=
  (AlgebraicIndependent.matroid L κ).eRk (B ∪ range α) =
    (AlgebraicIndependent.matroid L κ).eRk B + N

def HasDegreeEquality (L : Type*) [Field L] [Algebra L κ] (h : (Fin N → κ) → κ → G) (Θ : (Fin e → κ) → G) :
    Prop :=
  ∀ (B : Set κ), IsFiniteRankFlat (AlgebraicIndependent.matroid L κ) B →
  ∀ (χ : Fin e → Polynomial κ), χ ≠ 0 → (∀ i, CoeffsMem B (χ i)) →
  ∀ α : Fin N → κ, IsAlgebraicallyGenericOver L B α →
  ∀ B' : Set κ, B' = (AlgebraicIndependent.matroid L κ).closure (B ∪ range α) →
  ∀ (s : κ) (z : Fin e → κ), s ∉ B' → Θ z = h α s →
  ∀ a b : Polynomial κ, CoeffsMem B' a → CoeffsMem B' b → b ≠ 0 →
    evalAdditive p a s + evalAdditive p b (evalCharacter p χ z) ∈ B' → a ≠ 0 ∧ a.natDegree = b.natDegree + characterDegree χ

def genericSubgroup (L : Type*) [Field L] [Algebra L κ] (h : (Fin N → κ) → κ → G) : Subgroup G :=
  Subgroup.closure {g | ∃ α s, IsAlgebraicallyGenericOver L ∅ α ∧ g = h α s}

structure IsAdditiveCover (L : Type*) [Field L] [Algebra L κ] (h : (Fin N → κ) → κ → G)
    (Θ : (Fin e → κ) → G) : Prop where
  add : ∀ s t, Θ (s + t) = Θ s * Θ t
  onto : range Θ = (genericSubgroup L h : Set G)
  ker : ∀ s, Θ s = 1 → ∀ i, IsAlgebraic L (s i)
  characterDegree : HasDegreeEquality p L h Θ

def wordEval (h : (Fin N → κ) → κ → G) {m : ℕ} (ε : Fin m → ℤ) (α : Fin m → Fin N → κ)
    (s : Fin m → κ) : G := (List.ofFn fun j => h (α j) (s j) ^ ε j).prod

def affinePoint {m : ℕ} (α : Fin m → Fin N → κ) (s : Fin m → κ) : (Fin m × Fin N) ⊕ Fin m → κ :=
  Sum.elim (fun x => α x.1 x.2) s

end

def ExistsAdditiveCover : Prop :=
  ∀ (k L : Type u) (κ : Type v) [Field k] [Infinite k] [Field L] [Field κ] [Algebra k L]
    [Algebra L κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p],
    ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ →
    ∀ (G : Type w) [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] (n : ℕ),
    HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n →
    ∀ (N : ℕ) (h : (Fin N → κ) → κ → G) (u : MvPolynomial (Fin N) L), u ≠ 0 →
    (∀ (σ : κ ≃ₐ[L] κ) α s, MvPolynomial.aeval α u ≠ 0 → σ • h α s = h (fun i => σ (α i)) (σ s)) →
    (∀ α, IsAlgebraicallyGenericOver L ∅ α → (∀ s t, h α (s + t) = h α s * h α t) ∧ (∃ s, h α s ≠ 1) ∧
      ∀ β s t, IsAlgebraicallyGenericOver L ∅ β → Commute (h α s) (h β t)) →
    (∀ (m : ℕ) (ε : Fin m → ℤ) (α α' : Fin m → Fin N → κ) (s s' : Fin m → κ),
      (∀ j, MvPolynomial.aeval (α j) u ≠ 0) → (∀ j, MvPolynomial.aeval (α' j) u ≠ 0) →
      (∀ f : MvPolynomial _ L, MvPolynomial.aeval (affinePoint α s) f = 0 →
        MvPolynomial.aeval (affinePoint α' s') f = 0) →
      wordEval h ε α s = 1 → wordEval h ε α' s' = 1) →
    ∃ (e : ℕ) (α : Fin e → Fin N → k), 1 ≤ e ∧
      (∀ j, MvPolynomial.aeval (fun i => algebraMap L κ (algebraMap k L (α j i))) u ≠ 0) ∧
      IsAdditiveCover p L h fun s : Fin e → κ =>
        wordEval h (fun _ => 1) (fun j i => algebraMap L κ (algebraMap k L (α j i))) s

def ExistsAdditiveEquationsOfTwoCovers : Prop :=
  ∀ (L : Type u) (κ : Type v) [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ)
    [Fact p.Prime] [CharP κ p], ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ →
    ∀ (G : Type w) [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G]
    (N e : ℕ) (h : (Fin N → κ) → κ → G) (Θ Θ' : (Fin e → κ) → G),
    (∀ (σ : κ ≃ₐ[L] κ) α s, IsAlgebraicallyGenericOver L ∅ α → σ • h α s = h (fun i => σ (α i)) (σ s)) →
    (∀ α, IsAlgebraicallyGenericOver L ∅ α → ∀ s t, h α (s + t) = h α s * h α t) →
    (∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun i => σ (s i)) →
    (∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ' s = Θ' fun i => σ (s i)) →
    IsAdditiveCover p L h Θ → IsAdditiveCover p L h Θ' →
    ∀ S : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ)),
      (∀ z, z ∈ S ↔ Θ' (fun i => z.toAdd (Sum.inl i)) = Θ fun i => z.toAdd (Sum.inr i)) →
    ∃ (ψ : Fin e → Fin e ⊕ Fin e → Polynomial κ) (D : Fin e → ℕ) (a b : Matrix (Fin e) (Fin e) κ),
      (∀ l i, CoeffsMem (range (algebraMap L κ)) (ψ l i)) ∧ IsUnit a ∧ IsUnit b ∧
      (∀ l i, (ψ l i).natDegree ≤ D l) ∧
      (∀ l i, (ψ l (Sum.inl i)).coeff (D l) = a l i ^ p ^ D l ∧
        (ψ l (Sum.inr i)).coeff (D l) = b l i ^ p ^ D l) ∧
      ∀ z : Fin e ⊕ Fin e → κ, (∀ l, evalCharacter p (ψ l) z = 0) ↔
        Multiplicative.ofAdd z ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
