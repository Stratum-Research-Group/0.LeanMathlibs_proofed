import Mathlib

open scoped NNReal Topology
open Polynomial Filter

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def addVal (a : Ω) : EReal := by
  classical exact if a = 0 then ⊤ else ((-Real.log ‖a‖ : ℝ) : EReal)

noncomputable def addValReal (a : Ω) : ℝ := -Real.log ‖a‖

def normLeOneIn (L : IntermediateField k Ω) : Set Ω := {a | a ∈ L ∧ ‖a‖ ≤ 1}

def normLtOneIn (L : IntermediateField k Ω) : Set Ω := {a | a ∈ L ∧ ‖a‖ < 1}

def normLtOneInSubalgebra (A : Subalgebra k Ω) : Set Ω := {a | a ∈ A ∧ ‖a‖ < 1}

def idealSpanNormLtOne (A : Subalgebra k Ω) : Ideal A := Ideal.span {a | ‖(a : Ω)‖ < 1}

def idealSpanNormLtOneSq (A : Subalgebra k Ω) : Set Ω := {z | ∃ a : A, (a : Ω) = z ∧ a ∈ idealSpanNormLtOne A ^ 2}

def IsDominatedLocalSubring (H : Subalgebra k Ω) : Prop :=
  (∀ h ∈ H, ‖h‖ ≤ 1) ∧ ∀ h ∈ H, ‖h‖ = 1 → h⁻¹ ∈ H

def IsDominatedHenselianSubring (H : Subalgebra k Ω) : Prop :=
  IsDominatedLocalSubring H ∧ ∀ F : Polynomial Ω, F.Monic → (∀ i, F.coeff i ∈ H) → ‖F.coeff 0‖ < 1 →
    ‖F.coeff 1‖ = 1 → ∃ η ∈ H, F.IsRoot η ∧ ‖η‖ < 1

variable (k) in

noncomputable def henselizationIn (C : Set Ω) : Subalgebra k Ω := InfSet.sInf {H | C ⊆ H ∧ IsDominatedHenselianSubring H}

noncomputable def relAlgClosure (F : IntermediateField k Ω) : IntermediateField k Ω :=
  (algebraicClosure F Ω).restrictScalars k

noncomputable def relAlgClosureAdjoin (F : IntermediateField k Ω) (s : Set Ω) : IntermediateField k Ω :=
  relAlgClosure (IntermediateField.adjoin k ((F : Set Ω) ∪ s))

structure IsCompletedAlgClosureSetup (K : IntermediateField k Ω) : Prop where
  fg : K.FG
  norm_algebraMap_eq_one : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1
  exists_norm_ne_one : ∃ a ∈ K, a ≠ 0 ∧ ‖a‖ ≠ 1
  isAlgClosed : IsAlgClosed Ω
  completeSpace : CompleteSpace Ω
  dense_relAlgClosure : Dense ((relAlgClosure K : IntermediateField k Ω) : Set Ω)

noncomputable abbrev algClosureInCompletion (K : IntermediateField k Ω) : IntermediateField k Ω := relAlgClosure K

def decompositionGroup (K : IntermediateField k Ω) : Set (algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) :=
  {σ | (∀ a : algClosureInCompletion K, (a : Ω) ∈ K → σ a = a) ∧ ∀ a : algClosureInCompletion K, ‖((σ a : algClosureInCompletion K) : Ω)‖ = ‖(a : Ω)‖}

def henselizationField (K : IntermediateField k Ω) : Set Ω :=
  {a | ∃ h : a ∈ algClosureInCompletion K, ∀ σ ∈ decompositionGroup K, σ ⟨a, h⟩ = ⟨a, h⟩}

def completionIn (K : IntermediateField k Ω) : Set Ω := closure (K : Set Ω)

def IsFixedByContinuousExt (K : IntermediateField k Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (h : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : algClosureInCompletion K, ‖h - a‖ < ε ∧ ‖h - ((σ a : algClosureInCompletion K) : Ω)‖ < ε

def fixedByDecompositionGroup (K : IntermediateField k Ω) : Set Ω := {h | ∀ σ ∈ decompositionGroup K, IsFixedByContinuousExt K σ h}

noncomputable def divisibleValueGroup (K : IntermediateField k Ω) : Submodule ℚ ℝ :=
  Submodule.span ℚ (addValReal '' {a | a ∈ K ∧ a ≠ 0})

structure MonomialFrame (K : IntermediateField k Ω) where
  valueRank : ℕ
  residueTrdeg : ℕ
  valueCoord : Fin valueRank → Ω
  residueCoord : Fin residueTrdeg → Ω
  valuePow : ℝ → Ω

structure MonomialFrame.IsMonomialFrame {K : IntermediateField k Ω} (F : MonomialFrame K) : Prop where
  valueCoord_mem : ∀ i, F.valueCoord i ∈ K
  valueCoord_ne_zero : ∀ i, F.valueCoord i ≠ 0
  valueCoord_linearIndependent : LinearIndependent ℚ (fun i => addValReal (F.valueCoord i))
  valueCoord_span : ∀ γ ∈ divisibleValueGroup K, γ ∈ Submodule.span ℚ (Set.range fun i => addValReal (F.valueCoord i))
  residueCoord_mem : ∀ j, F.residueCoord j ∈ K
  norm_residueCoord_le_one : ∀ j, ‖F.residueCoord j‖ ≤ 1

  residueCoord_algIndep : ∀ P : MvPolynomial (Fin F.residueTrdeg) k, P ≠ 0 → ‖MvPolynomial.aeval F.residueCoord P‖ = 1

  residueField_algebraic : ∀ a ∈ K, ‖a‖ ≤ 1 → ∃ P : Polynomial (MvPolynomial (Fin F.residueTrdeg) k), P ≠ 0 ∧
    ‖(P.map (MvPolynomial.aeval F.residueCoord).toRingHom).eval a‖ < 1
  valuePow_add : ∀ γ ∈ divisibleValueGroup K, ∀ δ ∈ divisibleValueGroup K, F.valuePow (γ + δ) = F.valuePow γ * F.valuePow δ
  valuePow_valueCoord : ∀ i, F.valuePow (addValReal (F.valueCoord i)) = F.valueCoord i
  valuePow_mem : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ algClosureInCompletion K
  valuePow_ne_zero : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ≠ 0
  addValReal_valuePow : ∀ γ ∈ divisibleValueGroup K, addValReal (F.valuePow γ) = γ

variable {K : IntermediateField k Ω}

noncomputable def frameField (F : MonomialFrame K) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord)

noncomputable def frameFieldAlgClosure (F : MonomialFrame K) : IntermediateField k Ω := relAlgClosure (frameField F)

noncomputable def residueCoordAlgClosure (F : MonomialFrame K) : IntermediateField k Ω :=
  relAlgClosure (IntermediateField.adjoin k (Set.range F.residueCoord))

noncomputable def breadth (L : IntermediateField k Ω) (h : Ω) : EReal := ⨆ a : L, addVal (h - (a : Ω))

def IsBaseField (F : MonomialFrame K) (L : IntermediateField k Ω) : Prop :=
  relAlgClosure L = L ∧ frameFieldAlgClosure F ≤ L ∧ L ≤ algClosureInCompletion K

def IsBreadthBlock (K : IntermediateField k Ω) (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω) :
    Prop :=
  0 < q ∧ (∀ t, y t ∈ algClosureInCompletion K) ∧ AlgebraicIndependent L y ∧
    ∀ t : Fin q, breadth L (y t) = breadth (relAlgClosureAdjoin L (y '' {s | s < t})) (y t)

structure BlockData (Ω : Type u) (q : ℕ) where
  center : Fin q → Ω
  radius : Fin q → ℝ

def IsBlockData (K : IntermediateField k Ω) (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω)
    (d : BlockData Ω q) : Prop :=
  ∀ t, d.center t ∈ L ∧ d.radius t ∈ divisibleValueGroup K ∧ ((d.radius t : ℝ) : EReal) < addVal (y t - d.center t)

noncomputable def BlockData.normalizedCoord (F : MonomialFrame K) {q : ℕ} (y : Fin q → Ω) (d : BlockData Ω q) (t : Fin q) : Ω :=
  (y t - d.center t) / F.valuePow (d.radius t)

noncomputable def BlockData.margin (F : MonomialFrame K) {q : ℕ} (y : Fin q → Ω) (d : BlockData Ω q) (t : Fin q) :
    EReal := addVal (d.normalizedCoord F y t)

noncomputable def BlockData.gap (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω) (d : BlockData Ω q)
    (t : Fin q) : EReal := breadth L (y t) - ((d.radius t : ℝ) : EReal)

noncomputable def blockHenselization (F : MonomialFrame K) (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω)
    (d : BlockData Ω q) : Subalgebra k Ω :=
  henselizationIn k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y))

def IsLocalEvaluation (A : Subalgebra k Ω) (B : Set Ω) (U : Set Ω) (f : Ω → Ω) : Prop :=
  (∀ a ∈ A, f a ∈ B) ∧ (∀ b ∈ B, b ∈ A → f b = b) ∧ (∀ v ∈ U, f v = 0) ∧
    (∀ a ∈ A, ∀ a' ∈ A, f (a + a') = f a + f a' ∧ f (a * a') = f a * f a') ∧
    (∀ a ∈ A, ‖a‖ < 1 → ‖f a‖ < 1)

noncomputable def localEvaluation (A : Subalgebra k Ω) (B : Set Ω) (U : Set Ω) : Ω → Ω := by
  classical exact if h : ∃ f, IsLocalEvaluation A B U f then h.choose else id

noncomputable def blockEvaluation (F : MonomialFrame K) (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω)
    (d : BlockData Ω q) : Ω → Ω :=
  localEvaluation (blockHenselization F L y d) (normLeOneIn L) (Set.range (d.normalizedCoord F y))

structure BlockTower (Ω : Type u) where
  numBlocks : ℕ
  blockLen : Fin numBlocks → ℕ
  generator : (j : Fin numBlocks) → Fin (blockLen j) → Ω

abbrev BlockTower.Index (T : BlockTower Ω) := Σ j : Fin T.numBlocks, Fin (T.blockLen j)

def BlockTower.elemAt (T : BlockTower Ω) (p : T.Index) : Ω := T.generator p.1 p.2

noncomputable def BlockTower.stageField (F : MonomialFrame K) (T : BlockTower Ω) : ℕ → IntermediateField k Ω
  | 0 => frameFieldAlgClosure F
  | j + 1 => if h : j < T.numBlocks then relAlgClosureAdjoin (T.stageField F j) (Set.range (T.generator ⟨j, h⟩)) else T.stageField F j

def BlockTower.IsBlockTower (F : MonomialFrame K) (T : BlockTower Ω) : Prop :=
  ∀ j : Fin T.numBlocks, IsBreadthBlock K (T.stageField F j) (T.generator j)

noncomputable def BlockTower.breadthAt (F : MonomialFrame K) (T : BlockTower Ω) (p : T.Index) : EReal :=
  breadth (T.stageField F p.1) (T.elemAt p)

def BlockTower.IsThick (F : MonomialFrame K) (T : BlockTower Ω) : Prop := ∀ p : T.Index, T.breadthAt F p ≠ ⊤

def BlockTower.IsMaximalThick (F : MonomialFrame K) (T : BlockTower Ω) : Prop :=
  T.IsBlockTower F ∧ T.IsThick F ∧ ∀ z ∈ K, breadth (T.stageField F T.numBlocks) z = ⊤

def BlockTower.numElems (T : BlockTower Ω) : ℕ := Fintype.card T.Index

structure BaseChart (F : MonomialFrame K) where
  residueField : IntermediateField k Ω
  exponent : Fin F.valueRank → ℝ

namespace BaseChart
variable {F : MonomialFrame K} (b : BaseChart F)

noncomputable def monomial (i : Fin F.valueRank) : Ω := F.valuePow (b.exponent i)

def lattice : AddSubgroup ℝ := AddSubgroup.closure (Set.range b.exponent)

noncomputable def baseRing : Subalgebra k Ω := henselizationIn k ((b.residueField : Set Ω) ∪ Set.range b.monomial)

structure IsBaseChart : Prop where
  residueField_le : b.residueField ≤ residueCoordAlgClosure F
  residueField_fg : ∃ S : Finset Ω, b.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (S : Set Ω))
  exponent_pos : ∀ i, 0 < b.exponent i
  exponent_linearIndependent : LinearIndependent ℤ b.exponent
  exponent_mem : ∀ i, b.exponent i ∈ divisibleValueGroup K
  addValReal_valueCoord_mem_lattice : ∀ i, addValReal (F.valueCoord i) ∈ b.lattice

end BaseChart

structure TowerChart (F : MonomialFrame K) (T : BlockTower Ω) extends BaseChart F where
  center : T.Index → Ω
  radius : T.Index → ℝ

namespace TowerChart
variable {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T)

noncomputable abbrev monomial (i : Fin F.valueRank) : Ω := c.toBaseChart.monomial i

abbrev lattice : AddSubgroup ℝ := c.toBaseChart.lattice

noncomputable def normalizedCoord (p : T.Index) : Ω := (T.elemAt p - c.center p) / F.valuePow (c.radius p)

def blockData (j : Fin T.numBlocks) : BlockData Ω (T.blockLen j) := ⟨fun t => c.center ⟨j, t⟩, fun t => c.radius ⟨j, t⟩⟩

noncomputable def stageRing : ℕ → Subalgebra k Ω
  | 0 => c.toBaseChart.baseRing
  | j + 1 => if h : j < T.numBlocks then henselizationIn k ((stageRing j : Set Ω) ∪ Set.range (fun t => c.normalizedCoord ⟨⟨j, h⟩, t⟩))
      else stageRing j

noncomputable def monomialProd : Ω := ∏ i, c.monomial i

def ringLocalizedMonomial (j : ℕ) : Set Ω := {h | ∃ n : ℕ, c.monomialProd ^ n * h ∈ c.stageRing j}

structure IsTowerChart : Prop where
  isBaseChart : c.toBaseChart.IsBaseChart
  isBlockData : ∀ j : Fin T.numBlocks, IsBlockData K (T.stageField F j) (T.generator j) (c.blockData j)
  radius_mem_lattice : ∀ p, c.radius p ∈ c.lattice
  center_mem : ∀ p : T.Index, c.center p ∈ c.ringLocalizedMonomial p.1.val

noncomputable def totalGap : EReal := ∑ p : T.Index, (T.breadthAt F p - ((c.radius p : ℝ) : EReal))

def MemMonomialMul (j : ℕ) (N : ℝ) (h : Ω) : Prop :=
  N ∈ c.lattice ∧ F.valuePow (-N) * h ∈ c.stageRing j ∧ F.valuePow |N| ∈ c.stageRing 0

def IsMonomialTimesUnit (j : ℕ) (γ : ℝ) (h : Ω) : Prop :=
  h ≠ 0 ∧ γ ∈ c.lattice ∧ F.valuePow (-γ) * h ∈ c.stageRing j ∧ F.valuePow γ * h⁻¹ ∈ c.stageRing j ∧ F.valuePow |γ| ∈ c.stageRing 0

def MemRingLocalizedBounded (j : ℕ) (h : Ω) : Prop :=
  ∃ C : ℝ, C ∈ divisibleValueGroup K ∧ max 0 (-addValReal h) ≤ C ∧ F.valuePow C * h ∈ c.stageRing j ∧ F.valuePow C ∈ c.stageRing 0

def MonomialGe (N N' : ℝ) : Prop := N ∈ c.lattice ∧ N' ∈ c.lattice ∧ F.valuePow (N - N') ∈ c.stageRing 0

noncomputable def evalLevel (j : ℕ) (h : Ω) : Ω := by
  classical exact
  if hj : j < T.numBlocks then
    (if hn : ∃ n : ℕ, c.monomialProd ^ n * h ∈ c.stageRing (j + 1) then
      (c.monomialProd ^ hn.choose)⁻¹ * localEvaluation (c.stageRing (j + 1)) (c.stageRing j) (Set.range fun t => c.normalizedCoord ⟨⟨j, hj⟩, t⟩)
        (c.monomialProd ^ hn.choose * h)
    else 0)
  else h

noncomputable def evalFrom (j : ℕ) : Ω → Ω :=
  ((List.range (T.numBlocks - j)).map fun i => c.evalLevel (j + i)).foldl (· ∘ ·) id

noncomputable def coord : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → Ω
  | .inl i => c.monomial i
  | .inr (.inl j) => F.residueCoord j
  | .inr (.inr p) => c.normalizedCoord p

def IsBasisDerivation (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    Prop :=
  ∀ (e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (s : T.stageField F T.numBlocks), (s : Ω) = c.coord e' →
    ((θ s : T.stageField F T.numBlocks) : Ω) = if e = e' then (if e.isLeft then c.coord e else 1) else 0

noncomputable def basisDerivation (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks) := by
  classical exact if h : ∃ θ, c.IsBasisDerivation e θ then h.choose else 0

def logDerivations : Set (Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :=
  {θ | (∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks) ∧
    ∀ (i : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial i →
      ∃ g ∈ c.stageRing T.numBlocks, ((θ s : T.stageField F T.numBlocks) : Ω) = c.monomial i * g}

def IsGoodDerivation (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) : Prop :=
  (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1) ∨
    ∀ n : ℕ, ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) ∧
      (((⇑θ)^[n] s : T.stageField F T.numBlocks) : Ω) ∉ idealSpanNormLtOneSq (c.stageRing T.numBlocks)

end TowerChart

noncomputable def derivationOrderOn (L : IntermediateField k Ω) (θ : L → Ω) : EReal :=
  ⨅ h : L, ⨅ (_ : h ≠ 0), addVal (θ h) - addVal (h : Ω)

noncomputable def derivationOrder (θ : Derivation k Ω Ω) : EReal :=
  ⨅ h : Ω, ⨅ (_ : h ≠ 0), addVal (θ h) - addVal h

def IsBoundedDerivation (θ : Derivation k Ω Ω) : Prop := ⊥ < derivationOrder θ

variable (k Ω) in

noncomputable def boundedDerivations : Submodule Ω (Derivation k Ω Ω) := Submodule.span Ω {θ | IsBoundedDerivation θ}

def derivationsKilling (L : IntermediateField k Ω) : Submodule Ω (Derivation k Ω Ω) where
  carrier := {θ | ∀ a ∈ L, θ a = 0}
  zero_mem' := by intro a _; simp
  add_mem' := by
    intro θ θ' hθ hθ' a ha
    simp [hθ a ha, hθ' a ha]
  smul_mem' := by
    intro c θ hθ a ha
    simp [hθ a ha]

noncomputable def boundedDerivationsKilling (L : IntermediateField k Ω) : Submodule Ω (Derivation k Ω Ω) :=
  boundedDerivations k Ω ⊓ derivationsKilling L

abbrev BoundedDifferentials (L : IntermediateField k Ω) := Module.Dual Ω (boundedDerivationsKilling L)

noncomputable def boundedDifferential (L : IntermediateField k Ω) (h : Ω) : BoundedDifferentials L where
  toFun θ := (θ : Derivation k Ω Ω) h
  map_add' θ θ' := by simp
  map_smul' c θ := by simp

noncomputable def differentialVal (L : IntermediateField k Ω) (ω : BoundedDifferentials L) : EReal :=
  ⨅ θ : boundedDerivationsKilling L, ⨅ (_ : θ ≠ 0), addVal (ω θ) - derivationOrder (θ : Derivation k Ω Ω)

def IsGradedIndependent (L : IntermediateField k Ω) {ι : Type*} (ω : ι → BoundedDifferentials L) : Prop :=
  ∀ (s : Finset ι) (h : ι → Ω) (l : EReal), s.Nonempty →
    (∀ t ∈ s, h t ≠ 0 ∧ addVal (h t) + differentialVal L (ω t) = l) → differentialVal L (∑ t ∈ s, h t • ω t) ≤ l

def IsHenselizationOf (S H : Subalgebra k Ω) : Prop :=
  S ≤ H ∧ IsDominatedHenselianSubring H ∧
    ∀ (B : Type u) [CommRing B] [IsLocalRing B] [HenselianLocalRing B] [Algebra k B]
      (φ : S →ₐ[k] B),
      (∀ s : S, (‖(s : Ω)‖ < 1 → φ s ∈ IsLocalRing.maximalIdeal B) ∧
        (‖(s : Ω)‖ = 1 → IsUnit (φ s))) →
      ∃! ψ : H →ₐ[k] B, (∀ h : H, ‖(h : Ω)‖ < 1 → ψ h ∈ IsLocalRing.maximalIdeal B) ∧
        ∀ (s : S) (h : H), (s : Ω) = h → ψ h = φ s

def IsFineForThresholds (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω) (d : BlockData Ω q) (g0 rho0 : ℝ) :
    Prop :=
  ∀ t, (breadth L (y t) ≠ ⊤ → d.gap L y t < (g0 : EReal)) ∧ (breadth L (y t) = ⊤ → rho0 < d.radius t)

def IsThickTowerMember (F : MonomialFrame K) (L : IntermediateField k Ω) : Prop :=
  ∃ T : BlockTower Ω, T.IsBlockTower F ∧ T.IsThick F ∧ ∃ j ≤ T.numBlocks, T.stageField F j = L

def DependsOnlyAbove {T : BlockTower Ω} {α : Sort*} (j : ℕ) (f : (T.Index → Ω × ℝ) → α) : Prop :=
  ∀ d d' : T.Index → Ω × ℝ, (∀ p : T.Index, j ≤ p.1.val → d p = d' p) → f d = f d'

def TowerChart.dataPairs {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) : T.Index → Ω × ℝ :=
  fun p => (c.center p, c.radius p)

noncomputable def derivationToFun {L : IntermediateField k Ω} (θ : Derivation k L L) (a : Ω) : Ω := by
  classical exact if h : a ∈ L then ((θ ⟨a, h⟩ : L) : Ω) else 0

end Foliation.Curves.Local.Derivations
