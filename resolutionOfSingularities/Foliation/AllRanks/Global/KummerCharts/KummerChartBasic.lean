import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.Statement.LogCanonicalModification

universe u

namespace Foliation.AllRanks.Global.KummerCharts

open Statement.RationalCharts

section Defs

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def kummerRoots {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Set E :=
  {x | ∃ i, x ^ m = G i} ∪ {x | ∃ a, x ^ e a = h a}

def kummerExtension (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    IntermediateField K E :=
  IntermediateField.adjoin K (kummerRoots G m h e)

def kummerField (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    IntermediateField k E :=
  (kummerExtension K G m h e).restrictScalars k

def kummerChart (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) : Subalgebra k E :=
  (integralClosure A E).restrictScalars k ⊓ (kummerField K G m h e).toSubalgebra

abbrev KummerGroup (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :=
  kummerExtension K G m h e ≃ₐ[K] kummerExtension K G m h e

open Classical in

noncomputable def kummerAct {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) (x : E) : E :=
  if hx : x ∈ kummerExtension K G m h e then ((σ ⟨x, hx⟩ : kummerExtension K G m h e) : E) else x

def kummerChartExtIdeal (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) : Ideal (kummerChart K A G m h e) :=
  Ideal.span {y | ∃ a ∈ piA, ((a : A) : E) = (y : E)}

@[reducible] def algebraOfLE {A B : Subalgebra k E} (hAB : A ≤ B) : Algebra A B :=
  (Subalgebra.inclusion hAB).toRingHom.toAlgebra

def IsFiniteEtaleOver {A B : Subalgebra k E} (hAB : A ≤ B) : Prop :=
  letI := algebraOfLE hAB; Module.Finite A B ∧ Algebra.Etale A B

structure IsKummerDatum (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop where
  isAlgClosed_base : IsAlgClosed k
  charZero_base : CharZero k
  isAlgClosed_ambient : IsAlgClosed E
  fg : A.FG
  isIntegrallyClosed : IsIntegrallyClosed A
  mem_functionField : ∀ a ∈ A, a ∈ K
  exists_eq_div : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
  rootDegree_pos : 0 < m
  equationOrder_pos : ∀ a, 0 < e a
  frame_mem_ne_zero : ∀ i, G i ∈ K ∧ G i ≠ 0
  equation_mem_ne_zero : ∀ a, h a ∈ K ∧ h a ≠ 0
  isUnit_localizationAt_of_not_le : ∀ p : Ideal A, p.IsPrime → ¬ piA ≤ p →
    (∀ i, G i ∈ localizationAt A p ∧ (G i)⁻¹ ∈ localizationAt A p) ∧ (∀ a, h a ∈ localizationAt A p ∧ (h a)⁻¹ ∈ localizationAt A p)

theorem frameRoot_mem_kummerExtension (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) {x : E} (i : Fin r') (hx : x ^ m = G i) : x ∈ kummerExtension K G m h e :=
  IntermediateField.subset_adjoin K _ (Or.inl ⟨i, hx⟩)

theorem equationRoot_mem_kummerExtension (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) {x : E} (a : Fin t) (hx : x ^ e a = h a) : x ∈ kummerExtension K G m h e :=
  IntermediateField.subset_adjoin K _ (Or.inr ⟨a, hx⟩)

theorem mem_kummerField_of_mem (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) {x : E} (hx : x ∈ K) : x ∈ kummerField K G m h e :=
  (kummerExtension K G m h e).algebraMap_mem ⟨x, hx⟩

theorem mem_kummerField_of_mem_kummerChart (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) {x : E} (hx : x ∈ kummerChart K A G m h e) : x ∈ kummerField K G m h e :=
  hx.2

theorem le_kummerChart (K : IntermediateField k E) (A : Subalgebra k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hAK : ∀ a ∈ A, a ∈ K) : A ≤ kummerChart K A G m h e := by
  intro a ha
  refine ⟨?_, mem_kummerField_of_mem K G m h e (hAK a ha)⟩
  show a ∈ integralClosure A E
  exact (isIntegral_algebraMap (R := A) (A := E) (x := ⟨a, ha⟩))

theorem kummerField_eq_sup_adjoin (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) : kummerField K G m h e = K ⊔ IntermediateField.adjoin k (kummerRoots G m h e) :=
  IntermediateField.restrictScalars_adjoin_eq_sup k K (kummerRoots G m h e)

theorem kummerField_empty_eq_kummerExtension (K : IntermediateField k E) {r' : ℕ} (G n : Fin r' → E) (m : ℕ)
    (hn : ∀ i, n i ^ m = G i) (hmu : ∀ z : E, z ^ m = 1 → z ∈ K) :
    kummerField K G m (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) = Statement.RationalCharts.kummerExtension K n m := by
  unfold kummerField Statement.RationalCharts.kummerExtension kummerExtension
  congr 1
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, hx⟩ | ⟨a, _⟩)
    · by_cases hm : m = 0
      · subst hm
        exact (IntermediateField.adjoin K (Set.range n ∪ {z : E | z ^ 0 = 1})).algebraMap_mem
          ⟨x, hmu x (pow_zero x)⟩
      · by_cases h0 : n i = 0
        · have hx0 : x = 0 := by
            rw [← hn i, h0, zero_pow hm] at hx
            exact (pow_eq_zero_iff hm).mp hx
          rw [hx0]; exact zero_mem _
        · have hxe : x = n i * (x / n i) := by field_simp
          rw [hxe]
          refine mul_mem (IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩))
            (IntermediateField.subset_adjoin K _ (Or.inr ?_))
          show (x / n i) ^ m = 1
          rw [div_pow, hx, ← hn i, div_self (pow_ne_zero _ h0)]
    · exact a.elim0
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | hx)
    · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨i, hn i⟩)
    · exact (IntermediateField.adjoin K (kummerRoots G m (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ))).algebraMap_mem
        ⟨x, hmu x hx⟩

end Defs

section L0

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def KummerExtensionFiniteAbelian (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E)
    (e : Fin t → ℕ) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E → 0 < m → (∀ a, 0 < e a) →
    (∀ i, G i ∈ K ∧ G i ≠ 0) → (∀ a, h a ∈ K ∧ h a ≠ 0) →
    FiniteDimensional K (kummerExtension K G m h e) ∧ IsGalois K (kummerExtension K G m h e) ∧
      (∀ σ τ : KummerGroup K G m h e, σ * τ = τ * σ) ∧
      ∀ (n : Fin r' → E) (s : Fin t → E), (∀ i, n i ^ m = G i) → (∀ a, s a ^ e a = h a) →
        ∃ φ : KummerGroup K G m h e →* (Fin r' → Eˣ) × (Fin t → Eˣ), Function.Injective φ ∧
          ∀ σ : KummerGroup K G m h e,
            (∀ i, ((φ σ).1 i : E) ^ m = 1 ∧ ((φ σ).1 i : E) * n i = kummerAct σ (n i)) ∧
            (∀ a, ((φ σ).2 a : E) ^ e a = 1 ∧ ((φ σ).2 a : E) * s a = kummerAct σ (s a))

def KummerChartNormalFiniteEtaleOff (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  ∀ hD : IsKummerDatum K A piA G m h e,
    IsIntegrallyClosed (kummerChart K A G m h e) ∧
    (∃ s : Finset E, (∀ x ∈ s, x ∈ kummerChart K A G m h e) ∧
      ∀ x ∈ kummerChart K A G m h e, x ∈ Submodule.span A (s : Set E)) ∧
    {x : E | x ∈ kummerChart K A G m h e ∧ ∀ σ : KummerGroup K G m h e, kummerAct σ x = x} = (A : Set E) ∧
    letI := algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField);
    ∀ (Q : Ideal (kummerChart K A G m h e)) [Q.IsPrime],
      ¬ piA ≤ Q.comap (algebraMap A (kummerChart K A G m h e)) → Algebra.IsEtaleAt A Q

def KummerChartBaseChangeOpen (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  IsKummerDatum K A piA G m h e →
  ∀ (A' : Subalgebra k E) (hAA' : A ≤ A'), (∀ a ∈ A', a ∈ K) → A'.FG →
    (∀ P : Ideal A', P.IsPrime → localizationAt A' P = localizationAt A (P.comap (Subalgebra.inclusion hAA'))) →
    IsKummerDatum K A' (piA.map (Subalgebra.inclusion hAA')) G m h e ∧
      kummerChart K A' G m h e = kummerChart K A G m h e ⊔ A'

def KummerChartChangeOfTrivialization (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  IsKummerDatum K A piA G m h e →
  ∀ (u : Fin t → E), (∀ a, u a ≠ 0 ∧ u a ∈ A ∧ (u a)⁻¹ ∈ A) →
    let h' : Fin t → E := fun a => u a * h a
    kummerField K G m (Fin.append h u) (Fin.append e e) = kummerField K G m (Fin.append h' u) (Fin.append e e) ∧
    ∃ (h1 : kummerChart K A G m h e ≤ kummerChart K A G m (Fin.append h u) (Fin.append e e))
      (h2 : kummerChart K A G m h' e ≤ kummerChart K A G m (Fin.append h u) (Fin.append e e)),
      IsFiniteEtaleOver h1 ∧ IsFiniteEtaleOver h2

def KummerChartFiniteEtaleOfUnits (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  IsKummerDatum K A piA G m h e → (∀ a, h a ∈ A ∧ (h a)⁻¹ ∈ A) →
    ∃ hle : kummerChart K A G m (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) ≤ kummerChart K A G m h e,
      IsFiniteEtaleOver hle

def IsCenteredOnKummerChart (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E)
    (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (μ : AddValuation (kummerField K G m h e) (WithTop ℤ)) : Prop :=
  (∀ x : kummerField K G m h e, (x : E) ∈ kummerChart K A G m h e → 0 ≤ μ x) ∧
    ∀ x : kummerField K G m h e, (∃ a ∈ piA, ((a : A) : E) = (x : E)) → 0 < μ x

def KummerGroupActsOnChart (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E) (piA : Ideal A)
    {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) : Prop :=
  IsKummerDatum K A piA G m h e → ∀ σ : KummerGroup K G m h e,
    (∀ x ∈ kummerChart K A G m h e, kummerAct σ x ∈ kummerChart K A G m h e) ∧
    (∀ x y : kummerChart K A G m h e, (y : E) = kummerAct σ x → x ∈ kummerChartExtIdeal K A piA G m h e →
      y ∈ kummerChartExtIdeal K A piA G m h e) ∧
    (∀ θ : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e),
      θ ∈ foliationOn K F (kummerChart K A G m h e) →
      (∀ y ∈ kummerChartExtIdeal K A piA G m h e, θ y ∈ kummerChartExtIdeal K A piA G m h e) →
      ∃ θ' : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e),
        θ' ∈ foliationOn K F (kummerChart K A G m h e) ∧
        (∀ y ∈ kummerChartExtIdeal K A piA G m h e, θ' y ∈ kummerChartExtIdeal K A piA G m h e) ∧
        ∀ x y : kummerChart K A G m h e, (y : E) = kummerAct σ x → ((θ' y : kummerChart K A G m h e) : E) = kummerAct σ (θ x)) ∧
    (∀ μ : AddValuation (kummerField K G m h e) (WithTop ℤ), Statement.CompleteModels.IsDivisorial k μ →
      IsCenteredOnKummerChart K A piA G m h e μ →
      ∃ μ' : AddValuation (kummerField K G m h e) (WithTop ℤ), Statement.CompleteModels.IsDivisorial k μ' ∧
        IsCenteredOnKummerChart K A piA G m h e μ' ∧
        ∀ x y : kummerField K G m h e, (y : E) = kummerAct σ x → μ' y = μ x)

end L0

def KummerChartElementaryProperties : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ),
    KummerExtensionFiniteAbelian K G m h e ∧ KummerChartNormalFiniteEtaleOff K A piA G m h e ∧ KummerChartBaseChangeOpen K A piA G m h e ∧
      KummerChartChangeOfTrivialization K A piA G m h e ∧ KummerChartFiniteEtaleOfUnits K A piA G m h e ∧ KummerGroupActsOnChart K F A piA G m h e

theorem isKummerDatum_bot (E : Type u) [Field E] [IsAlgClosed E] [CharZero E] :
    IsKummerDatum (⊥ : IntermediateField E E) (⊥ : Subalgebra E E) ⊤ (Fin.elim0 : Fin 0 → E) 1
      (Fin.elim0 : Fin 0 → E) (Fin.elim0 : Fin 0 → ℕ) where
  isAlgClosed_base := inferInstance
  charZero_base := inferInstance
  isAlgClosed_ambient := inferInstance
  fg := Subalgebra.fg_bot
  isIntegrallyClosed := IsIntegrallyClosed.of_equiv (Algebra.botEquiv E E).symm.toRingEquiv
  mem_functionField := fun a ha => by rw [Algebra.mem_bot] at ha; rw [IntermediateField.mem_bot]; exact ha
  exists_eq_div := fun x _ => ⟨x, by simp, 1, by simp, one_ne_zero, by simp⟩
  rootDegree_pos := one_pos
  equationOrder_pos := fun a => a.elim0
  frame_mem_ne_zero := fun i => i.elim0
  equation_mem_ne_zero := fun a => a.elim0
  isUnit_localizationAt_of_not_le := fun _ _ _ => ⟨fun i => i.elim0, fun a => a.elim0⟩

end Foliation.AllRanks.Global.KummerCharts
