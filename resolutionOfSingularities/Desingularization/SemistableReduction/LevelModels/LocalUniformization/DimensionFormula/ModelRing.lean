import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ}

theorem mul_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {q q' : k × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid vk t) (hq' : q' ∈ polytopeMonoid vk t) :
    ((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid hq hq'

theorem add_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {c c' : k} {a : Fin r → ℤ} (h : (c, a) ∈ polytopeMonoid vk t) (h' : (c', a) ∈ polytopeMonoid vk t) :
    (c + c', a) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.add_mem_polytopeMonoid h h'

theorem zero_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} (a : Fin r → ℤ) : ((0 : k), a) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.zero_mem_polytopeMonoid a

theorem smul_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {c c' : k} {a : Fin r → ℤ} (h : (c, a) ∈ polytopeMonoid vk t) (hc : vk c' ≤ 1) :
    (c' * c, a) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.integral_mul_mem_polytopeMonoid h hc

theorem const_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {c : k} (hc : vk c ≤ 1) : (c, (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t :=
  Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc

theorem one_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} : ((1 : k), (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid

theorem sum_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {a : Fin r → ℤ} {ι : Type*} (s : Finset ι) (f : ι → k)
    (hf : ∀ i ∈ s, (f i, a) ∈ polytopeMonoid vk t) : (∑ i ∈ s, f i, a) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.sum_mem_polytopeMonoid s f hf

theorem polytopeMonoid_eq_univ (t : Fin 0 → Fin r → kˣ) : polytopeMonoid vk t = Set.univ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoid_eq_univ_of_fin_zero t

theorem exists_mul_mem_polytopeMonoid [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (t : Fin m → Fin r → kˣ) (q : k × (Fin r → ℤ)) :
    ∃ c : k, c ≠ 0 ∧ vk c ≤ 1 ∧ (c * q.1, q.2) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid t q

theorem exists_pow_div_mem_of_subset [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Q Q' : Set (k × (Fin r → ℤ))} (hQ : IsPolytopeMonoid vk Q) (hQ' : IsPolytopeMonoid vk Q') (h : Q ⊆ Q')
    {a₀ : k × (Fin r → ℤ)} (ha : ∀ q ∈ Q, q.1 ≠ 0 → ∃ n : ℕ, (a₀.1 ^ n / q.1, n • a₀.2 - q.2) ∈ Q) :
    ∀ q ∈ Q', q.1 ≠ 0 → ∃ n : ℕ, (a₀.1 ^ n / q.1, n • a₀.2 - q.2) ∈ Q' := by
  obtain ⟨m, t, -, rfl⟩ := hQ
  obtain ⟨m', t', -, rfl⟩ := hQ'
  intro q _ hq0
  obtain ⟨c, hc0, hc1, hcq⟩ := exists_mul_mem_polytopeMonoid (vk := vk) t q
  obtain ⟨n, hn⟩ := ha (c * q.1, q.2) hcq (mul_ne_zero hc0 hq0)
  refine ⟨n, ?_⟩
  have := smul_mem_polytopeMonoid (h hn) hc1
  rwa [← mul_div_assoc, mul_div_mul_left _ _ hc0] at this
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

abbrev ExponentMonoid (r c d : ℕ) := (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)

noncomputable def monomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ExponentMonoid r c d) : K :=
  laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n

theorem monomial_add (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (s t : ExponentMonoid r c d) :
    monomial e y W (s + t) = monomial e y W s * monomial e y W t := by
  simp only [monomial, Prod.fst_add, Prod.snd_add, laurentMonomial_add]
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  ring

theorem monomial_zero (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : monomial e y W 0 = 1 := by
  simp [monomial, laurentMonomial_zero]
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem linearIndependent_monomial_of_logMonomialsLinearIndependent (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
    (hL : LogMonomialsLinearIndependent (k := k) e Q y W) : LinearIndependent k (monomial e y W) := hL

theorem logMonomialsLinearIndependent_of_linearIndependent (e : Fin r → Kˣ) (Q' : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
    (h : LinearIndependent k (monomial e y W)) : LogMonomialsLinearIndependent (k := k) e Q' y W := h

abbrev ModelRing (k : Type u) [Field k] (r c d : ℕ) := AddMonoidAlgebra k (ExponentMonoid r c d)

noncomputable def evalModelRing (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : ModelRing k r c d →ₐ[k] K :=
  AddMonoidAlgebra.lift k K (ExponentMonoid r c d)
    { toFun := fun t => monomial e y W (Multiplicative.toAdd t)
      map_one' := monomial_zero e y W
      map_mul' := fun s t => monomial_add e y W _ _ }

theorem evalModelRing_apply (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (x : ModelRing k r c d) :
    evalModelRing (k := k) e y W x = Finsupp.linearCombination k (monomial e y W) x.coeff := by
  rw [evalModelRing, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]; rfl

theorem evalModelRing_single (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : ExponentMonoid r c d) (a : k) :
    evalModelRing (k := k) e y W (AddMonoidAlgebra.single t a) = a • monomial e y W t := by
  rw [evalModelRing, AddMonoidAlgebra.lift_single]; rfl

theorem evalModelRing_injective (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (h : LinearIndependent k (monomial e y W)) :
    Function.Injective (evalModelRing (k := k) e y W) := by
  intro x z hxz
  rw [evalModelRing_apply, evalModelRing_apply] at hxz
  exact AddMonoidAlgebra.coeff_injective (h hxz)

def coeffSubalgebra {m : ℕ} (t : Fin m → Fin r → kˣ) : Subalgebra vk.integer (ModelRing k r c d) where
  carrier := {x | ∀ u, (x.coeff u, u.1) ∈ polytopeMonoid vk t}
  mul_mem' := by
    intro a b ha hb u
    classical
    show ((a * b).coeff u, u.1) ∈ polytopeMonoid vk t
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem_polytopeMonoid _ _ fun s _ => sum_mem_polytopeMonoid _ _ fun s' _ => ?_
    dsimp only
    split_ifs with h
    · rw [← h]; exact mul_mem_polytopeMonoid (ha s) (hb s')
    · exact zero_mem_polytopeMonoid _
  add_mem' := by
    intro a b ha hb u
    show ((a + b).coeff u, u.1) ∈ polytopeMonoid vk t
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem_polytopeMonoid (ha u) (hb u)
  algebraMap_mem' := by
    intro a u
    classical
    show ((algebraMap vk.integer (ModelRing k r c d) a).coeff u, u.1) ∈ polytopeMonoid vk t
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      have ha : vk (a : k) ≤ 1 := a.2
      have : a • (1 : k) = (a : k) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [this]; exact const_mem_polytopeMonoid ha
    · rw [smul_zero]; exact zero_mem_polytopeMonoid _
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}

theorem single_mem_coeffSubalgebra {m : ℕ} {t : Fin m → Fin r → kˣ} {u : ExponentMonoid r c d} (a : k) (ht : (a, u.1) ∈ polytopeMonoid vk t) :
    AddMonoidAlgebra.single u a ∈ (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) := by
  classical
  intro s
  show ((AddMonoidAlgebra.single u a).coeff s, s.1) ∈ polytopeMonoid vk t
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact ht
  · exact zero_mem_polytopeMonoid _

theorem map_coeffSubalgebra_evalModelRing (e : Fin r → Kˣ) {m : ℕ} (t : Fin m → Fin r → kˣ) (y : Fin c → K) (W : Fin d → K) :
    (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)).map ((evalModelRing (k := k) e y W).restrictScalars vk.integer) =
      monoidTermAlgebra e (polytopeMonoid vk t) y W := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change evalModelRing (k := k) e y W x ∈ _
    rw [evalModelRing_apply, Finsupp.linearCombination_apply]
    refine Subalgebra.sum_mem _ fun u _ => ?_
    show x.coeff u • monomial e y W u ∈ _
    rw [Algebra.smul_def]
    unfold monomial Finsupp.prod
    rw [← mul_assoc]
    refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨(x.coeff u, u.1), hx u, rfl⟩))
    · rcases i with i | i
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro _ ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨AddMonoidAlgebra.single (q.2, 0) q.1, single_mem_coeffSubalgebra q.1 hq, ?_⟩
      change evalModelRing (k := k) e y W _ = _
      rw [evalModelRing_single, Algebra.smul_def]
      simp [monomial, monomialTerm, laurentMonomial]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_coeffSubalgebra 1 one_mem_polytopeMonoid, ?_⟩
      change evalModelRing (k := k) e y W _ = _
      simp [evalModelRing_single, monomial, laurentMonomial_zero]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_coeffSubalgebra 1 one_mem_polytopeMonoid, ?_⟩
      change evalModelRing (k := k) e y W _ = _
      simp [evalModelRing_single, monomial, laurentMonomial_zero]

theorem coeffSubalgebra_eq_top (t : Fin 0 → Fin r → kˣ) : (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ s => s.elim0

theorem range_evalModelRing (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) :
    ((evalModelRing (k := k) e y W).restrictScalars vk.integer).range = monoidTermAlgebra e Set.univ y W := by
  rw [← polytopeMonoid_eq_univ (vk := vk) (Fin.elim0 : Fin 0 → Fin r → kˣ), ← map_coeffSubalgebra_evalModelRing e _ y W, coeffSubalgebra_eq_top, Algebra.map_top]
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
