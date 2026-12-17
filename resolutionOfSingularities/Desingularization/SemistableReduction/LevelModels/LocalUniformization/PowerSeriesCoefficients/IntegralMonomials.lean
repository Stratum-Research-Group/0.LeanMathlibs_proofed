import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SplitTorificMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.SaturationOfAdjoin
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r c m : ℕ}

def pairMul {Λ : Type} [AddCommGroup Λ] (x y : k × Λ) : k × Λ := (x.1 * y.1, x.2 + y.2)

def monomial {ι : Type} [Fintype ι] (gen : ι → k × ExponentLattice r c) (v : ι → ℕ) (n : ℤ) : k × ExponentLattice r c :=
  (∏ i, (gen i).1 ^ v i, ∑ i, v i • (gen i).2 + n • ((0, 0, 1) : ExponentLattice r c))

section
variable {ι : Type} [Fintype ι] (gen : ι → k × ExponentLattice r c)

theorem monomial_add (v v' : ι → ℕ) (n n' : ℤ) : monomial gen (v + v') (n + n') = pairMul (monomial gen v n) (monomial gen v' n') := by
  refine Prod.ext ?_ ?_
  · simp only [monomial, pairMul, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  · simp only [monomial, pairMul, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem monomial_zero : monomial gen 0 0 = ((1 : k), (0 : ExponentLattice r c)) := by
  refine Prod.ext ?_ ?_ <;> simp [monomial]

theorem weight_monomial (wt : ExponentLattice r c →+ ℤ) (v : ι → ℕ) (n : ℤ) :
    wt (monomial gen v n).2 = ∑ i, (v i : ℤ) * wt (gen i).2 + n * wt (0, 0, 1) := by
  simp only [monomial, map_add, map_sum, map_nsmul, map_zsmul]
  simp only [nsmul_eq_mul, smul_eq_mul]

end

def IsIntegralMonomialIn (vk : Valuation k NNReal) (S : Finset (k × ExponentLattice r c)) (x : k × ExponentLattice r c) : Prop :=
  ∃ (e : k × ExponentLattice r c → ℕ) (u : k), vk u ≤ 1 ∧ x.1 = u * ∏ s ∈ S, s.1 ^ e s ∧ x.2 = ∑ s ∈ S, e s • s.2

theorem isIntegralMonomialIn_one (S : Finset (k × ExponentLattice r c)) : IsIntegralMonomialIn vk S ((1 : k), (0 : ExponentLattice r c)) :=
  ⟨0, 1, by simp, by simp, by simp⟩

theorem isIntegralMonomialIn_of_mem {S : Finset (k × ExponentLattice r c)} {s : k × ExponentLattice r c} (hs : s ∈ S) : IsIntegralMonomialIn vk S s := by
  refine ⟨fun z => if z = s then 1 else 0, 1, by simp, ?_, ?_⟩
  · simp [pow_ite, Finset.prod_ite_eq', hs]
  · simp [ite_smul, Finset.sum_ite_eq', hs]

theorem isIntegralMonomialIn_pairMul {S : Finset (k × ExponentLattice r c)} {x y : k × ExponentLattice r c} (hx : IsIntegralMonomialIn vk S x) (hy : IsIntegralMonomialIn vk S y) : IsIntegralMonomialIn vk S (pairMul x y) := by
  obtain ⟨e, u, hu, h1, h2⟩ := hx
  obtain ⟨e', u', hu', h1', h2'⟩ := hy
  refine ⟨e + e', u * u', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' hu hu'
  · simp only [pairMul, h1, h1', Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring
  · simp only [pairMul, h2, h2', Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem isIntegralMonomialIn_const_mul {S : Finset (k × ExponentLattice r c)} {x : k × ExponentLattice r c} (hx : IsIntegralMonomialIn vk S x) {a : k} (ha : vk a ≤ 1) :
    IsIntegralMonomialIn vk S (a * x.1, x.2) := by
  obtain ⟨e, u, hu, h1, h2⟩ := hx
  refine ⟨e, a * u, ?_, ?_, h2⟩
  · rw [map_mul]; exact mul_le_one' ha hu
  · simp only [h1]; ring

theorem isIntegralMonomialIn_monomial_nsmul {ι : Type} [Fintype ι] (gen : ι → k × ExponentLattice r c) {S : Finset (k × ExponentLattice r c)} {v : ι → ℕ} {n : ℤ}
    (h : IsIntegralMonomialIn vk S (monomial gen v n)) (j : ℕ) : IsIntegralMonomialIn vk S (monomial gen (j • v) (j * n)) := by
  induction j with
  | zero => simpa [monomial_zero] using isIntegralMonomialIn_one (vk := vk) S
  | succ j ih =>
    have e : monomial gen ((j + 1) • v) (((j + 1 : ℕ) : ℤ) * n) = monomial gen (j • v + v) ((j : ℤ) * n + n) := by
      congr 1
      · rw [succ_nsmul]
      · push_cast; ring
    rw [e, monomial_add]; exact isIntegralMonomialIn_pairMul ih h

theorem prod_pow_mem_polytopeMonoid {ι : Type} {t : Fin m → Fin r → kˣ} (T : Finset ι) (f : ι → k × (Fin r → ℤ)) (hf : ∀ i ∈ T, f i ∈ polytopeMonoid vk t)
    (v : ι → ℕ) : (∏ i ∈ T, (f i).1 ^ v i, ∑ i ∈ T, v i • (f i).2) ∈ polytopeMonoid vk t := by
  induction T using Finset.induction_on with
  | empty => simpa using (one_mem_polytopeMonoid (vk := vk) (t := t))
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_polytopeMonoid (pow_mem_polytopeMonoid (hf a (Finset.mem_insert_self a T)) (v a)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

section
variable (S₀ : Finset (k × (Fin r → ℤ)))

def listedGenerator (i : Fin S₀.card) : k × (Fin r → ℤ) := (S₀.equivFin.symm i : k × (Fin r → ℤ))

theorem listedGenerator_mem (i : Fin S₀.card) : listedGenerator S₀ i ∈ S₀ := (S₀.equivFin.symm i).2

theorem prod_eq_prod_listedGenerator {M : Type*} [CommMonoid M] (f : k × (Fin r → ℤ) → M) : ∏ s ∈ S₀, f s = ∏ i, f (listedGenerator S₀ i) := by
  rw [← Finset.prod_coe_sort S₀]; exact (Equiv.prod_comp S₀.equivFin.symm (fun s : S₀ => f s)).symm

theorem sum_eq_sum_listedGenerator {M : Type*} [AddCommMonoid M] (f : k × (Fin r → ℤ) → M) : ∑ s ∈ S₀, f s = ∑ i, f (listedGenerator S₀ i) := by
  rw [← Finset.sum_coe_sort S₀]; exact (Equiv.sum_comp S₀.equivFin.symm (fun s : S₀ => f s)).symm

def generators (c : ℕ) : Fin S₀.card ⊕ Fin c → k × ExponentLattice r c :=
  Sum.elim (fun i => ((listedGenerator S₀ i).1, ((listedGenerator S₀ i).2, 0, 0))) (fun j => (1, (0, Pi.single j 1, 0)))

theorem generators_fst_ne_zero (hS : ∀ s ∈ S₀, s.1 ≠ 0) (i : Fin S₀.card ⊕ Fin c) : (generators S₀ c i).1 ≠ 0 := by
  rcases i with i | j
  · exact hS _ (listedGenerator_mem S₀ i)
  · exact one_ne_zero

theorem monomial_fst (v : Fin S₀.card ⊕ Fin c → ℕ) (n : ℤ) :
    (monomial (generators S₀ c) v n).1 = ∏ i, (listedGenerator S₀ i).1 ^ v (Sum.inl i) := by
  simp [monomial, generators, Fintype.prod_sum_type]

theorem monomial_snd_fst (v : Fin S₀.card ⊕ Fin c → ℕ) (n : ℤ) :
    (monomial (generators S₀ c) v n).2.1 = ∑ i, v (Sum.inl i) • (listedGenerator S₀ i).2 := by
  simp [monomial, generators, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum]

theorem monomial_snd_snd_fst (v : Fin S₀.card ⊕ Fin c → ℕ) (n : ℤ) (j : Fin c) :
    (monomial (generators S₀ c) v n).2.2.1 j = (v (Sum.inr j) : ℤ) := by
  simp [monomial, generators, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem monomial_snd_snd_snd (v : Fin S₀.card ⊕ Fin c → ℕ) (n : ℤ) : (monomial (generators S₀ c) v n).2.2.2 = n := by
  simp [monomial, generators, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum]

variable {t : Fin m → Fin r → kˣ}

theorem monomial_mem_extendedExponentMonoid (hS : ∀ s ∈ S₀, s ∈ polytopeMonoid vk t ∧ s.1 ≠ 0) (v : Fin S₀.card ⊕ Fin c → ℕ) (n : ℤ) :
    monomial (generators S₀ c) v n ∈ extendedExponentMonoid (polytopeMonoid vk t) c := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · simp only [monomial]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (generators_fst_ne_zero S₀ (fun s hs => (hS s hs).2) i)
  · rw [monomial_fst, monomial_snd_fst]
    exact prod_pow_mem_polytopeMonoid Finset.univ (listedGenerator S₀) (fun i _ => (hS _ (listedGenerator_mem S₀ i)).1) _
  · rw [monomial_snd_snd_fst]; exact Int.natCast_nonneg _

theorem const_mul_mem_extendedExponentMonoid {x : k × ExponentLattice r c} (hx : x ∈ extendedExponentMonoid (polytopeMonoid vk t) c) {u : k} (hu0 : u ≠ 0) (hu : vk u ≤ 1) :
    (u * x.1, x.2) ∈ extendedExponentMonoid (polytopeMonoid vk t) c :=
  ⟨mul_ne_zero hu0 hx.1, by simpa [mul_comm] using integral_mul_mem_polytopeMonoid hx.2.1 hu, hx.2.2⟩

theorem exists_const_mul_monomial_of_mem (hgen : ∀ q ∈ polytopeMonoid vk t, GeneratedByIntegralConstantsAnd vk S₀ q) {x : k × ExponentLattice r c} (hx : x ∈ extendedExponentMonoid (polytopeMonoid vk t) c) :
    ∃ (u : k) (v : Fin S₀.card ⊕ Fin c → ℕ), u ≠ 0 ∧ vk u ≤ 1 ∧ x.1 = u * (monomial (generators S₀ c) v x.2.2.2).1 ∧
      x.2 = (monomial (generators S₀ c) v x.2.2.2).2 := by
  obtain ⟨e, a, ha, h1, h2⟩ := hgen _ hx.2.1
  refine ⟨a, Sum.elim (fun i => e (listedGenerator S₀ i)) (fun j => (x.2.2.1 j).toNat), ?_, ha, ?_, ?_⟩
  · rintro rfl; exact hx.1 (by simpa using h1)
  · rw [monomial_fst]; simpa [prod_eq_prod_listedGenerator S₀ (fun s => s.1 ^ e s)] using h1
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [monomial_snd_fst]; exact h2.trans (sum_eq_sum_listedGenerator S₀ (fun s => e s • s.2))
    · funext j; rw [monomial_snd_snd_fst]; simp [Int.toNat_of_nonneg (hx.2.2 j)]
    · rw [monomial_snd_snd_snd]

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
