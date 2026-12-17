import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExistsClosedEmbeddingIntoAmbient
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem dominates_trans {O R S : Subalgebra k K} (h1 : Dominates O R) (h2 : Dominates R S) : Dominates O S :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isUnitIn_mul_of_chartAxioms (_hB : ChartAxioms k) {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) := by
  refine ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, ?_⟩
  rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2

theorem isUnitIn_pow (hB : ChartAxioms k) {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => simpa using (⟨R.one_mem, one_ne_zero, by simp⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R 1)
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul_of_chartAxioms hB ih hx

theorem div_mem_projectiveChart {N : ℕ} (s : Fin (N + 1) → K) (a i : Fin (N + 1)) : s i / s a ∈ projectiveChart (k := k) s a :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem exists_pow_mul_mem_projectiveChart {N : ℕ} (s : Fin (N + 1) → K) (hs : ∀ a, s a ≠ 0) (a c : Fin (N + 1)) {x : K}
    (hx : x ∈ projectiveChart (k := k) s a) : ∃ n : ℕ, (s a / s c) ^ n * x ∈ projectiveChart (k := k) s c := by
  have ht : s a / s c ∈ projectiveChart (k := k) s c := div_mem_projectiveChart s c a
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, ?_⟩
    have : (s a / s c) ^ 1 * (s i / s a) = s i / s c := by
      field_simp [hs a, hs c]
    rw [this]; exact div_mem_projectiveChart s c i
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (s a / s c) ^ (n + m) * (x + y) =
        (s a / s c) ^ m * ((s a / s c) ^ n * x) + (s a / s c) ^ n * ((s a / s c) ^ m * y) := by ring
    rw [this]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hn)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have : (s a / s c) ^ (n + m) * (x * y) = ((s a / s c) ^ n * x) * ((s a / s c) ^ m * y) := by ring
    rw [this]; exact Subalgebra.mul_mem _ hn hm

theorem mem_spec_projectiveChart_of_dominates (hB : ChartAxioms k) {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) {R O : Subalgebra k K}
    {a c : Fin (N + 1)} (hR : R ∈ spec (projectiveChart (k := k) s a)) (hO : Dominates O R)
    (hc : ∀ i, s i / s c ∈ O) : R ∈ spec (projectiveChart (k := k) s c) := by
  obtain ⟨hloc, hle, hfr⟩ := (hB.spec_iff).1 hR
  have htR : s c / s a ∈ R := hle (div_mem_projectiveChart s a c)
  have htU : IsUnitIn R (s c / s a) := by
    by_contra hn
    have : s c / s a ∈ nonUnitsIn O := hO.2 ⟨htR, hn⟩
    refine this.2 ⟨hO.1 htR, div_ne_zero (hs c) (hs a), ?_⟩
    rw [inv_div]; exact hc a
  have hinv : s a / s c ∈ R := by have := htU.2.2; rwa [inv_div] at this
  have hcle : projectiveChart (k := k) s c ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    have : s i / s c = s i / s a * (s a / s c) := by field_simp [hs a, hs c]
    show s i / s c ∈ R
    rw [this]; exact R.mul_mem (hle (div_mem_projectiveChart s a i)) hinv
  have hU' : IsUnitIn R (s a / s c) := ⟨hinv, div_ne_zero (hs a) (hs c), by rw [inv_div]; exact htR⟩
  refine (hB.spec_iff).2 ⟨hloc, hcle, fun x hx => ?_⟩
  obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hfr x hx
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_projectiveChart s hs a c hp
  obtain ⟨m, hm⟩ := exists_pow_mul_mem_projectiveChart s hs a c hq
  have ht : s a / s c ∈ projectiveChart (k := k) s c := div_mem_projectiveChart s c a
  refine ⟨(s a / s c) ^ m * ((s a / s c) ^ n * p), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hn,
    (s a / s c) ^ n * ((s a / s c) ^ m * q), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ht _) hm, ?_, ?_⟩
  · have : (s a / s c) ^ n * ((s a / s c) ^ m * q) = (s a / s c) ^ (n + m) * q := by ring
    rw [this]; exact isUnitIn_mul_of_chartAxioms hB (isUnitIn_pow hB hU' _) hqU
  · have h1 : (s a / s c) ≠ 0 := div_ne_zero (hs a) (hs c)
    have h2 : q ≠ 0 := hqU.2.1
    field_simp

def toValuationSubring (O : Subalgebra k K) (h : ∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) : ValuationSubring K :=
  { O.toSubring with mem_or_inv_mem' := h }

theorem exists_forall_div_mem_of_isValuationSubalgebra {N : ℕ} (s : Fin (N + 1) → K) (hs : ∀ a, s a ≠ 0) {O : Subalgebra k K} (hO : IsValuationSubalgebra O) :
    ∃ c, ∀ i, s i / s c ∈ O := by
  let V := toValuationSubring O hO
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨0, Finset.mem_univ _⟩
  refine ⟨c, fun i => ?_⟩
  have : s i / s c ∈ V := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    have hne : V.valuation (s c) ≠ 0 := by simp [hs c]
    exact (div_le_one₀ (zero_lt_iff.2 hne)).2 (hc i (Finset.mem_univ _))
  exact this

theorem eq_of_dominates_of_mem_projectiveClosure (hB : ChartAxioms k) {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) {R R' O : Subalgebra k K}
    (hR : R ∈ projectiveClosure (k := k) s) (hR' : R' ∈ projectiveClosure (k := k) s) (hO : IsValuationSubalgebra O)
    (h1 : Dominates O R) (h2 : Dominates O R') : R = R' := by
  obtain ⟨c, hc⟩ := exists_forall_div_mem_of_isValuationSubalgebra s hs hO
  simp only [projectiveClosure, Set.mem_iUnion] at hR hR'
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hR'
  have hRc := mem_spec_projectiveChart_of_dominates hB hs ha h1 hc
  have hR'c := mem_spec_projectiveChart_of_dominates hB hs hb h2 hc
  have hcO : projectiveChart (k := k) s c ≤ O := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hc i)
  obtain ⟨R0, -, huniq⟩ := hB.centre (hB.val hO).1 hcO
  exact (huniq R ⟨hRc, h1⟩).trans (huniq R' ⟨hR'c, h2⟩).symm

theorem spec_away_subset (hB : ChartAxioms k) {A : Subalgebra k K} {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    spec (away A f) ⊆ spec A := by
  intro R hR
  obtain ⟨hloc, hle, hfr⟩ := (hB.spec_iff).1 hR
  have hA : A ≤ away A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfi : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)
  have hfU : IsUnitIn R f := ⟨hle (hA hf), hf0, hle hfi⟩
  refine (hB.spec_iff).2 ⟨hloc, hA.trans hle, fun x hx => ?_⟩
  obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hfr x hx
  obtain ⟨n, hn⟩ := (hB.mem_away hf hf0).1 hp
  obtain ⟨m, hm⟩ := (hB.mem_away hf hf0).1 hq
  refine ⟨f ^ m * (f ^ n * p), A.mul_mem (A.pow_mem hf _) hn, f ^ n * (f ^ m * q),
    A.mul_mem (A.pow_mem hf _) hm, ?_, ?_⟩
  · have : f ^ n * (f ^ m * q) = f ^ (n + m) * q := by ring
    rw [this]; exact isUnitIn_mul_of_chartAxioms hB (isUnitIn_pow hB hfU _) hqU
  · have h2 : q ≠ 0 := hqU.2.1
    field_simp

theorem spec_subset_spec_of_le (hB : ChartAxioms k) {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) {C D : Subalgebra k K}
    (hCD : C ≤ D) (hC : spec C ⊆ projectiveClosure (k := k) s) (hD : spec D ⊆ projectiveClosure (k := k) s) : spec D ⊆ spec C := by
  intro R hR
  obtain ⟨hloc, hle, -⟩ := (hB.spec_iff).1 hR
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := hB.centre hloc (hCD.trans hle)
  obtain ⟨O, hO, hOR⟩ := hB.val_ex hloc
  have := eq_of_dominates_of_mem_projectiveClosure hB hs (hD hR) (hC hR0) hO hOR (dominates_trans hOR hdom)
  rw [this]; exact hR0

theorem spec_projectiveChart_subset {N : ℕ} (s : Fin (N + 1) → K) (a : Fin (N + 1)) :
    spec (projectiveChart (k := k) s a) ⊆ projectiveClosure (k := k) s :=
  Set.subset_iUnion (fun a => spec (projectiveChart (k := k) s a)) a

theorem exists_away_neighborhood_of_isOpenSubspace (hB : ChartAxioms k) {N : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) {X : PointSpace k K}
    (hXo : IsOpenSubspace X (projectiveClosure (k := k) s)) {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π) {R : Subalgebra k K}
    {a : Fin (N + 1)} (hR : R ∈ X) (hRa : R ∈ spec (projectiveChart (k := k) s a)) :
    ∃ f ∈ projectiveChart (k := k) s a, IsUnitIn R f ∧ ∃ S : Set K, S.Finite ∧ (∃ g ∈ S, g ≠ 0) ∧
      S ⊆ away (projectiveChart (k := k) s a) f ∧
      ∀ R' ∈ spec (away (projectiveChart (k := k) s a) f), R' ∈ X ∧ π R' = spanIn R' S := by
  obtain ⟨C, hC, hRC, hCX⟩ := hXo.2 R hR
  obtain ⟨S, hSfin, hSC, hS0, hSgen⟩ := hπ C hC hCX
  obtain ⟨T, hT⟩ := hC.1
  have hCR : C ≤ R := ((hB.spec_iff).1 hRC).2.1
  obtain ⟨f, hf, hfU, hsub⟩ := hB.spread hRa ((T.finite_toSet).union hSfin)
    (Set.union_subset (fun x hx => hCR (hT ▸ Algebra.subset_adjoin hx)) (hSC.trans hCR))
  refine ⟨f, hf, hfU, S, hSfin, hS0, fun x hx => hsub (Or.inr hx), ?_⟩
  have hCD : C ≤ away (projectiveChart (k := k) s a) f := by
    rw [← hT]; exact Algebra.adjoin_le (fun x hx => hsub (Or.inl hx))
  have hD : spec (away (projectiveChart (k := k) s a) f) ⊆ projectiveClosure (k := k) s :=
    (spec_away_subset hB hf hfU.2.1).trans (spec_projectiveChart_subset s a)
  have key := spec_subset_spec_of_le hB hs hCD (hCX.trans hXo.1) hD
  intro R' hR'
  exact ⟨hCX (key hR'), hSgen R' (key hR')⟩

end ExistsClosedEmbeddingIntoAmbient
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
