import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors
universe u
variable {R₀ K K' : Type u} [CommRing R₀] [Field K] [Algebra R₀ K] [Field K'] [Algebra R₀ K']

def IsUnitIn (R : Subalgebra R₀ K) (f : K) : Prop := f ∈ R ∧ f ≠ 0 ∧ f⁻¹ ∈ R
def nonUnits (R : Subalgebra R₀ K) : Set K := {f | f ∈ R ∧ ¬ IsUnitIn R f}
def IsResidueMap (ξ : Subalgebra R₀ K) (ρ : ξ →ₐ[R₀] K') : Prop :=
  Function.Surjective ρ ∧ ∀ f : ξ, ρ f = 0 ↔ ¬ IsUnitIn ξ (f : K)
def HasReducedCoefficients {ξ : Subalgebra R₀ K} (ρ : ξ →ₐ[R₀] K') {c : ℕ} (y : Fin c → K) (f : K) (a : Fin c → K') : Prop :=
  ∃ g : Fin c → ξ, f = ∑ l, (g l : K) * y l ∧ ∀ l, a l = ρ (g l)
def IsMinimalGenerators (ξ : Subalgebra R₀ K) {c : ℕ} (y : Fin c → K) : Prop :=
  nonUnits ξ = (Submodule.span ξ (Set.range y) : Set K) ∧ ∀ g : Fin c → K, (∀ l, g l ∈ ξ) → ∑ l, g l * y l ∈
    ((Submodule.span ξ (nonUnits ξ) * Submodule.span ξ (nonUnits ξ) : Submodule ξ K) : Set K) → ∀ l, g l ∈ nonUnits ξ
def coefficientMinors {ξ : Subalgebra R₀ K} (ρ : ξ →ₐ[R₀] K') {c : ℕ} (y : Fin c → K) (I : Set K) : Set K' :=
  {δ | ∃ (f : Fin c → K) (a : Fin c → Fin c → K'), (∀ i, f i ∈ I ∧ HasReducedCoefficients ρ y (f i) (a i)) ∧ δ = (Matrix.of a).det}
def inverseMulSpan (S : Subalgebra R₀ K') (Δ : Set K') : Set K' :=
  (Submodule.span S {x | ∃ δ ∈ Δ, ∃ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) ∧ x = z * δ} : Set K')

variable {ξ : Subalgebra R₀ K} {ρ : ξ →ₐ[R₀] K'} {c : ℕ} {y : Fin c → K}

theorem residue_eq_zero_of_sum_eq_zero (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGenerators ξ y) (g : Fin c → ξ) (h : ∑ l, (g l : K) * y l = 0) (l : Fin c) : ρ (g l) = 0 := by
  have := hy.2 (fun l => (g l : K)) (fun l => (g l).2) (by rw [h]; exact Submodule.zero_mem _) l
  exact (hρ.2 _).2 this.2

theorem coef_unique (hρ : IsResidueMap ξ ρ) (hy : IsMinimalGenerators ξ y) {f : K} {a a' : Fin c → K'} (h : HasReducedCoefficients ρ y f a) (h' : HasReducedCoefficients ρ y f a') : a = a' := by
  obtain ⟨g, hg, ha⟩ := h
  obtain ⟨g', hg', ha'⟩ := h'
  funext l
  have := residue_eq_zero_of_sum_eq_zero hρ hy (fun l => g l - g' l) (by
    simp only [AddSubgroupClass.coe_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← hg, ← hg', sub_self]) l
  rw [ha, ha', ← sub_eq_zero, ← map_sub]; exact this

theorem exists_coef (hy : IsMinimalGenerators ξ y) {f : K} (hf : f ∈ nonUnits ξ) : ∃ a, HasReducedCoefficients ρ y f a := by
  rw [hy.1] at hf
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  exact ⟨fun l => ρ (g l), g, by rw [← hg]; rfl, fun _ => rfl⟩

theorem minGen_mem_nonUnits (hy : IsMinimalGenerators ξ y) (l : Fin c) : y l ∈ nonUnits ξ := by
  rw [hy.1]; exact Submodule.subset_span ⟨l, rfl⟩

theorem coef_of_eq_sum_mul {c' : ℕ} {y' : Fin c' → K} (t : Fin c' → Fin c → ξ) (ht : ∀ m, y' m = ∑ l, (t m l : K) * y l) {f : K} {a' : Fin c' → K'}
    (h : HasReducedCoefficients ρ y' f a') : HasReducedCoefficients ρ y f (fun l => ∑ m, a' m * ρ (t m l)) := by
  obtain ⟨g, hg, ha⟩ := h
  refine ⟨fun l => ∑ m, g m * t m l, ?_, fun l => ?_⟩
  · rw [hg]
    simp only [ht, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  · simp only [map_sum, map_mul, ha]

theorem exists_eq_sum_mul_of_minGen {c' : ℕ} {y' : Fin c' → K} (hy : IsMinimalGenerators ξ y) (hy' : IsMinimalGenerators ξ y') :
    ∃ t : Fin c' → Fin c → ξ, ∀ m, y' m = ∑ l, (t m l : K) * y l := by
  have : ∀ m, ∃ g : Fin c → ξ, y' m = ∑ l, (g l : K) * y l := fun m => by
    have hf := minGen_mem_nonUnits hy' m
    rw [hy.1] at hf
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
    exact ⟨g, by rw [← hg]; rfl⟩
  choose t ht using this
  exact ⟨t, ht⟩

theorem residue_change_matrix_mul_eq_one (hρ : IsResidueMap ξ ρ) {c' : ℕ} {y' : Fin c' → K} (hy' : IsMinimalGenerators ξ y') (t : Fin c' → Fin c → ξ) (s : Fin c → Fin c' → ξ)
    (ht : ∀ m, y' m = ∑ l, (t m l : K) * y l) (hs : ∀ l, y l = ∑ m, (s l m : K) * y' m) :
    (Matrix.of fun m l => ρ (t m l)) * (Matrix.of fun l m => ρ (s l m)) = (1 : Matrix (Fin c') (Fin c') K') := by
  classical
  ext m n
  have h1 : HasReducedCoefficients ρ y' (y' m) (fun n => ∑ l, ρ (t m l) * ρ (s l n)) :=
    coef_of_eq_sum_mul s hs (a' := fun l => ρ (t m l)) ⟨t m, ht m, fun _ => rfl⟩
  have h2 : HasReducedCoefficients ρ y' (y' m) (fun n => if m = n then 1 else 0) :=
    ⟨fun n => if m = n then 1 else 0, by
      rw [Finset.sum_eq_single m (fun b _ hb => by simp only [if_neg (Ne.symm hb)]; simp) (fun h => absurd (Finset.mem_univ m) h)]
      simp, fun n => by
      show (if m = n then (1 : K') else 0) = ρ (if m = n then 1 else 0)
      split_ifs <;> simp⟩
  have := congrFun (coef_unique hρ hy' h1 h2) n
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact this

theorem exists_minors_eq_image_mul (hρ : IsResidueMap ξ ρ) {c' : ℕ} {y' : Fin c' → K} (hy : IsMinimalGenerators ξ y) (hy' : IsMinimalGenerators ξ y') :
    ∃ u : K', u ≠ 0 ∧ ∀ I : Set K, coefficientMinors ρ y I = (fun δ => u * δ) '' coefficientMinors ρ y' I := by
  classical
  obtain ⟨t, ht⟩ := exists_eq_sum_mul_of_minGen hy hy'
  obtain ⟨s, hs⟩ := exists_eq_sum_mul_of_minGen hy' hy
  have hTS := residue_change_matrix_mul_eq_one hρ hy' t s ht hs
  have hST := residue_change_matrix_mul_eq_one hρ hy s t hs ht
  have hc : c' = c := by simpa using Matrix.square_of_invertible _ _ hTS hST
  subst hc
  have hdet : (Matrix.of fun m l => ρ (t m l)).det * (Matrix.of fun l m => ρ (s l m)).det = 1 := by
    rw [← Matrix.det_mul, hTS, Matrix.det_one]
  refine ⟨(Matrix.of fun m l => ρ (t m l)).det, left_ne_zero_of_mul_eq_one hdet, fun I => Set.Subset.antisymm ?_ ?_⟩
  · rintro δ ⟨f, a, hfa, rfl⟩
    refine ⟨(Matrix.of fun i m => ∑ l, a i l * ρ (s l m)).det, ⟨f, _, fun i => ⟨(hfa i).1, coef_of_eq_sum_mul s hs (hfa i).2⟩, rfl⟩, ?_⟩
    have : (Matrix.of fun i m => ∑ l, a i l * ρ (s l m)) = Matrix.of a * Matrix.of fun l m => ρ (s l m) := by
      ext i m; rw [Matrix.mul_apply]; rfl
    show _ * _ = _
    rw [this, Matrix.det_mul, mul_comm, mul_assoc, mul_comm _ (Matrix.det _), hdet, mul_one]
  · rintro _ ⟨δ, ⟨f, a, hfa, rfl⟩, rfl⟩
    refine ⟨f, _, fun i => ⟨(hfa i).1, coef_of_eq_sum_mul t ht (hfa i).2⟩, ?_⟩
    have : (Matrix.of fun i l => ∑ m, a i m * ρ (t m l)) = Matrix.of a * Matrix.of fun m l => ρ (t m l) := by
      ext i m; rw [Matrix.mul_apply]; rfl
    show _ * _ = _
    rw [this, Matrix.det_mul, mul_comm]

theorem invProd_image_mul (S : Subalgebra R₀ K') {u : K'} (hu : u ≠ 0) (Δ : Set K') : inverseMulSpan S ((fun δ => u * δ) '' Δ) = inverseMulSpan S Δ := by
  unfold inverseMulSpan
  congr 2
  ext x
  constructor
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, z, hz, rfl⟩
    exact ⟨δ, hδ, z * u, fun δ' hδ' => by rw [mul_assoc]; exact hz _ ⟨δ', hδ', rfl⟩, by ring⟩
  · rintro ⟨δ, hδ, z, hz, rfl⟩
    refine ⟨_, ⟨δ, hδ, rfl⟩, z * u⁻¹, ?_, ?_⟩
    · rintro _ ⟨δ', hδ', rfl⟩
      have : z * u⁻¹ * (u * δ') = z * δ' := by field_simp
      rw [this]; exact hz _ hδ'
    · field_simp

theorem invProd_subset_of_span (S : Subalgebra R₀ K') {Δ Δ' : Set K'} (h : Δ ⊆ Submodule.span S Δ') (h' : Δ' ⊆ Submodule.span S Δ) :
    inverseMulSpan S Δ ⊆ inverseMulSpan S Δ' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨δ, hδ, z, hz, rfl⟩
  have hz' : ∀ δ' ∈ Submodule.span S Δ, z * δ' ∈ S := fun δ' hδ' => by
    induction hδ' using Submodule.span_induction with
    | mem x hx => exact hz x hx
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact S.mul_mem r.2 hx
  have key : ∀ d ∈ Submodule.span S Δ', z * d ∈ Submodule.span S {x | ∃ δ ∈ Δ', ∃ z : K', (∀ δ' ∈ Δ', z * δ' ∈ S) ∧ x = z * δ} := fun d hd => by
    induction hd using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, z, fun δ' hδ' => hz' _ (h' hδ'), rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]
      have := Submodule.smul_mem _ r hx
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  exact key δ (h hδ)

theorem invProd_congr (S : Subalgebra R₀ K') {Δ Δ' : Set K'} (h : Submodule.span S Δ = Submodule.span S Δ') : inverseMulSpan S Δ = inverseMulSpan S Δ' :=
  Set.Subset.antisymm (invProd_subset_of_span S (h ▸ Submodule.subset_span) (h ▸ Submodule.subset_span))
    (invProd_subset_of_span S (h ▸ Submodule.subset_span) (h ▸ Submodule.subset_span))

theorem invProd_subset (S : Subalgebra R₀ K') (Δ : Set K') : inverseMulSpan S Δ ⊆ S := by
  intro x hx
  have hx' : x ∈ Submodule.span S {x | ∃ δ ∈ Δ, ∃ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) ∧ x = z * δ} := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx => obtain ⟨δ, hδ, z, hz, rfl⟩ := hx; exact hz δ hδ
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact S.mul_mem r.2 hx

end Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors
