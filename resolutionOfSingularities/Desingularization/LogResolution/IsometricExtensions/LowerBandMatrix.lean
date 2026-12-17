import Desingularization.LogResolution.IsometricExtensions.HullOfGenerators
import Desingularization.LogResolution.UniformizationStates.TriangularFrames
universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Submodule

theorem exists_strictMono_linearIndependent_subfamily {κ V : Type*} [Field κ] [AddCommGroup V] [Module κ V] :
    ∀ (N : ℕ) (a : Fin N → V), ∃ (n : ℕ) (e : Fin n → Fin N), StrictMono e ∧
      LinearIndependent κ (a ∘ e) ∧ ∀ s, a s ∈ span κ ((a ∘ e) '' {i | e i ≤ s}) := by
  intro N
  induction N with
  | zero => intro a; exact ⟨0, Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun s => s.elim0⟩
  | succ N ih =>
    intro a
    obtain ⟨n, e', he', hli, hsp⟩ := ih (Fin.init a)
    by_cases hl : a (Fin.last N) ∈ span κ (Set.range (Fin.init a ∘ e'))
    · refine ⟨n, Fin.castSucc ∘ e', Fin.strictMono_castSucc.comp he', hli, ?_⟩
      intro s
      cases s using Fin.lastCases with
      | last =>
        refine span_mono ?_ hl
        rintro _ ⟨i, rfl⟩
        exact ⟨i, Fin.le_last _, rfl⟩
      | cast s =>
        refine span_mono ?_ (hsp s)
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i, by simpa using hi, rfl⟩
    · refine ⟨n + 1, Fin.snoc (Fin.castSucc ∘ e') (Fin.last N), ?_, ?_, ?_⟩
      · intro i j hij
        cases j using Fin.lastCases with
        | last =>
          cases i using Fin.lastCases with
          | last => exact absurd hij (lt_irrefl _)
          | cast i => simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last]
        | cast j =>
          cases i using Fin.lastCases with
          | last => exact absurd hij (not_lt.2 (Fin.le_last _))
          | cast i =>
            simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.castSucc_lt_castSucc_iff]
            exact he' (Fin.castSucc_lt_castSucc_iff.1 hij)
      · rw [Fin.comp_snoc]
        exact (linearIndependent_finSnoc).2 ⟨hli, hl⟩
      · intro s
        cases s using Fin.lastCases with
        | last =>
          refine subset_span ⟨Fin.last n, by simp [Fin.snoc_last], by simp [Fin.snoc_last]⟩
        | cast s =>
          refine span_mono ?_ (hsp s)
          rintro _ ⟨i, hi, rfl⟩
          refine ⟨Fin.castSucc i, ?_, ?_⟩
          · simpa [Fin.snoc_castSucc] using hi
          · simp [Fin.snoc_castSucc, Fin.init]

section
variable {R : Type*} [CommRing R] {n : ℕ}

def IsLowerBand (d : ℕ) (X : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j : Fin n, (i : ℕ) < j + d → X i j = 0

theorem isLowerBand_mul {d e : ℕ} {X Y : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand d X) (hY : IsLowerBand e Y) :
    IsLowerBand (d + e) (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (i : ℕ) < k + d
  · rw [hX i k hk, zero_mul]
  · rw [hY k j (by omega), mul_zero]

theorem isLowerBand_sub {d : ℕ} {X Y : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand d X) (hY : IsLowerBand d Y) :
    IsLowerBand d (X - Y) := fun i j h => by simp [Matrix.sub_apply, hX i j h, hY i j h]

theorem isLowerBand_add {d : ℕ} {X Y : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand d X) (hY : IsLowerBand d Y) :
    IsLowerBand d (X + Y) := fun i j h => by simp [Matrix.add_apply, hX i j h, hY i j h]

theorem isLowerBand_mono {d d' : ℕ} {X : Matrix (Fin n) (Fin n) R} (h : d' ≤ d) (hX : IsLowerBand d X) :
    IsLowerBand d' X := fun i j hij => hX i j (by omega)

theorem eq_zero_of_isLowerBand {X : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand n X) : X = 0 := by
  ext i j; exact hX i j (by have := i.2; omega)

theorem isLowerUnitriangular_iff_isLowerBand_sub_one {g : Matrix (Fin n) (Fin n) R} : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsLowerUnitriangular g ↔ IsLowerBand 1 (g - 1) := by
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    rcases Nat.lt_or_ge (i : ℕ) j with h | h
    · have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
      simp [Matrix.sub_apply, h2 i j (Fin.lt_def.2 h), Matrix.one_apply_ne hne]
    · have e : i = j := Fin.ext (by omega)
      subst e; simp [Matrix.sub_apply, h1]
  · intro h
    refine ⟨fun a => ?_, fun a l hal => ?_⟩
    · have := h a a (by omega); simpa [Matrix.sub_apply, sub_eq_zero] using this
    · have := h a l (by have := Fin.lt_def.1 hal; omega)
      simpa [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hal)] using this

theorem isLowerBand_succ_succ_of_commutator {l : ℕ} {X Y E : Matrix (Fin n) (Fin n) R} (hX : IsLowerBand (l + 1) X) (hY : IsLowerBand 1 Y)
    (hE : IsLowerBand 1 E) (h : (1 + X) * (1 + Y) * (1 + E) = (1 + Y) * (1 + X)) : IsLowerBand (l + 2) E := by
  have h2 : E - ((Y * X - X * Y) - (X + Y + X * Y) * E) = (1 + X) * (1 + Y) * (1 + E) - (1 + Y) * (1 + X) := by
    noncomm_ring
  rw [h, sub_self, sub_eq_zero] at h2
  have hD : IsLowerBand (l + 2) (Y * X - X * Y) := isLowerBand_sub
    (by have := isLowerBand_mul hY hX; exact isLowerBand_mono (by omega) this)
    (by have := isLowerBand_mul hX hY; exact isLowerBand_mono (by omega) this)
  have hL : IsLowerBand 1 (X + Y + X * Y) := isLowerBand_add (isLowerBand_add (isLowerBand_mono (by omega) hX) hY)
    (isLowerBand_mono (by omega) (isLowerBand_mul hX hY))
  have key : ∀ k, IsLowerBand (min (k + 1) (l + 2)) E := by
    intro k
    induction k with
    | zero => exact isLowerBand_mono (by omega) hE
    | succ k ih =>
      rw [h2]
      refine isLowerBand_sub (isLowerBand_mono (by omega) hD) ?_
      exact isLowerBand_mono (by omega) (isLowerBand_mul hL ih)
  have := key (l + 1)
  rwa [min_self] at this

end

section
variable {κ A : Type*} [Field κ] [CommRing A] [Algebra κ A] {n : ℕ} {b : Fin n → A}

theorem eq_of_sum_smul_eq_of_linearIndependent (hb : LinearIndependent κ b) {c d : Fin n → κ}
    (h : ∑ j, c j • b j = ∑ j, d j • b j) : c = d := by
  have := (Fintype.linearIndependent_iff.1 hb) (c - d) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext j; exact sub_eq_zero.1 (this j)

open Classical in
noncomputable def matrixOnSpan (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A) : Matrix (Fin n) (Fin n) κ :=
  fun i j => if h : g (b i) ∈ span κ (Set.range b) then hb.repr ⟨g (b i), h⟩ j else 0

theorem apply_eq_sum_matrixOnSpan_smul (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A)
    (hg : ∀ i, g (b i) ∈ span κ (Set.range b)) (i : Fin n) : g (b i) = ∑ j, matrixOnSpan hb g i j • b j := by
  have := hb.linearCombination_repr ⟨g (b i), hg i⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [matrixOnSpan, dif_pos (hg i)]
  exact this.symm

theorem matrixOnSpan_eq (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A) (c : Matrix (Fin n) (Fin n) κ)
    (h : ∀ i, g (b i) = ∑ j, c i j • b j) : matrixOnSpan hb g = c := by
  have hg : ∀ i, g (b i) ∈ span κ (Set.range b) := fun i => by
    rw [h i]; exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)
  ext i j
  exact congrFun (eq_of_sum_smul_eq_of_linearIndependent hb ((apply_eq_sum_matrixOnSpan_smul hb g hg i).symm.trans (h i))) j

theorem matrixOnSpan_one (hb : LinearIndependent κ b) : matrixOnSpan hb 1 = 1 :=
  matrixOnSpan_eq hb 1 1 fun i => by simp [Matrix.one_apply]

theorem matrixOnSpan_mul (hb : LinearIndependent κ b) (g h : A ≃ₐ[κ] A)
    (hg : ∀ i, g (b i) ∈ span κ (Set.range b)) (hh : ∀ i, h (b i) ∈ span κ (Set.range b)) :
    matrixOnSpan hb (g * h) = matrixOnSpan hb h * matrixOnSpan hb g := by
  refine matrixOnSpan_eq hb _ _ fun i => ?_
  rw [AlgEquiv.mul_apply, apply_eq_sum_matrixOnSpan_smul hb h hh i, map_sum]
  simp only [map_smul, apply_eq_sum_matrixOnSpan_smul hb g hg, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem matrixOnSpan_injective (hb : LinearIndependent κ b) (hgen : Algebra.adjoin κ (Set.range b) = ⊤)
    {g h : A ≃ₐ[κ] A} (hg : ∀ i, g (b i) ∈ span κ (Set.range b))
    (hh : ∀ i, h (b i) ∈ span κ (Set.range b)) (e : matrixOnSpan hb g = matrixOnSpan hb h) : g = h := by
  apply AlgEquiv.coe_toAlgHom_injective
  refine AlgHom.ext_of_adjoin_eq_top hgen ?_
  rintro _ ⟨i, rfl⟩
  simp only [AlgEquiv.coe_toAlgHom]
  rw [apply_eq_sum_matrixOnSpan_smul hb g hg, apply_eq_sum_matrixOnSpan_smul hb h hh, e]

theorem isLowerBand_matrixOnSpan_sub_one (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A)
    (hΓ : ∀ i, g (b i) - b i ∈ span κ (b '' {j | j < i})) : IsLowerBand 1 (matrixOnSpan hb g - 1) := by
  have := fun i => (Finsupp.mem_span_image_iff_linearCombination κ).1 (hΓ i)
  choose l hl hsum using this
  have e : matrixOnSpan hb g = fun i j => (1 : Matrix (Fin n) (Fin n) κ) i j + l i j := by
    refine matrixOnSpan_eq hb g _ fun i => ?_
    rw [← sub_add_cancel (g (b i)) (b i), ← hsum i, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    simp [add_smul, Finset.sum_add_distrib, Matrix.one_apply, add_comm]
  intro i j hij
  have h0 : l i j = 0 := (Finsupp.mem_supported' κ _).1 (hl i) j (by
    simp only [Set.mem_setOf_eq, not_lt]; exact Fin.le_def.2 (by omega))
  rw [e]
  show (1 : Matrix (Fin n) (Fin n) κ) i j + l i j - (1 : Matrix (Fin n) (Fin n) κ) i j = 0
  rw [h0]; ring

theorem apply_mem_span_of_sub_mem_span_lt (hb : LinearIndependent κ b) (g : A ≃ₐ[κ] A)
    (hΓ : ∀ i, g (b i) - b i ∈ span κ (b '' {j | j < i})) (i : Fin n) :
    g (b i) ∈ span κ (Set.range b) := by
  rw [← sub_add_cancel (g (b i)) (b i)]
  exact add_mem (span_mono (Set.image_subset_range _ _) (hΓ i)) (subset_span ⟨i, rfl⟩)

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants
