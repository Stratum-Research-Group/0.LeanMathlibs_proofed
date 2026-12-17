import Desingularization.WeakFactorization.QuotientsAsBlowups.ComponentsOfAdjoin
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem map_mem_degree_zero (F : GradedExtension k K L) (r : K) : F.embedding r ∈ F.grading.pc 0 := by
  have h : SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement 0 (F.embedding r) :=
    Exists.intro r (by simp)
  exact (F.mem_grading_iff 0 _).2 h

private theorem mem_of_mem_iSup_of_indep (P T : (Fin 1 → ℤ) → Submodule k L) (hP : iSupIndep P)
    (hT : ∀ l, T l ≤ P l) (d : Fin 1 → ℤ) {c : L} (hc : c ∈ ⨆ l, T l) (hd : c ∈ P d) : c ∈ T d := by
  rw [iSup_split_single T d, Submodule.mem_sup] at hc
  obtain ⟨t, ht, u, hu, rfl⟩ := hc
  have hu' : u ∈ ⨆ (j) (_ : j ≠ d), P j := (iSup₂_mono fun j _ => hT j) hu
  have hud : u ∈ P d := by
    have hsub := (P d).sub_mem hd (hT d ht)
    simpa using hsub
  have h0 : u = 0 := Submodule.disjoint_def.1 (hP d) u hud hu'
  simpa [h0] using ht

private theorem mul_mem_iSup_of_graded (X : (Fin 1 → ℤ) → Submodule k L)
    (hX : ∀ l l' x y, x ∈ X l → y ∈ X l' → x * y ∈ X (l + l')) {x y : L}
    (hx : x ∈ ⨆ l, X l) (hy : y ∈ ⨆ l, X l) : x * y ∈ ⨆ l, X l := by
  refine Submodule.iSup_induction X (motive := fun x => x * y ∈ ⨆ l, X l) hx ?_ ?_ ?_
  · intro l x hx
    refine Submodule.iSup_induction X (motive := fun y => x * y ∈ ⨆ l, X l) hy ?_ ?_ ?_
    · intro l' y hy
      exact Submodule.mem_iSup_of_mem (l + l') (hX l l' x y hx hy)
    · simp
    · intro a b ha hb
      rw [mul_add]
      exact add_mem ha hb
  · simp
  · intro a b ha hb
    rw [add_mul]
    exact add_mem ha hb

private theorem adjoin_mem_iSup_of_graded (X : (Fin 1 → ℤ) → Submodule k L)
    (hX : ∀ l l' x y, x ∈ X l → y ∈ X l' → x * y ∈ X (l + l')) (h1 : (1 : L) ∈ X 0)
    {s : Set L} (hs : s ⊆ ((⨆ l, X l : Submodule k L) : Set L)) {x : L} (hx : x ∈ Algebra.adjoin k s) : x ∈ ⨆ l, X l := by
  have hone : (1 : L) ∈ ⨆ l, X l := Submodule.mem_iSup_of_mem 0 h1
  have hle := Algebra.adjoin_le (S := (⨆ l, X l).toSubalgebra hone
    (fun a b ha hb => mul_mem_iSup_of_graded X hX ha hb)) (s := s)
    (fun a ha => SetLike.mem_coe.2 (Submodule.mem_toSubalgebra.2 (SetLike.mem_coe.1 (hs ha))))
  exact Submodule.mem_toSubalgebra.1 (hle hx)

theorem degree_span_selection : ∀ F : GradedExtension k K L, DegreeSpanSelection F := by
  intro F A R hA D c hc hcD
  let X : (Fin 1 → ℤ) → Submodule k L := fun l =>
    Submodule.span k {x | ∃ r ∈ R, ∃ a ∈ A, a ∈ F.grading.pc l ∧ x = F.embedding r * a}
  have hmul : ∀ l l' x y, x ∈ X l → y ∈ X l' → x * y ∈ X (l + l') := by
    intro l l' x y hx hy
    have hxy := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine Submodule.span_mono ?_ hxy
    rintro _ ⟨_, ⟨r, hr, a, ha, hal, rfl⟩, _, ⟨r', hr', a', ha', hal', rfl⟩, rfl⟩
    exact ⟨r * r', R.mul_mem hr hr', a * a', A.mul_mem ha ha', F.grading.mul l l' a a' hal hal',
      by rw [map_mul]; ring⟩
  have h1 : (1 : L) ∈ X 0 :=
    Submodule.subset_span ⟨1, R.one_mem, 1, A.one_mem, F.grading.one, by simp⟩
  have hgen : (F.embedding '' (R : Set K) ∪ (A : Set L)) ⊆ ((⨆ l, X l : Submodule k L) : Set L) := by
    rintro y (⟨r, hr, rfl⟩ | hy)
    · exact Submodule.mem_iSup_of_mem (0 : Fin 1 → ℤ)
        (Submodule.subset_span ⟨r, hr, 1, A.one_mem, F.grading.one, by simp⟩)
    · have hy' : y ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hA hy
      have hle2 : (⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A) ≤ ⨆ l, X l := by
        refine iSup_mono fun l => ?_
        intro b hb
        exact Submodule.subset_span ⟨1, R.one_mem, b, hb.2, hb.1, by simp⟩
      exact hle2 hy'
  have hcX : c ∈ ⨆ l, X l := adjoin_mem_iSup_of_graded X hmul h1 hgen hc
  have hle : ∀ l, X l ≤ F.grading.pc l := by
    intro l
    rw [Submodule.span_le]
    rintro _ ⟨r, -, a, -, hal, rfl⟩
    simpa using F.grading.mul 0 l _ _ (map_mem_degree_zero F r) hal
  exact mem_of_mem_iSup_of_indep F.grading.pc X F.grading.indep hle (fun _ => D) hcX hcD

theorem not_isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : x ∈ R) (hxn : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : y ∈ R) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  intro hxy
  obtain ⟨-, hxy0, hinv⟩ := hxy
  apply hxn
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
  refine ⟨hx, hx0, ?_⟩
  have hxinv : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [hxinv]
  exact R.mul_mem hy hinv

theorem not_isUnitIn_add {R : Subalgebra k L} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {x y : L} (hx : x ∈ R) (hxn : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x)
    (hy : y ∈ R) (hyn : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R y) : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (x + y) := by
  intro hs
  obtain ⟨-, hs0, hinv⟩ := hs
  have hxu : x * (x + y)⁻¹ ∈ R := R.mul_mem hx hinv
  rcases hloc _ hxu with h1 | h1
  · exact not_isUnitIn_mul hx hxn hinv h1
  · have hrw : 1 - x * (x + y)⁻¹ = y * (x + y)⁻¹ := by
      rw [sub_eq_iff_eq_add, ← add_mul, add_comm y x, mul_inv_cancel₀ hs0]
    rw [hrw] at h1
    exact not_isUnitIn_mul hy hyn hinv h1

theorem homogeneous_unit_generator : ∀ F : GradedExtension k K L, HomogeneousUnitGenerator F := by
  intro F G R s hloc hG hGR f m hf hfu hfm hsm
  by_contra hne
  have hne' : ∀ y ∈ G, ∀ δ : ℤ, y ∈ F.homogeneousPart δ → 0 < s * δ →
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R y :=
    fun y hy δ hδ hs hu => hne ⟨y, hy, δ, hδ, hs, hu⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin 1 → ℤ) → Submodule k L, ∀ l x, x ∈ X l ↔
      (x ∈ F.grading.pc l ∧ x ∈ R ∧ (0 < s * l 0 → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x)) :=
    ⟨fun l =>
      { carrier := {x | x ∈ F.grading.pc l ∧ x ∈ R ∧ (0 < s * l 0 → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x)}
        add_mem' := fun {a b} ha hb =>
          ⟨add_mem ha.1 hb.1, add_mem ha.2.1 hb.2.1,
            fun h => not_isUnitIn_add hloc ha.2.1 (ha.2.2 h) hb.2.1 (hb.2.2 h)⟩
        zero_mem' := ⟨zero_mem _, zero_mem _, by
          intro _ h
          obtain ⟨-, h0, -⟩ := h
          exact h0 rfl⟩
        smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, R.smul_mem hx.2.1 c, by
          intro h
          rw [Algebra.smul_def, mul_comm]
          exact not_isUnitIn_mul hx.2.1 (hx.2.2 h) (R.algebraMap_mem c)⟩ },
      fun l x => Iff.rfl⟩
  have hmul : ∀ l l' x y, x ∈ X l → y ∈ X l' → x * y ∈ X (l + l') := by
    intro l l' x y hx hy
    rw [hX] at hx hy ⊢
    refine ⟨F.grading.mul l l' x y hx.1 hy.1, R.mul_mem hx.2.1 hy.2.1, fun h => ?_⟩
    have hpos : 0 < s * l 0 ∨ 0 < s * l' 0 := by
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      simp only [Pi.add_apply, mul_add] at h
      linarith [hc.1, hc.2]
    rcases hpos with hp | hp
    · exact not_isUnitIn_mul hx.2.1 (hx.2.2 hp) hy.2.1
    · rw [mul_comm]
      exact not_isUnitIn_mul hy.2.1 (hy.2.2 hp) hx.2.1
  have h1 : (1 : L) ∈ X 0 := by
    rw [hX]
    refine ⟨F.grading.one, R.one_mem, fun h => ?_⟩
    simp at h
  have hGX : G ⊆ ((⨆ l, X l : Submodule k L) : Set L) := by
    intro y hy
    obtain ⟨δ, hδ⟩ := hG y hy
    exact Submodule.mem_iSup_of_mem (fun _ => δ)
      ((hX _ _).2 ⟨hδ, hGR (Algebra.subset_adjoin hy), fun h => hne' y hy δ hδ h⟩)
  have hfX : f ∈ ⨆ l, X l := adjoin_mem_iSup_of_graded X hmul h1 hGX hf
  have hle : ∀ l, X l ≤ F.grading.pc l := by
    intro l x hx
    exact ((hX l x).1 hx).1
  have hfm' : f ∈ X (fun _ => m) :=
    mem_of_mem_iSup_of_indep F.grading.pc X F.grading.indep hle (fun _ => m) hfX hfm
  exact ((hX _ _).1 hfm').2.2 hsm hfu

end Desingularization.WeakFactorization.QuotientsAsBlowups
