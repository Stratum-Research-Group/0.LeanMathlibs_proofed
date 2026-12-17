import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem exists_submatrix_det_ne_zero_of_mul_eq_one {F : Type*} [Field F] {S σ : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    (M : Matrix S σ F) (G : Matrix σ S F) (h : M * G = 1) :
    ∃ a : S → σ, (M.submatrix id a).det ≠ 0 := by
  classical
  have hsp : Submodule.span F (Set.range M.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    intro w
    refine ⟨G.mulVec w, ?_⟩
    simp [Matrix.mulVec_mulVec, h]
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' F M.col
  let b : Module.Basis κ F (S → F) := Module.Basis.mk hli (by rw [hs, hsp])
  let e : S ≃ κ := (Pi.basisFun F S).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent F (M.submatrix id (a ∘ e)).col := by
    have : (M.submatrix id (a ∘ e)).col = (M.col ∘ a) ∘ e := by
      funext i j; rfl
    rw [this]; exact hli.comp e e.injective
  have := Matrix.linearIndependent_cols_iff_isUnit.mp hli'
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
  exact this

theorem exists_submatrix_det_isUnit_of_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R] {S σ : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    (M : Matrix S σ R) (G : Matrix σ S R) (h : M * G = 1) :
    ∃ a : S → σ, IsUnit (M.submatrix id a).det := by
  classical
  let f := IsLocalRing.residue R
  have h' : M.map f * G.map f = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one f (map_zero f) (map_one f)]
  obtain ⟨a, ha⟩ := exists_submatrix_det_ne_zero_of_mul_eq_one _ _ h'
  refine ⟨a, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have : f (M.submatrix id a).det = ((M.map f).submatrix id a).det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact ha

theorem exists_isUnit_det_rows_of_mul_eq_one {R : Type*} [CommRing R] [IsLocalRing R] {N ι σ : Type*} [Fintype N] [DecidableEq N]
    [Fintype ι] [DecidableEq ι] [Fintype σ]
    (M : Matrix N σ R) (G : Matrix σ N R) (h : M * G = 1) (s : ι → N) (hs : Function.Injective s) :
    ∃ a : ι → σ, IsUnit (Matrix.of fun i l => M (s i) (a l)).det := by
  have h2 : M.submatrix s id * G.submatrix id s = 1 := by
    ext i i'
    have := congrFun (congrFun h (s i)) (s i')
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases hi : i = i'
    · subst hi; simp
    · simp [hi, hs.ne hi]
  obtain ⟨a, ha⟩ := exists_submatrix_det_isUnit_of_mul_eq_one _ _ h2
  exact ⟨a, by simpa [Matrix.submatrix] using ha⟩

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem smul_eq_coe_mul (R : Subalgebra k K) (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem mem_spanIn_of_mem (R : Subalgebra k K) {S : Set K} {x : K} (h : x ∈ S) : x ∈ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.subset_span h

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  exact this

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) (hy : y ∈ Desingularization.LogRegularModels.spanIn R S) :
    x + y ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.add_mem _ hx hy

theorem zero_mem_spanIn (R : Subalgebra k K) (S : Set K) : (0 : K) ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.zero_mem _

theorem spanIn_subset_of_add_mul_mem {R : Subalgebra k K} {S X : Set K} (hS : S ⊆ X) (h0 : (0 : K) ∈ X)
    (hadd : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X) (hmul : ∀ r ∈ R, ∀ x ∈ X, r * x ∈ X) : Desingularization.LogRegularModels.spanIn R S ⊆ X := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x hx y hy
  | smul r x _ hx => exact hmul r r.2 x hx

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn; rw [Submodule.span_eq]

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.span_mono h

theorem spanIn_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  spanIn_subset_of_add_mul_mem h (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy) (fun _ hr _ hx => mul_mem_spanIn hr hx)

theorem spanIn_mono_subalgebra {R R' : Subalgebra k K} (hR : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S :=
  spanIn_subset_of_add_mul_mem (fun _ h => mem_spanIn_of_mem R' h) (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
    (fun _ hr _ hx => mul_mem_spanIn (hR hr) hx)

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R :=
  spanIn_subset_of_add_mul_mem h R.zero_mem (fun _ hx _ hy => R.add_mem hx hy) (fun _ hr _ hx => R.mul_mem hr hx)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ h ∈ R, x = h * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem add_mem_rad {R : Subalgebra k K} {T : Set K} {f g : K} (hf : f ∈ Desingularization.LogRegularModels.radical R T) (hg : g ∈ Desingularization.LogRegularModels.radical R T) :
    f + g ∈ Desingularization.LogRegularModels.radical R T := by
  obtain ⟨hfR, n, hn⟩ := hf
  obtain ⟨hgR, m, hm⟩ := hg
  refine ⟨R.add_mem hfR hgR, n + m, ?_⟩
  rw [add_pow]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have hc : ((Nat.choose (n + m) i : ℕ) : K) ∈ R := R.natCast_mem _
  by_cases hin : n ≤ i
  · have : f ^ i * g ^ (n + m - i) * ((n + m).choose i : K) = (f ^ (i - n) * g ^ (n + m - i) * ((n + m).choose i : K)) * f ^ n := by
      rw [show f ^ i = f ^ (i - n) * f ^ n by rw [← pow_add, Nat.sub_add_cancel hin]]; ring
    rw [this]
    exact mul_mem_spanIn (R.mul_mem (R.mul_mem (R.pow_mem hfR _) (R.pow_mem hgR _)) hc) hn
  · have hle : m ≤ n + m - i := by omega
    have : f ^ i * g ^ (n + m - i) * ((n + m).choose i : K) = (f ^ i * g ^ (n + m - i - m) * ((n + m).choose i : K)) * g ^ m := by
      rw [show g ^ (n + m - i) = g ^ (n + m - i - m) * g ^ m by rw [← pow_add, Nat.sub_add_cancel hle]]; ring
    rw [this]
    exact mul_mem_spanIn (R.mul_mem (R.mul_mem (R.pow_mem hfR _) (R.pow_mem hgR _)) hc) hm

theorem mul_mem_rad {R : Subalgebra k K} {T : Set K} {r f : K} (hr : r ∈ R) (hf : f ∈ Desingularization.LogRegularModels.radical R T) : r * f ∈ Desingularization.LogRegularModels.radical R T := by
  obtain ⟨hfR, n, hn⟩ := hf
  exact ⟨R.mul_mem hr hfR, n, by rw [mul_pow]; exact mul_mem_spanIn (R.pow_mem hr _) hn⟩

theorem spanIn_subset_rad {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.radical R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R T :=
  spanIn_subset_of_add_mul_mem h ⟨R.zero_mem, 1, by simpa using zero_mem_spanIn R T⟩ (fun _ hx _ hy => add_mem_rad hx hy)
    (fun _ hr _ hx => mul_mem_rad hr hx)

theorem subset_rad {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : S ⊆ Desingularization.LogRegularModels.radical R S :=
  fun x hx => ⟨h hx, 1, by simpa using mem_spanIn_of_mem R hx⟩

theorem spanIn_subset_rad_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R S :=
  spanIn_subset_rad (subset_rad h)

theorem rad_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  unfold Desingularization.LogRegularModels.radical; rw [spanIn_spanIn]

theorem rad_mono_subalgebra {R R' : Subalgebra k K} (hR : R ≤ R') (S : Set K) : Desingularization.LogRegularModels.radical R S ⊆ Desingularization.LogRegularModels.radical R' S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hR hf, n, spanIn_mono_subalgebra hR S hn⟩

theorem rad_singleton_mul_subset {R : Subalgebra k K} {a b : K} (hb : b ∈ R) : Desingularization.LogRegularModels.radical R {a * b} ⊆ Desingularization.LogRegularModels.radical R {a} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨h, hh, he⟩ := mem_spanIn_singleton_iff.mp hn
  exact ⟨hf, n, mem_spanIn_singleton_iff.mpr ⟨h * b, R.mul_mem hh hb, by rw [he]; ring⟩⟩

theorem rad_singleton_one {R : Subalgebra k K} : Desingularization.LogRegularModels.radical R {1} = R := by
  ext f; constructor
  · exact fun h => h.1
  · intro hf; exact ⟨hf, 1, mem_spanIn_singleton_iff.mpr ⟨f, hf, by ring⟩⟩

def idealOfSpan (R : Subalgebra k K) (S : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R S)

theorem mem_idealOfSpan_iff {R : Subalgebra k K} {S : Set K} {x : R} : x ∈ idealOfSpan R S ↔ (x : K) ∈ Desingularization.LogRegularModels.spanIn R S := Iff.rfl

theorem mem_rad_iff_mem_radical {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ R) :
    f ∈ Desingularization.LogRegularModels.radical R S ↔ (⟨f, hf⟩ : R) ∈ (idealOfSpan R S).radical := by
  constructor
  · rintro ⟨_, n, hn⟩; exact ⟨n, by rw [mem_idealOfSpan_iff]; simpa using hn⟩
  · rintro ⟨n, hn⟩; rw [mem_idealOfSpan_iff] at hn; exact ⟨hf, n, by simpa using hn⟩
end

end Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition
