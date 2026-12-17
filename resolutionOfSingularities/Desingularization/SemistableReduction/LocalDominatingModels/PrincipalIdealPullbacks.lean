import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.Patching.NormalizedBlowupCenter
namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem principalIdeal_pow (f : K) (n : ℕ) : principalIdeal (k := k) (f ^ n) = powIdeal (principalIdeal f) n := by
  funext R
  simp only [principalIdeal, powIdeal, Desingularization.LogRegularModels.spanIn, span_coe_eq_restrictScalars, restrictScalars_self]
  rw [span_pow, Set.singleton_pow]

theorem addIdeal_comm (I J : Desingularization.LogRegularModels.IdealSheaf k K) : addIdeal I J = addIdeal J I := by
  funext R
  simp only [addIdeal, Set.union_comm]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {f g : K} : g ∈ Desingularization.LogRegularModels.spanIn R {f} ↔ ∃ r ∈ R, g = r * f := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_spanIn_singleton_of_le {R S : Subalgebra k K} (h : R ≤ S) {f g : K} (hg : g ∈ Desingularization.LogRegularModels.spanIn R {f}) :
    g ∈ Desingularization.LogRegularModels.spanIn S {f} := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hg
  exact mem_spanIn_singleton_iff.2 ⟨r, h hr, rfl⟩

theorem pullback_principalIdeal {W : Desingularization.LogRegularModels.Model k K} {S R₀ : Subalgebra k K} (h0 : R₀ ∈ W) (hd : Desingularization.LogRegularModels.Dominates S R₀) (f : K) :
    Desingularization.LogRegularModels.pullback W (principalIdeal f) S = Desingularization.LogRegularModels.spanIn S {f} := by
  unfold Desingularization.LogRegularModels.pullback
  apply congrArg (fun s : Submodule S K => (s : Set K))
  apply le_antisymm
  · rw [span_le]
    rintro g ⟨R, -, hd', hg⟩
    exact mem_spanIn_singleton_of_le hd'.1 hg
  · rw [span_le, Set.singleton_subset_iff]
    exact subset_span ⟨R₀, h0, hd, mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul f).symm⟩⟩

theorem dominates_antisymm {R S : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R S) (h2 : Desingularization.LogRegularModels.Dominates S R) : R = S :=
  le_antisymm h2.1 h1.1

section
variable (i : K →ₐ[k] K')

theorem comap_iff_apply {S : Subalgebra k K'} {f : K} : Desingularization.LogRegularModels.IsUnitIn (S.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn S (i f) := by
  simp only [Desingularization.LogRegularModels.IsUnitIn, Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem hasCenter_comap {u : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} {S : Subalgebra k K'} (hu : u.HasCenter S) (hr : IsRestriction i u w) :
    w.HasCenter (S.comap i) := by
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · rw [hr.1]
    exact hu.1 hx
  · rw [hr.2, comap_iff_apply]
    exact hu.2 _ hf

theorem isLocalSubalgebra_comap {S : Subalgebra k K'} (h : BirationalAlgebra.IsLocalSubalgebra S) : BirationalAlgebra.IsLocalSubalgebra (S.comap i) := by
  intro x hx
  rcases h _ hx with a | a
  · exact Or.inl ((comap_iff_apply i).2 a)
  · exact Or.inr ((comap_iff_apply i).2 (by simpa using a))

theorem dominates_comap {S : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates S (R.map i)) : Desingularization.LogRegularModels.Dominates (S.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x ⟨hx, hn⟩ => ⟨h.1 ⟨x, hx, rfl⟩, fun hu => ?_⟩⟩
  have hm : i x ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := by
    refine ⟨⟨x, hx, rfl⟩, fun hu' => hn ⟨hx, ?_, ?_⟩⟩
    · exact fun e => hu'.2.1 (by simp [e])
    · obtain ⟨y, hy, e⟩ := hu'.2.2
      rw [← map_inv₀] at e
      rwa [← i.injective e]
  exact (h.2 hm).2 ((comap_iff_apply i).1 hu)

end
end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices

namespace Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates T S) (h2 : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R A) = Desingularization.LogRegularModels.spanIn S A :=
  congrArg (fun s : Submodule S K => (s : Set K)) (span_coe_span_of_le h A)

theorem pullAlong_apply_of_dominates (hV : BirationalAlgebra.NormalVarietyProperties k) (i : K →ₐ[k] K') {V : Desingularization.LogRegularModels.Model k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (J : Desingularization.LogRegularModels.IdealSheaf k K) {R : Subalgebra k K}
    (hR : R ∈ V) {S : Subalgebra k K'} (hS : BirationalAlgebra.IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S (R.map i)) :
    pullAlong i V J S = Desingularization.LogRegularModels.spanIn S (i '' J R) := by
  unfold pullAlong
  congr 1
  ext g
  constructor
  · rintro ⟨R₁, h1, hd1, f, hf, rfl⟩
    obtain rfl := hV.dom_eq hVv hR h1 (isLocalSubalgebra_comap i hS) (dominates_comap i hd) (dominates_comap i hd1)
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, hd, f, hf, rfl⟩

theorem isLocalSubalgebra_of_mem (L : LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, h, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 h).1

theorem pullback_eq_spanIn_of_dominates (L : LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R₀ R' S : Subalgebra k K} (h0 : R₀ ∈ W)
    (hR' : BirationalAlgebra.IsLocalSubalgebra R') (hS : BirationalAlgebra.IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates R' R₀) (hd' : Desingularization.LogRegularModels.Dominates S R') (J : Desingularization.LogRegularModels.IdealSheaf k K) :
    Desingularization.LogRegularModels.pullback W J S = Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback W J R') := by
  rw [L.idls.pull_at hW h0 hS (dominates_trans hd' hd), L.idls.pull_at hW h0 hR' hd, spanIn_spanIn_of_le hd'.1]

theorem pullback_pullAlong (L : LocalAlgebraInputs k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {S R₀ : Subalgebra k B.K} (h0 : R₀ ∈ B.space) (hS : BirationalAlgebra.IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R₀)
    (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) S = pullAlong i A.space J S ∧
      ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates S (R.map i) ∧ pullAlong i A.space J S = Desingularization.LogRegularModels.spanIn S (i '' J R) := by
  have h0' := h0
  rw [LocalizedFrame.space, hc.X_eq] at h0'
  obtain ⟨R, hR, hdR, -⟩ := h0'
  have hl0 := isLocalSubalgebra_of_mem L B.F.var h0
  have e1 := pullAlong_apply_of_dominates L.var i A.F.var J hR hS (dominates_trans hd hdR)
  refine ⟨?_, R, hR, dominates_trans hd hdR, e1⟩
  rw [L.idls.pull_at B.F.var h0 hS hd, pullAlong_apply_of_dominates L.var i A.F.var J hR hl0 hdR, spanIn_spanIn_of_le hd.1, e1]

theorem mul_mem_spanIn_image {O : Subalgebra k K} {I : Set K} {x : K} (c : K) (hx : x ∈ Desingularization.LogRegularModels.spanIn O I) :
    c * x ∈ Desingularization.LogRegularModels.spanIn O ((fun y => c * y) '' I) := by
  unfold Desingularization.LogRegularModels.spanIn at *
  rw [SetLike.mem_coe] at *
  induction hx using span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ a b =>
    rw [mul_add]
    exact add_mem a b
  | smul r y _ a =>
    rw [mul_smul_comm]
    exact smul_mem _ r a

theorem spanIn_eq_singleton_of_integralClosureIdeal_eq (L : LocalAlgebraInputs k) {S : Subalgebra k K} (hN : BirationalAlgebra.IsNormal S) {I : Set K} {h : K}
    (hI : Desingularization.LogRegularModels.integralClosureIdeal S I = Desingularization.LogRegularModels.spanIn S {h}) : Desingularization.LogRegularModels.spanIn S I = Desingularization.LogRegularModels.spanIn S {h} := by
  have hIh : I ⊆ Desingularization.LogRegularModels.spanIn S {h} := fun x hx => hI ▸ L.icl.span.2.2.1 (subset_span hx)
  have hle : Desingularization.LogRegularModels.spanIn S I ⊆ Desingularization.LogRegularModels.spanIn S {h} := by
    unfold Desingularization.LogRegularModels.spanIn
    intro x hx
    rw [SetLike.mem_coe] at *
    exact (span_le.2 hIh) hx
  by_cases h0 : h = 0
  · subst h0
    refine Set.Subset.antisymm hle ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    simp only [mul_zero]
    exact zero_mem (span S I)
  refine Set.Subset.antisymm hle ?_
  have hhI : h ∈ Desingularization.LogRegularModels.integralClosureIdeal S I := hI ▸ mem_spanIn_singleton_iff.2 ⟨1, one_mem _, (one_mul h).symm⟩
  set I' := (fun y => h⁻¹ * y) '' I
  have hI'S : I' ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 (hIh hy)
    show h⁻¹ * (r * h) ∈ S
    rwa [mul_comm r, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal S I' := by
    rw [L.icl.val]
    intro O hO hSO
    have := mul_mem_spanIn_image h⁻¹ ((L.icl.val.1 hhI) O hO hSO)
    rwa [inv_mul_cancel₀ h0] at this
  obtain ⟨-, n, hn⟩ := L.icl.sub hN hI'S h1
  rw [one_pow] at hn
  have := mul_mem_spanIn_image h hn
  rw [mul_one, Set.image_image] at this
  simp only [mul_inv_cancel_left₀ h0, Set.image_id'] at this
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
  unfold Desingularization.LogRegularModels.spanIn at *
  rw [SetLike.mem_coe] at *
  exact smul_mem _ ⟨r, hr⟩ this

end Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
