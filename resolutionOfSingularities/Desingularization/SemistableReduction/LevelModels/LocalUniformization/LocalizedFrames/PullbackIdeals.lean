import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CenterInBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem principalIdeal_pow (f : K) (n : ℕ) : principalIdeal (vk := vk) (f ^ n) = idealPow (principalIdeal f) n := by
  funext R
  simp only [principalIdeal, idealPow, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, Submodule.span_eq]
  rw [span_pow, Set.singleton_pow]

theorem idealAdd_comm (I J : IdealSheaf vk K) : idealAdd I J = idealAdd J I := by
  funext R; simp only [idealAdd, Set.union_comm]

theorem mem_span_singleton_iff {R : Subalgebra vk.integer K} {f g : K} : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} ↔ ∃ r ∈ R, g = r * f := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [SetLike.mem_coe, mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_span_singleton_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {f g : K} (hg : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f}) :
    g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {f} := by
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hg; exact mem_span_singleton_iff.2 ⟨r, h hr, rfl⟩

theorem pullback_principalIdeal {W : ModelSpace vk K} {S R₀ : Subalgebra vk.integer K} (h0 : R₀ ∈ W) (hd : Dominates S R₀) (f : K) :
    pullback W (principalIdeal f) S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {f} := by
  unfold pullback
  apply congrArg (fun s : Submodule S K => (s : Set K))
  apply le_antisymm
  · rw [span_le]; rintro g ⟨R, -, hd', hg⟩
    exact mem_span_singleton_of_le hd'.1 hg
  · rw [span_le, Set.singleton_subset_iff]
    exact subset_span ⟨R₀, h0, hd, mem_span_singleton_iff.2 ⟨1, one_mem _, (one_mul f).symm⟩⟩

theorem dominates_antisymm {R S : Subalgebra vk.integer K} (h1 : Dominates R S) (h2 : Dominates S R) : R = S :=
  le_antisymm h2.1 h1.1

section
variable (i : K →ₐ[k] K')

theorem isUnitIn_comap_iff {S : Subalgebra vk.integer K'} {f : K} : IsUnitIn (S.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn S (i f) := by
  simp only [IsUnitIn, Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, ne_eq, map_eq_zero]

theorem hasCenter_comap {u : SeminormPoint vk K'} {w : SeminormPoint vk K} {S : Subalgebra vk.integer K'} (hu : u.HasCenter S) (hr : IsRestriction i u w) :
    w.HasCenter (S.comap (i.restrictScalars vk.integer)) := by
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hu.1 hx
  · rw [hr.2, isUnitIn_comap_iff]; exact hu.2 _ hf

theorem isLocalSubalgebra_comap {S : Subalgebra vk.integer K'} (h : CommutativeAlgebra.IsLocalSubalgebra S) : CommutativeAlgebra.IsLocalSubalgebra (S.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases h _ hx with a | a
  · exact Or.inl ((isUnitIn_comap_iff i).2 a)
  · exact Or.inr ((isUnitIn_comap_iff i).2 (by simpa using a))

theorem dominates_comap_of_dominates_map {S : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates S (R.map (i.restrictScalars vk.integer))) : Dominates (S.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun x ⟨hx, hn⟩ => ⟨h.1 ⟨x, hx, rfl⟩, fun hu => ?_⟩⟩
  have hm : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := by
    refine ⟨⟨x, hx, rfl⟩, fun hu' => hn ⟨hx, ?_, ?_⟩⟩
    · exact fun e => hu'.2.1 (by simp [e])
    · obtain ⟨y, hy, e⟩ := hu'.2.2
      rw [← map_inv₀] at e
      rwa [← i.injective e]
  exact (h.2 hm).2 ((isUnitIn_comap_iff i).1 hu)

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices

namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates T S) (h2 : Dominates S R) : Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (A : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R A) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S A :=
  congrArg (fun s : Submodule S K => (s : Set K)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_span_of_le h A)

theorem pullbackIdeal_apply_of_dominates (hV : CommutativeAlgebra.VarietyProperties vk) (i : K →ₐ[k] K') {V : ModelSpace vk K} (hVv : IsSeparatedVariety V) (J : IdealSheaf vk K) {R : Subalgebra vk.integer K}
    (hR : R ∈ V) {S : Subalgebra vk.integer K'} (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hd : Dominates S (R.map (i.restrictScalars vk.integer))) :
    pullbackIdeal i V J S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g; constructor
  · rintro ⟨R₁, h1, hd1, f, hf, rfl⟩
    obtain rfl := hV.dom_eq hVv hR h1 (isLocalSubalgebra_comap i hS) (dominates_comap_of_dominates_map i hd) (dominates_comap_of_dominates_map i hd1)
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨R, hR, hd, f, hf, rfl⟩

theorem isLocalSubalgebra_of_mem (L : AlgebraicLemmas vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R} (hR : R ∈ W) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, h, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 h).1

theorem pullback_eq_span_pullback_of_dominates (L : AlgebraicLemmas vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R₀ R' S : Subalgebra vk.integer K} (h0 : R₀ ∈ W)
    (hR' : CommutativeAlgebra.IsLocalSubalgebra R') (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hd : Dominates R' R₀) (hd' : Dominates S R') (J : IdealSheaf vk K) :
    pullback W J S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (pullback W J R') := by
  rw [L.idls.pull_at hW h0 hS (dominates_trans hd' hd), L.idls.pull_at hW h0 hR' hd, span_span_of_le hd'.1]

theorem pullback_pullbackIdeal_of_isCube (L : AlgebraicLemmas vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) {S R₀ : Subalgebra vk.integer B.K} (h0 : R₀ ∈ B.variety) (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hd : Dominates S R₀)
    (J : IdealSheaf vk A.K) : pullback B.variety (pullbackIdeal i A.variety J) S = pullbackIdeal i A.variety J S ∧
      ∃ R ∈ A.variety, Dominates S (R.map (i.restrictScalars vk.integer)) ∧ pullbackIdeal i A.variety J S = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (i '' J R) := by
  have h0' := h0
  rw [LocalizedFrame.variety, hc.X_eq] at h0'
  obtain ⟨R, hR, hdR, -⟩ := h0'
  have hl0 := isLocalSubalgebra_of_mem L B.F.var h0
  have e1 := pullbackIdeal_apply_of_dominates L.var i A.F.var J hR hS (dominates_trans hd hdR)
  refine ⟨?_, R, hR, dominates_trans hd hdR, e1⟩
  rw [L.idls.pull_at B.F.var h0 hS hd, pullbackIdeal_apply_of_dominates L.var i A.F.var J hR hl0 hdR, span_span_of_le hd.1, e1]

theorem mul_mem_span_image {O : Subalgebra vk.integer K} {I : Set K} {x : K} (c : K) (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O I) :
    c * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O ((fun y => c * y) '' I) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  rw [SetLike.mem_coe] at *
  induction hx using span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ a b => rw [mul_add]; exact add_mem a b
  | smul r y _ a => rw [mul_smul_comm]; exact smul_mem _ r a

theorem span_eq_of_integralClosureIdeal_eq_span (L : AlgebraicLemmas vk) {S : Subalgebra vk.integer K} (hN : CommutativeAlgebra.IsNormal S) {I : Set K} {h : K}
    (hI : integralClosureIdeal S I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {h}) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {h} := by
  have hIh : I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {h} := fun x hx => hI ▸ L.icl.span.2.2.1 (subset_span hx)
  have hle : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S I ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {h} := by
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; intro x hx; rw [SetLike.mem_coe] at *
    exact (span_le.2 hIh) hx
  by_cases h0 : h = 0
  · subst h0
    refine Set.Subset.antisymm hle ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := mem_span_singleton_iff.1 hx
    simp only [mul_zero]; exact zero_mem (Submodule.span S I)
  refine Set.Subset.antisymm hle ?_
  have hhI : h ∈ integralClosureIdeal S I := hI ▸ mem_span_singleton_iff.2 ⟨1, one_mem _, (one_mul h).symm⟩
  set I' := (fun y => h⁻¹ * y) '' I
  have hI'S : I' ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 (hIh hy)
    show h⁻¹ * (r * h) ∈ S
    rwa [mul_comm r, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  have h1 : (1 : K) ∈ integralClosureIdeal S I' := by
    rw [L.icl.val]
    intro O hO hSO
    have := mul_mem_span_image h⁻¹ ((L.icl.val.1 hhI) O hO hSO)
    rwa [inv_mul_cancel₀ h0] at this
  obtain ⟨-, n, hn⟩ := L.icl.sub hN hI'S h1
  rw [one_pow] at hn
  have := mul_mem_span_image h hn
  rw [mul_one, Set.image_image] at this
  simp only [mul_inv_cancel_left₀ h0, Set.image_id'] at this
  intro x hx
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hx
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *; rw [SetLike.mem_coe] at *
  exact smul_mem _ ⟨r, hr⟩ this
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
