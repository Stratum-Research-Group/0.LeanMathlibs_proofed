import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem smul_eq_coe_mul {R : Subalgebra k K} (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      have := Submodule.smul_mem _ (⟨r.1, h r.2⟩ : S) hx
      simpa [smul_eq_coe_mul] using this
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_spanIn_of_mem {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ Desingularization.LogRegularModels.spanIn R T :=
  Submodule.subset_span hx

theorem spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : Desingularization.LogRegularModels.spanIn R T ⊆ Desingularization.LogRegularModels.spanIn R T' :=
  Submodule.span_mono h

theorem spanIn_subset {R : Subalgebra k K} {T : Set K} {S : Submodule R K} (h : T ⊆ S) : Desingularization.LogRegularModels.spanIn R T ⊆ S :=
  Submodule.span_le.2 h

theorem mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ Desingularization.LogRegularModels.spanIn R T) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R T := by
  have := Submodule.smul_mem (Submodule.span R T) (⟨r, hr⟩ : R) hx
  exact (by simpa [smul_eq_coe_mul] using this : r * x ∈ Submodule.span R T)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_mul_spanIn (R : Subalgebra k K) (S T : Set K) :
    Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ Desingularization.LogRegularModels.spanIn R S, ∃ b ∈ Desingularization.LogRegularModels.spanIn R T, f = a * b} = Desingularization.LogRegularModels.spanIn R (S * T) := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [← Submodule.span_mul_span, Submodule.mul_eq_span_mul_set]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem principalIdeal_pow (T : K) (M : ℕ) : principalIdeal (T ^ M) = powIdeal (principalIdeal T : Desingularization.LogRegularModels.IdealSheaf k K) M := by
  funext R
  unfold principalIdeal powIdeal Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S ∪ Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn R (S ∪ T) := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem setOf_exists_mul_eq_mul (S T : Set K) : {f | ∃ a ∈ S, ∃ b ∈ T, f = a * b} = S * T := by
  ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

section
variable {i : K →ₐ[k] K'}

theorem apply_mem_map_iff {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← (RingHom.injective i.toRingHom) h]
  · intro h; exact ⟨x, h, rfl⟩

theorem isUnitIn_map_iff {R : Subalgebra k K} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [← map_inv₀, apply_mem_map_iff, apply_mem_map_iff, Ne, Ne, map_eq_zero_iff i (RingHom.injective i.toRingHom)]

theorem isUnitIn_comap_iff {z : Subalgebra k K'} {x : K} : Desingularization.LogRegularModels.IsUnitIn (z.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn z (i x) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, Ne, Ne,
    map_eq_zero_iff i (RingHom.injective i.toRingHom)]

theorem dominates_comap_of_dominates_map {z : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates z (R.map i)) :
    Desingularization.LogRegularModels.Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 ((apply_mem_map_iff (i := i)).2 hx), fun x hx => ⟨h.1 ((apply_mem_map_iff (i := i)).2 hx.1), ?_⟩⟩
  rw [isUnitIn_comap_iff]
  have : i x ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := ⟨(apply_mem_map_iff (i := i)).2 hx.1, by rw [isUnitIn_map_iff]; exact hx.2⟩
  exact (h.2 this).2

theorem isLocalSubalgebra_comap {z : Subalgebra k K'} (hz : BirationalAlgebra.IsLocalSubalgebra z) : BirationalAlgebra.IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact hz (i x) hx

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R S) (h2 : Desingularization.LogRegularModels.Dominates S T) : Desingularization.LogRegularModels.Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_map_of_mem (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R R₀ : Subalgebra k K} {z : Subalgebra k K'}
    (hR : R ∈ X) (hR₀ : R₀ ∈ X) (hz : BirationalAlgebra.IsLocalSubalgebra z) (h : Desingularization.LogRegularModels.Dominates z (R.map i)) (h₀ : Desingularization.LogRegularModels.Dominates z (R₀.map i)) :
    R = R₀ :=
  hV.dom_eq hX hR hR₀ (isLocalSubalgebra_comap hz) (dominates_comap_of_dominates_map h) (dominates_comap_of_dominates_map h₀)

theorem pullAlong_apply_eq_spanIn_image (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R₀ : Subalgebra k K} {z : Subalgebra k K'}
    (hR₀ : R₀ ∈ X) (hz : BirationalAlgebra.IsLocalSubalgebra z) (h₀ : Desingularization.LogRegularModels.Dominates z (R₀.map i)) (g : Desingularization.LogRegularModels.IdealSheaf k K) :
    pullAlong i X g z = Desingularization.LogRegularModels.spanIn z (i '' g R₀) := by
  unfold pullAlong
  congr 1
  ext h
  constructor
  · rintro ⟨R, hR, hd, f, hf, rfl⟩
    rw [eq_of_dominates_map_of_mem hV hX hR hR₀ hz hd h₀] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, hR₀, h₀, f, hf, rfl⟩
end

theorem isLocalSubalgebra_of_mem_of_isNormalVariety (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup W J) :
    BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨-, -, -, -, -, A, -, hRA, -⟩ := hR
  exact (hB.spec_iff.1 hRA).1

theorem isOpenSubspace_self (hV : BirationalAlgebra.NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨le_rfl, fun _ hR => hV.pt hX hR⟩

theorem exists_ne_zero_mem_of_isCoherentIdeal (hV : BirationalAlgebra.NormalVarietyProperties k) (hI : BirationalAlgebra.CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {J : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hf, hf0⟩, hJR⟩ := hI.at_pt (isOpenSubspace_self hV hX) hJ hR
  exact ⟨f, by rw [hJR]; exact mem_spanIn_of_mem hf, hf0⟩

def IsDeterminedBelow (W : Desingularization.LogRegularModels.Model k K) (X : Desingularization.LogRegularModels.IdealSheaf k K) (z : Subalgebra k K) : Prop :=
  ∀ R' ∈ W, Desingularization.LogRegularModels.Dominates z R' → X z = Desingularization.LogRegularModels.spanIn z (X R')

theorem pullback_apply_eq_of_isDeterminedBelow (hI : BirationalAlgebra.CoherentIdealProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {X : Desingularization.LogRegularModels.IdealSheaf k K} {z R' : Subalgebra k K}
    (hR' : R' ∈ W) (hz : BirationalAlgebra.IsLocalSubalgebra z) (hd : Desingularization.LogRegularModels.Dominates z R') (h : IsDeterminedBelow W X z) : Desingularization.LogRegularModels.pullback W X z = X z := by
  rw [hI.pull_at hW hR' hz hd, h R' hR' hd]

theorem isDeterminedBelow_principalIdeal (W : Desingularization.LogRegularModels.Model k K) (t : K) (z : Subalgebra k K) : IsDeterminedBelow W (principalIdeal t) z := by
  intro R' _ hd
  unfold principalIdeal
  rw [spanIn_spanIn_of_le hd.1]

theorem isDeterminedBelow_mulIdeal {W : Desingularization.LogRegularModels.Model k K} {X Y : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} (hX : IsDeterminedBelow W X z) (hY : IsDeterminedBelow W Y z) :
    IsDeterminedBelow W (mulIdeal X Y) z := by
  intro R' hR' hd
  unfold mulIdeal
  rw [hX R' hR' hd, hY R' hR' hd, spanIn_mul_spanIn, spanIn_spanIn_of_le hd.1, setOf_exists_mul_eq_mul]

theorem isDeterminedBelow_addIdeal {W : Desingularization.LogRegularModels.Model k K} {X Y : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} (hX : IsDeterminedBelow W X z) (hY : IsDeterminedBelow W Y z) :
    IsDeterminedBelow W (addIdeal X Y) z := by
  intro R' hR' hd
  unfold addIdeal
  rw [hX R' hR' hd, hY R' hR' hd, spanIn_union_spanIn, spanIn_spanIn_of_le hd.1]

theorem isDeterminedBelow_pullAlong (hV : BirationalAlgebra.NormalVarietyProperties k) {i : K →ₐ[k] K'} {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X)
    {W : Desingularization.LogRegularModels.Model k K'} (hWX : ∀ R' ∈ W, ∃ R₀ ∈ X, Desingularization.LogRegularModels.Dominates R' (R₀.map i)) (hWl : ∀ R' ∈ W, BirationalAlgebra.IsLocalSubalgebra R')
    {z : Subalgebra k K'} (hz : BirationalAlgebra.IsLocalSubalgebra z) (g : Desingularization.LogRegularModels.IdealSheaf k K) : IsDeterminedBelow W (pullAlong i X g) z := by
  intro R' hR' hd
  obtain ⟨R₀, hR₀, h₀⟩ := hWX R' hR'
  rw [pullAlong_apply_eq_spanIn_image hV hX hR₀ hz (dominates_trans hd h₀), pullAlong_apply_eq_spanIn_image hV hX hR₀ (hWl R' hR') h₀, spanIn_spanIn_of_le hd.1]

theorem spanIn_singleton_eq_of_isUnitIn_div {z : Subalgebra k K} {f G : K} (h : Desingularization.LogRegularModels.IsUnitIn z (G / f)) : Desingularization.LogRegularModels.spanIn z {f} = Desingularization.LogRegularModels.spanIn z {G} := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : f ≠ 0 := by rintro rfl; simp at h2
  ext x
  rw [mem_spanIn_singleton_iff, mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * (G / f)⁻¹, z.mul_mem hr h3, ?_⟩
    have hG : G ≠ 0 := by rintro rfl; simp at h2
    field_simp
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * (G / f), z.mul_mem hr h1, ?_⟩
    field_simp

theorem isUnitIn_div_of_spanIn_singleton_eq {z : Subalgebra k K} {f G : K} (hf : f ≠ 0) (hG : G ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn z {f} = Desingularization.LogRegularModels.spanIn z {G}) : Desingularization.LogRegularModels.IsUnitIn z (G / f) := by
  have h1 : G ∈ Desingularization.LogRegularModels.spanIn z {f} := by rw [h]; exact mem_spanIn_of_mem rfl
  have h2 : f ∈ Desingularization.LogRegularModels.spanIn z {G} := by rw [← h]; exact mem_spanIn_of_mem rfl
  obtain ⟨r, hr, hGr⟩ := mem_spanIn_singleton_iff.1 h1
  obtain ⟨r', hr', hfr⟩ := mem_spanIn_singleton_iff.1 h2
  refine ⟨by rw [hGr]; field_simp; exact hr, div_ne_zero hG hf, ?_⟩
  rw [inv_div, hfr]; field_simp; exact hr'

theorem spanIn_image_spanIn {i : K →ₐ[k] K'} {R₀ : Subalgebra k K} {z : Subalgebra k K'} (h : R₀.map i ≤ z)
    (S : Set K) : Desingularization.LogRegularModels.spanIn z (i '' Desingularization.LogRegularModels.spanIn R₀ S) = Desingularization.LogRegularModels.spanIn z (i '' S) := by
  apply subset_antisymm
  · apply spanIn_subset
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact mem_spanIn_of_mem ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_coe_mul, map_mul]
      exact mul_mem_spanIn (h ((apply_mem_map_iff (i := i)).2 r.2)) hx
  · exact spanIn_mono (Set.image_mono (fun x hx => mem_spanIn_of_mem hx))

theorem pullAlong_mulIdeal (hV : BirationalAlgebra.NormalVarietyProperties k) {i : K →ₐ[k] K'} {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R₀ : Subalgebra k K}
    {z : Subalgebra k K'} (hR₀ : R₀ ∈ X) (hz : BirationalAlgebra.IsLocalSubalgebra z) (h₀ : Desingularization.LogRegularModels.Dominates z (R₀.map i)) (a b : Desingularization.LogRegularModels.IdealSheaf k K) :
    pullAlong i X (mulIdeal a b) z = mulIdeal (pullAlong i X a) (pullAlong i X b) z := by
  rw [pullAlong_apply_eq_spanIn_image hV hX hR₀ hz h₀]
  unfold mulIdeal
  rw [pullAlong_apply_eq_spanIn_image hV hX hR₀ hz h₀, pullAlong_apply_eq_spanIn_image hV hX hR₀ hz h₀, spanIn_mul_spanIn, spanIn_image_spanIn h₀.1,
    setOf_exists_mul_eq_mul, Set.image_mul]

end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
