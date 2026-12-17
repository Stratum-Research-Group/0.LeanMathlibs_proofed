import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem smul_eq_coe_mul {R : Subalgebra k K} (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn S (spanIn R T) = spanIn S T := by
  unfold spanIn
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

theorem mem_spanIn_of_mem {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ spanIn R T :=
  Submodule.subset_span hx

theorem spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : spanIn R T ⊆ spanIn R T' :=
  Submodule.span_mono h

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} {S : Submodule R K} (h : T ⊆ S) : spanIn R T ⊆ S :=
  Submodule.span_le.2 h

theorem mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R T) :
    r * x ∈ spanIn R T := by
  have := Submodule.smul_mem (Submodule.span R T) (⟨r, hr⟩ : R) hx
  exact (by simpa [smul_eq_coe_mul] using this : r * x ∈ Submodule.span R T)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_mul_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R {f | ∃ a ∈ spanIn R S, ∃ b ∈ spanIn R T, f = a * b} = spanIn R (S * T) := by
  unfold spanIn
  rw [← Submodule.span_mul_span, Submodule.mul_eq_span_mul_set]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem principalIdeal_pow (T : K) (M : ℕ) : principalIdeal (T ^ M) = powIdeal (principalIdeal T : IdealSheaf k K) M := by
  funext R
  unfold principalIdeal powIdeal spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R (spanIn R S ∪ spanIn R T) = spanIn R (S ∪ T) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem setOf_exists_mul_eq_mul (S T : Set K) : {f | ∃ a ∈ S, ∃ b ∈ T, f = a * b} = S * T := by
  ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

section
variable {i : K →ₐ[k] K'}

theorem map_mem_map_iff {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← (RingHom.injective i.toRingHom) h]
  · intro h; exact ⟨x, h, rfl⟩

theorem isUnitIn_map_iff {R : Subalgebra k K} {x : K} : IsUnitIn (R.map i) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [← map_inv₀, map_mem_map_iff, map_mem_map_iff, Ne, Ne, map_eq_zero_iff i (RingHom.injective i.toRingHom)]

theorem isUnitIn_comap_iff {z : Subalgebra k K'} {x : K} : IsUnitIn (z.comap i) x ↔ IsUnitIn z (i x) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, Ne, Ne,
    map_eq_zero_iff i (RingHom.injective i.toRingHom)]

theorem dominates_comap_of_dominates_map {z : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates z (R.map i)) :
    Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 ((map_mem_map_iff (i := i)).2 hx), fun x hx => ⟨h.1 ((map_mem_map_iff (i := i)).2 hx.1), ?_⟩⟩
  rw [isUnitIn_comap_iff]
  have : i x ∈ nonUnitsIn (R.map i) := ⟨(map_mem_map_iff (i := i)).2 hx.1, by rw [isUnitIn_map_iff]; exact hx.2⟩
  exact (h.2 this).2

theorem isLocalSubalgebra_comap {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) : BirationalSubalgebras.IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact hz (i x) hx

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Dominates R S) (h2 : Dominates S T) : Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_map_of_mem (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R R₀ : Subalgebra k K} {z : Subalgebra k K'}
    (hR : R ∈ X) (hR₀ : R₀ ∈ X) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (h : Dominates z (R.map i)) (h₀ : Dominates z (R₀.map i)) :
    R = R₀ :=
  hV.dom_eq hX hR hR₀ (isLocalSubalgebra_comap hz) (dominates_comap_of_dominates_map h) (dominates_comap_of_dominates_map h₀)

theorem pullbackIdeal_apply_eq_spanIn_image (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀ : Subalgebra k K} {z : Subalgebra k K'}
    (hR₀ : R₀ ∈ X) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map i)) (g : IdealSheaf k K) :
    pullbackIdeal i X g z = spanIn z (i '' g R₀) := by
  unfold pullbackIdeal
  congr 1
  ext h
  constructor
  · rintro ⟨R, hR, hd, f, hf, rfl⟩
    rw [eq_of_dominates_map_of_mem hV hX hR hR₀ hz hd h₀] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, hR₀, h₀, f, hf, rfl⟩
end

theorem isLocalSubalgebra_of_mem_variety (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨-, -, -, -, -, A, -, hRA, -⟩ := hR
  exact (hB.spec_iff.1 hRA).1

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨le_rfl, fun _ hR => hV.pt hX hR⟩

theorem exists_ne_zero_mem_of_isCoherentIdeal (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hf, hf0⟩, hJR⟩ := hI.at_pt (isOpenIn_self hV hX) hJ hR
  exact ⟨f, by rw [hJR]; exact mem_spanIn_of_mem hf, hf0⟩

def IsDeterminedNear (W : BirationalSpace k K) (X : IdealSheaf k K) (z : Subalgebra k K) : Prop :=
  ∀ R' ∈ W, Dominates z R' → X z = spanIn z (X R')

theorem pullback_eq_of_isDeterminedNear (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {X : IdealSheaf k K} {z R' : Subalgebra k K}
    (hR' : R' ∈ W) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (hd : Dominates z R') (h : IsDeterminedNear W X z) : pullback W X z = X z := by
  rw [hI.pull_at hW hR' hz hd, h R' hR' hd]

theorem isDeterminedNear_principalIdeal (W : BirationalSpace k K) (t : K) (z : Subalgebra k K) : IsDeterminedNear W (principalIdeal t) z := by
  intro R' _ hd
  unfold principalIdeal
  rw [spanIn_spanIn_of_le hd.1]

theorem isDeterminedNear_mulIdeal {W : BirationalSpace k K} {X Y : IdealSheaf k K} {z : Subalgebra k K} (hX : IsDeterminedNear W X z) (hY : IsDeterminedNear W Y z) :
    IsDeterminedNear W (mulIdeal X Y) z := by
  intro R' hR' hd
  unfold mulIdeal
  rw [hX R' hR' hd, hY R' hR' hd, spanIn_mul_spanIn, spanIn_spanIn_of_le hd.1, setOf_exists_mul_eq_mul]

theorem isDeterminedNear_addIdeal {W : BirationalSpace k K} {X Y : IdealSheaf k K} {z : Subalgebra k K} (hX : IsDeterminedNear W X z) (hY : IsDeterminedNear W Y z) :
    IsDeterminedNear W (addIdeal X Y) z := by
  intro R' hR' hd
  unfold addIdeal
  rw [hX R' hR' hd, hY R' hR' hd, spanIn_union_spanIn, spanIn_spanIn_of_le hd.1]

theorem isDeterminedNear_pullbackIdeal (hV : BirationalSubalgebras.VarietyProperties k) {i : K →ₐ[k] K'} {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {W : BirationalSpace k K'} (hWX : ∀ R' ∈ W, ∃ R₀ ∈ X, Dominates R' (R₀.map i)) (hWl : ∀ R' ∈ W, BirationalSubalgebras.IsLocalSubalgebra R')
    {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) (g : IdealSheaf k K) : IsDeterminedNear W (pullbackIdeal i X g) z := by
  intro R' hR' hd
  obtain ⟨R₀, hR₀, h₀⟩ := hWX R' hR'
  rw [pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz (dominates_trans hd h₀), pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ (hWl R' hR') h₀, spanIn_spanIn_of_le hd.1]

theorem spanIn_singleton_eq_of_isUnitIn_div {z : Subalgebra k K} {f G : K} (h : IsUnitIn z (G / f)) : spanIn z {f} = spanIn z {G} := by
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

theorem isUnitIn_div_of_spanIn_eq {z : Subalgebra k K} {f G : K} (hf : f ≠ 0) (hG : G ≠ 0)
    (h : spanIn z {f} = spanIn z {G}) : IsUnitIn z (G / f) := by
  have h1 : G ∈ spanIn z {f} := by rw [h]; exact mem_spanIn_of_mem rfl
  have h2 : f ∈ spanIn z {G} := by rw [← h]; exact mem_spanIn_of_mem rfl
  obtain ⟨r, hr, hGr⟩ := mem_spanIn_singleton_iff.1 h1
  obtain ⟨r', hr', hfr⟩ := mem_spanIn_singleton_iff.1 h2
  refine ⟨by rw [hGr]; field_simp; exact hr, div_ne_zero hG hf, ?_⟩
  rw [inv_div, hfr]; field_simp; exact hr'

theorem spanIn_image_spanIn {i : K →ₐ[k] K'} {R₀ : Subalgebra k K} {z : Subalgebra k K'} (h : R₀.map i ≤ z)
    (S : Set K) : spanIn z (i '' spanIn R₀ S) = spanIn z (i '' S) := by
  apply subset_antisymm
  · apply spanIn_subset_of_subset
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact mem_spanIn_of_mem ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_coe_mul, map_mul]
      exact mul_mem_spanIn (h ((map_mem_map_iff (i := i)).2 r.2)) hx
  · exact spanIn_mono (Set.image_mono (fun x hx => mem_spanIn_of_mem hx))

theorem pullbackIdeal_mulIdeal (hV : BirationalSubalgebras.VarietyProperties k) {i : K →ₐ[k] K'} {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀ : Subalgebra k K}
    {z : Subalgebra k K'} (hR₀ : R₀ ∈ X) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map i)) (a b : IdealSheaf k K) :
    pullbackIdeal i X (mulIdeal a b) z = mulIdeal (pullbackIdeal i X a) (pullbackIdeal i X b) z := by
  rw [pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz h₀]
  unfold mulIdeal
  rw [pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz h₀, pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz h₀, spanIn_mul_spanIn, spanIn_image_spanIn h₀.1,
    setOf_exists_mul_eq_mul, Set.image_mul]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
