import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FamilyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem smul_eq_mul {R : Subalgebra vk.integer K} (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : span S (span R T) = span S T := by
  unfold span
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
      simpa [smul_eq_mul] using this
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_span_of_mem {R : Subalgebra vk.integer K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ span R T :=
  Submodule.subset_span hx

theorem span_mono {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ T') : span R T ⊆ span R T' :=
  Submodule.span_mono h

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {T : Set K} {S : Submodule R K} (h : T ⊆ S) : span R T ⊆ S :=
  Submodule.span_le.2 h

theorem mul_mem_span {R : Subalgebra vk.integer K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R T) :
    r * x ∈ span R T := by
  have := Submodule.smul_mem (Submodule.span R T) (⟨r, hr⟩ : R) hx
  exact (by simpa [smul_eq_mul] using this : r * x ∈ Submodule.span R T)

theorem mem_span_singleton {R : Subalgebra vk.integer K} {g x : K} : x ∈ span R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem span_setOf_mul_span_eq_span_mul (R : Subalgebra vk.integer K) (S T : Set K) :
    span R {f | ∃ a ∈ span R S, ∃ b ∈ span R T, f = a * b} = span R (S * T) := by
  unfold span
  rw [← Submodule.span_mul_span, Submodule.mul_eq_span_mul_set]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem principalIdeal_pow (T : K) (M : ℕ) : principalIdeal (T ^ M) = idealPow (principalIdeal T : IdealSheaf vk K) M := by
  funext R
  unfold principalIdeal idealPow span
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem span_union_span (R : Subalgebra vk.integer K) (S T : Set K) :
    span R (span R S ∪ span R T) = span R (S ∪ T) := by
  unfold span
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem setOf_exists_mul_eq_mul (S T : Set K) : {f | ∃ a ∈ S, ∃ b ∈ T, f = a * b} = S * T := by
  ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

section
variable {i : K →ₐ[k] K'}

theorem mem_map_iff {R : Subalgebra vk.integer K} {x : K} : i x ∈ R.map (i.restrictScalars vk.integer) ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← (RingHom.injective i.toRingHom) h]
  · intro h; exact ⟨x, h, rfl⟩

theorem isUnitIn_map_iff {R : Subalgebra vk.integer K} {x : K} : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [← map_inv₀, mem_map_iff, mem_map_iff, Ne, Ne, map_eq_zero_iff i (RingHom.injective i.toRingHom)]

theorem isUnitIn_comap_iff {z : Subalgebra vk.integer K'} {x : K} : IsUnitIn (z.comap (i.restrictScalars vk.integer)) x ↔ IsUnitIn z (i x) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, Ne, Ne,
    map_eq_zero_iff i (RingHom.injective i.toRingHom)]
  exact Iff.rfl

theorem dominates_comap_of_dominates_map {z : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates z (R.map (i.restrictScalars vk.integer))) :
    Dominates (z.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ((mem_map_iff (i := i)).2 hx), fun x hx => ⟨h.1 ((mem_map_iff (i := i)).2 hx.1), ?_⟩⟩
  rw [isUnitIn_comap_iff]
  have : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := ⟨(mem_map_iff (i := i)).2 hx.1, by rw [isUnitIn_map_iff]; exact hx.2⟩
  exact (h.2 this).2

theorem isLocalSubalgebra_comap {z : Subalgebra vk.integer K'} (hz : CommutativeAlgebra.IsLocalSubalgebra z) : CommutativeAlgebra.IsLocalSubalgebra (z.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact hz (i x) hx

theorem dominates_trans {R S T : Subalgebra vk.integer K} (h1 : Dominates R S) (h2 : Dominates S T) : Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_map_of_mem (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R R₀ : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'}
    (hR : R ∈ X) (hR₀ : R₀ ∈ X) (hz : CommutativeAlgebra.IsLocalSubalgebra z) (h : Dominates z (R.map (i.restrictScalars vk.integer))) (h₀ : Dominates z (R₀.map (i.restrictScalars vk.integer))) :
    R = R₀ :=
  hV.dom_eq hX hR hR₀ (isLocalSubalgebra_comap hz) (dominates_comap_of_dominates_map h) (dominates_comap_of_dominates_map h₀)

theorem pullbackIdeal_eq_span_image (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R₀ : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'}
    (hR₀ : R₀ ∈ X) (hz : CommutativeAlgebra.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map (i.restrictScalars vk.integer))) (g : IdealSheaf vk K) :
    pullbackIdeal i X g z = span z (i '' g R₀) := by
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

theorem isLocalSubalgebra_of_isSeparatedVariety (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K}
    (hR : R ∈ X) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : CommutativeAlgebra.SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup W J) :
    CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨-, -, -, -, -, A, -, hRA, -⟩ := hR
  exact (hB.spec_iff.1 hRA).1

theorem isOpenSubspace_self (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X :=
  ⟨le_rfl, fun _ hR => hV.pt hX hR⟩

theorem exists_ne_zero_of_isCoherentIdealSheaf (hV : CommutativeAlgebra.VarietyProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K}
    (hJ : IsCoherentIdealSheaf X J) {R : Subalgebra vk.integer K} (hR : R ∈ X) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hf, hf0⟩, hJR⟩ := hI.at_pt (isOpenSubspace_self hV hX) hJ hR
  exact ⟨f, by rw [hJR]; exact mem_span_of_mem hf, hf0⟩

def IsDeterminedByDominated (W : ModelSpace vk K) (X : IdealSheaf vk K) (z : Subalgebra vk.integer K) : Prop :=
  ∀ R' ∈ W, Dominates z R' → X z = span z (X R')

theorem pullback_eq_of_isDeterminedByDominated (hI : CommutativeAlgebra.IdealSheafProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {X : IdealSheaf vk K} {z R' : Subalgebra vk.integer K}
    (hR' : R' ∈ W) (hz : CommutativeAlgebra.IsLocalSubalgebra z) (hd : Dominates z R') (h : IsDeterminedByDominated W X z) : pullback W X z = X z := by
  rw [hI.pull_at hW hR' hz hd, h R' hR' hd]

theorem isDeterminedByDominated_principalIdeal (W : ModelSpace vk K) (t : K) (z : Subalgebra vk.integer K) : IsDeterminedByDominated W (principalIdeal t) z := by
  intro R' _ hd
  unfold principalIdeal
  rw [span_span_of_le hd.1]

theorem isDeterminedByDominated_idealMul {W : ModelSpace vk K} {X Y : IdealSheaf vk K} {z : Subalgebra vk.integer K} (hX : IsDeterminedByDominated W X z) (hY : IsDeterminedByDominated W Y z) :
    IsDeterminedByDominated W (idealMul X Y) z := by
  intro R' hR' hd
  unfold idealMul
  rw [hX R' hR' hd, hY R' hR' hd, span_setOf_mul_span_eq_span_mul, span_span_of_le hd.1, setOf_exists_mul_eq_mul]

theorem isDeterminedByDominated_idealAdd {W : ModelSpace vk K} {X Y : IdealSheaf vk K} {z : Subalgebra vk.integer K} (hX : IsDeterminedByDominated W X z) (hY : IsDeterminedByDominated W Y z) :
    IsDeterminedByDominated W (idealAdd X Y) z := by
  intro R' hR' hd
  unfold idealAdd
  rw [hX R' hR' hd, hY R' hR' hd, span_union_span, span_span_of_le hd.1]

theorem isDeterminedByDominated_pullbackIdeal (hV : CommutativeAlgebra.VarietyProperties vk) {i : K →ₐ[k] K'} {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {W : ModelSpace vk K'} (hWX : ∀ R' ∈ W, ∃ R₀ ∈ X, Dominates R' (R₀.map (i.restrictScalars vk.integer))) (hWl : ∀ R' ∈ W, CommutativeAlgebra.IsLocalSubalgebra R')
    {z : Subalgebra vk.integer K'} (hz : CommutativeAlgebra.IsLocalSubalgebra z) (g : IdealSheaf vk K) : IsDeterminedByDominated W (pullbackIdeal i X g) z := by
  intro R' hR' hd
  obtain ⟨R₀, hR₀, h₀⟩ := hWX R' hR'
  rw [pullbackIdeal_eq_span_image hV hX hR₀ hz (dominates_trans hd h₀), pullbackIdeal_eq_span_image hV hX hR₀ (hWl R' hR') h₀, span_span_of_le hd.1]

theorem span_singleton_eq_of_isUnitIn_div {z : Subalgebra vk.integer K} {f G : K} (h : IsUnitIn z (G / f)) : span z {f} = span z {G} := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : f ≠ 0 := by rintro rfl; simp at h2
  ext x
  rw [mem_span_singleton, mem_span_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * (G / f)⁻¹, z.mul_mem hr h3, ?_⟩
    have hG : G ≠ 0 := by rintro rfl; simp at h2
    field_simp
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * (G / f), z.mul_mem hr h1, ?_⟩
    field_simp

theorem isUnitIn_div_of_span_eq {z : Subalgebra vk.integer K} {f G : K} (hf : f ≠ 0) (hG : G ≠ 0)
    (h : span z {f} = span z {G}) : IsUnitIn z (G / f) := by
  have h1 : G ∈ span z {f} := by rw [h]; exact mem_span_of_mem rfl
  have h2 : f ∈ span z {G} := by rw [← h]; exact mem_span_of_mem rfl
  obtain ⟨r, hr, hGr⟩ := mem_span_singleton.1 h1
  obtain ⟨r', hr', hfr⟩ := mem_span_singleton.1 h2
  refine ⟨by rw [hGr]; field_simp; exact hr, div_ne_zero hG hf, ?_⟩
  rw [inv_div, hfr]; field_simp; exact hr'

theorem span_image_span {i : K →ₐ[k] K'} {R₀ : Subalgebra vk.integer K} {z : Subalgebra vk.integer K'} (h : R₀.map (i.restrictScalars vk.integer) ≤ z)
    (S : Set K) : span z (i '' span R₀ S) = span z (i '' S) := by
  apply subset_antisymm
  · apply span_subset_of_subset
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact mem_span_of_mem ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul]
      exact mul_mem_span (h ((mem_map_iff (i := i)).2 r.2)) hx
  · exact span_mono (Set.image_mono (fun x hx => mem_span_of_mem hx))

theorem pullbackIdeal_idealMul (hV : CommutativeAlgebra.VarietyProperties vk) {i : K →ₐ[k] K'} {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R₀ : Subalgebra vk.integer K}
    {z : Subalgebra vk.integer K'} (hR₀ : R₀ ∈ X) (hz : CommutativeAlgebra.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map (i.restrictScalars vk.integer))) (a b : IdealSheaf vk K) :
    pullbackIdeal i X (idealMul a b) z = idealMul (pullbackIdeal i X a) (pullbackIdeal i X b) z := by
  rw [pullbackIdeal_eq_span_image hV hX hR₀ hz h₀]
  unfold idealMul
  rw [pullbackIdeal_eq_span_image hV hX hR₀ hz h₀, pullbackIdeal_eq_span_image hV hX hR₀ hz h₀, span_setOf_mul_span_eq_span_mul, span_image_span h₀.1,
    setOf_exists_mul_eq_mul, Set.image_mul]

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
