import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.NormalIntersectionHeightOne
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
variable {kk F : Type u} [Field kk] [Field F] [Algebra kk F]

@[reducible] def inclusionAlgebra {C D : Subalgebra kk F} (h : C ≤ D) : Algebra C D := (Subalgebra.inclusion h).toRingHom.toAlgebra

theorem inclusionAlgebra_algebraMap_coe {C D : Subalgebra kk F} (h : C ≤ D) (c : C) :
    (((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra h).algebraMap c : D) : F) = (c : F) := rfl

structure IsLocalizationSubalgebra (C D : Subalgebra kk F) (M : Submonoid C) : Prop where
  le : C ≤ D
  ne : ∀ u ∈ M, u ≠ 0
  inv : ∀ u ∈ M, ((u : C) : F)⁻¹ ∈ D
  surj : ∀ x ∈ D, ∃ a : C, ∃ u ∈ M, x * ((u : C) : F) = (a : F)

theorem IsLocalizationSubalgebra.isLocalization {C D : Subalgebra kk F} {M : Submonoid C} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsLocalizationSubalgebra C D M) :
    @IsLocalization C _ M D _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra h.le) := by
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra h.le
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} e => ⟨1, ?_⟩⟩
  · have hy0 : ((y : C) : F) ≠ 0 := fun e => h.ne y y.2 (Subtype.ext e)
    refine IsUnit.of_mul_eq_one (⟨((y : C) : F)⁻¹, h.inv y y.2⟩ : D) (Subtype.ext ?_)
    show ((y : C) : F) * ((y : C) : F)⁻¹ = 1
    exact mul_inv_cancel₀ hy0
  · obtain ⟨a, u, hu, e⟩ := h.surj z z.2
    exact ⟨(a, ⟨u, hu⟩), Subtype.ext e⟩
  · have : (x : F) = (y : F) := congrArg (fun d : D => (d : F)) e
    rw [Subtype.ext this]

theorem le_normalization (C : Subalgebra kk F) : C ≤ Desingularization.LogRegularModels.normalization C := fun a ha =>
  Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.2 (isIntegral_algebraMap (R := C) (x := (⟨a, ha⟩ : C)))

theorem isIntegral_of_le {C D : Subalgebra kk F} (h : C ≤ D) {x : F} (hx : IsIntegral C x) : IsIntegral D x := by
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra h
  haveI : IsScalarTower C D F := IsScalarTower.of_algebraMap_eq fun a => rfl
  exact hx.tower_top

theorem normalization_mono {C D : Subalgebra kk F} (h : C ≤ D) : Desingularization.LogRegularModels.normalization C ≤ Desingularization.LogRegularModels.normalization D := fun _ hx =>
  Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.isIntegral_of_le h (Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.1 hx))

theorem mem_normalization_of_isIntegral (C : Subalgebra kk F) {x : F} (hx : IsIntegral (Desingularization.LogRegularModels.normalization C) x) :
    x ∈ Desingularization.LogRegularModels.normalization C := by
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization C)
  haveI : IsScalarTower C (Desingularization.LogRegularModels.normalization C) F := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI : Algebra.IsIntegral C (Desingularization.LogRegularModels.normalization C) := ⟨fun y => by
    have := Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.1 y.2
    exact (isIntegral_algebraMap_iff (A := (Desingularization.LogRegularModels.normalization C)) (B := F)).1 this⟩
  exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.2 (isIntegral_trans x hx)

def mapToNormalization {C : Subalgebra kk F} (M : Submonoid C) : Submonoid (Desingularization.LogRegularModels.normalization C) :=
  M.map (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization C)).toRingHom.toMonoidHom

theorem mem_mapToNormalization {C : Subalgebra kk F} {M : Submonoid C} {u : Desingularization.LogRegularModels.normalization C} :
    u ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mapToNormalization M ↔ ∃ m ∈ M, ((m : C) : F) = (u : F) := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, e⟩
    exact ⟨m, hm, Subtype.ext e⟩

theorem IsLocalizationSubalgebra.normalization {C D : Subalgebra kk F} {M : Submonoid C} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsLocalizationSubalgebra C D M) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsLocalizationSubalgebra (Desingularization.LogRegularModels.normalization C) (Desingularization.LogRegularModels.normalization D) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mapToNormalization M) where
  le := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.normalization_mono h.le
  ne := fun u hu e => by
    obtain ⟨m, hm, e'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_mapToNormalization.1 hu
    exact h.ne m hm (Subtype.ext (by rw [e', e]; rfl))
  inv := fun u hu => by
    obtain ⟨m, hm, e'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_mapToNormalization.1 hu
    rw [← e']
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization D (h.inv m hm)
  surj := fun x hx => by
    letI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra h.le
    haveI : IsScalarTower C D F := IsScalarTower.of_algebraMap_eq fun a => rfl
    haveI := h.isLocalization
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x (Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.1 hx)
    refine ⟨⟨(m : C) • x, Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.2 hm⟩, ⟨(m : C), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization C (m : C).2⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_mapToNormalization.2 ⟨m, m.2, rfl⟩, ?_⟩
    show x * ((m : C) : F) = ((m : C) : F) * x
    exact mul_comm _ _

theorem isFractionRing_of_forall_eq_div {C : Subalgebra kk F} (h : ∀ x : F, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) : IsFractionRing C F := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegrallyClosed_normalization {C : Subalgebra kk F} (h : ∀ x : F, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) :
    IsIntegrallyClosed (Desingularization.LogRegularModels.normalization C) := by
  haveI : IsFractionRing (Desingularization.LogRegularModels.normalization C) F := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.isFractionRing_of_forall_eq_div fun x => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := h x
    exact ⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization C ha, b, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization C hb, hb0, e⟩
  exact (isIntegrallyClosed_iff F).2 fun {x} hx => ⟨⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_normalization_of_isIntegral C hx⟩, rfl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
