import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u
namespace AffineCharts

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {X : Set K} {z : K} (hz : z ∈ X) : z ∈ _root_.Desingularization.LogRegularModels.spanIn R X := by
  exact Submodule.subset_span hz

theorem mul_mem_spanIn {R : Subalgebra k K} {X : Set K} {r z : K} (hr : r ∈ R) (hz : z ∈ _root_.Desingularization.LogRegularModels.spanIn R X) :
    r * z ∈ _root_.Desingularization.LogRegularModels.spanIn R X := by
  exact Submodule.smul_mem (Submodule.span R X) ⟨r, hr⟩ hz

theorem add_mem_spanIn {R : Subalgebra k K} {X : Set K} {y z : K} (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R X)
    (hz : z ∈ _root_.Desingularization.LogRegularModels.spanIn R X) : y + z ∈ _root_.Desingularization.LogRegularModels.spanIn R X := by
  exact Submodule.add_mem (Submodule.span R X) hy hz

theorem zero_mem_spanIn {R : Subalgebra k K} {X : Set K} : (0 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R X := by
  exact Submodule.zero_mem (Submodule.span R X)

theorem spanIn_subset_spanIn {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y) : _root_.Desingularization.LogRegularModels.spanIn R X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y := by
  intro z hz
  exact (Submodule.span_le.mpr h) hz

theorem spanIn_mono_left {B R : Subalgebra k K} {X : Set K} (h : B ≤ R) : _root_.Desingularization.LogRegularModels.spanIn B X ⊆ _root_.Desingularization.LogRegularModels.spanIn R X := by
  intro z hz
  change z ∈ (Submodule.span B X : Set K) at hz
  change z ∈ (Submodule.span R X : Set K)
  rw [SetLike.mem_coe] at hz ⊢
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul b x _ hx => exact Submodule.smul_mem _ (⟨b, h b.2⟩ : R) hx
end

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

theorem exists_affineOpen_mem_le {U : S.Opens} {x : S} (hx : x ∈ U) : ∃ W : S.affineOpens, x ∈ (W : S.Opens) ∧ (W : S.Opens) ≤ U := by
  obtain ⟨W, hW, hxW, hWU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens) hx
  exact ⟨⟨W, hW⟩, hxW, hWU⟩

theorem ideal_ne_bot_of_genericPoint_mem (I : S.IdealSheafData) (hI : I ≠ ⊥) (V : S.affineOpens) (hV : genericPoint S ∈ (V : S.Opens)) :
    I.ideal V ≠ ⊥ := by
  intro hV0
  apply hI
  refine Scheme.IdealSheafData.ext (funext fun W => ?_)
  rw [Scheme.IdealSheafData.ideal_bot]
  show I.ideal W = ⊥
  by_cases hW : genericPoint S ∈ (W : S.Opens)
  · obtain ⟨f, g, hfg, hx⟩ := exists_basicOpen_le_affine_inter W.2 V.2 (genericPoint S) ⟨hW, hV⟩
    have h2 := I.map_ideal_basicOpen V g
    rw [hV0, Ideal.map_bot] at h2
    have hDW : S.basicOpen g ≤ (W : S.Opens) := hfg ▸ S.basicOpen_le f
    have hxg : genericPoint S ∈ S.basicOpen g := hfg ▸ hx
    refine eq_bot_iff.mpr fun c hc => ?_
    have hc' := I.ideal_le_comap_ideal (U := S.affineBasicOpen g) (V := W) hDW hc
    rw [Ideal.mem_comap, ← h2] at hc'
    have hc0 := Ideal.mem_bot.mp hc'
    refine Ideal.mem_bot.mpr ?_
    apply germ_injective_of_isIntegral S (genericPoint S) hW
    have := congrArg (S.presheaf.germ (S.basicOpen g) (genericPoint S) hxg).hom hc0
    erw [TopCat.Presheaf.germ_res_apply] at this
    exact this.trans ((map_zero _).trans (map_zero _).symm)
  · have hW0 : (W : S.Opens) = ⊥ := by
      have := (genericPoint_spec S).mem_open_set_iff W.1.isOpen
      rw [eq_bot_iff]
      intro z hz
      exact absurd (this.mpr ⟨z, by simp, hz⟩) hW
    have : Subsingleton Γ(S, (W : S.Opens)) := hW0 ▸ inferInstance
    exact eq_bot_iff.mpr fun c _ => by simp [Subsingleton.elim c 0]

theorem stalkToField_germ_mem_spanIn (I : S.IdealSheafData) (U V : S.affineOpens) (y : S) (hyU : y ∈ (U : S.Opens))
    (hyV : y ∈ (V : S.Opens)) (a : Γ(S, U)) (ha : a ∈ I.ideal U) :
    Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M y ((S.presheaf.germ (U : S.Opens) y hyU).hom a) ∈
      _root_.Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra y) (Desingularization.SemistableReduction.SchemeModels.AffineCharts.sectionsToField M V (Desingularization.SemistableReduction.SchemeModels.AffineCharts.genericPoint_mem hyV) '' (I.ideal V : Set Γ(S, (V : S.Opens)))) := by
  obtain ⟨f, g, hfg, hyD⟩ := exists_basicOpen_le_affine_inter U.2 V.2 y ⟨hyU, hyV⟩
  have hDU : S.basicOpen g ≤ (U : S.Opens) := hfg ▸ S.basicOpen_le f
  have hyg : y ∈ S.basicOpen g := hfg ▸ hyD
  have hres : (S.presheaf.map (homOfLE hDU).op).hom a ∈ I.ideal (S.affineBasicOpen g) :=
    I.ideal_le_comap_ideal (U := S.affineBasicOpen g) (V := U) hDU ha
  rw [← I.map_ideal_basicOpen V g] at hres
  letI : Algebra Γ(S, (V : S.Opens)) Γ(S, S.basicOpen g) :=
    (S.presheaf.map (homOfLE (S.basicOpen_le g)).op).hom.toAlgebra
  haveI := V.2.isLocalization_basicOpen g
  obtain ⟨⟨⟨b, hb⟩, ⟨_, n, rfl⟩⟩, hx⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) Γ(S, S.basicOpen g)).mp hres
  have key := congrArg (S.presheaf.germ (S.basicOpen g) y hyg).hom hx
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra, TopCat.Presheaf.germ_res_apply] at key
  have hu : IsUnit ((S.presheaf.germ (V : S.Opens) y hyV).hom g) := (S.mem_basicOpen g y hyV).mp hyg
  set ψ := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField M y with hψ
  have k2 := congrArg ψ key
  rw [map_mul, map_pow] at k2
  have hinv : ψ (↑hu.unit⁻¹) * ψ ((S.presheaf.germ (V : S.Opens) y hyV).hom g) = 1 := by
    rw [← map_mul]
    simp
  have hB : ψ ((S.presheaf.germ (V : S.Opens) y hyV).hom b) =
      Desingularization.SemistableReduction.SchemeModels.AffineCharts.sectionsToField M V
        (Desingularization.SemistableReduction.SchemeModels.AffineCharts.genericPoint_mem hyV) b := by
    simp only [hψ, Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToField,
      Desingularization.SemistableReduction.SchemeModels.AffineCharts.sectionsToField,
      Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField, RingHom.comp_apply]
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  have hA : ψ ((S.presheaf.germ (U : S.Opens) y hyU).hom a) =
      ψ (↑hu.unit⁻¹) ^ n * ψ ((S.presheaf.germ (V : S.Opens) y hyV).hom b) := by
    rw [← k2]
    rw [show ψ (↑hu.unit⁻¹) ^ n * (ψ ((S.presheaf.germ (U : S.Opens) y hyU).hom a) *
        ψ ((S.presheaf.germ (V : S.Opens) y hyV).hom g) ^ n) =
        ψ ((S.presheaf.germ (U : S.Opens) y hyU).hom a) *
        (ψ (↑hu.unit⁻¹) * ψ ((S.presheaf.germ (V : S.Opens) y hyV).hom g)) ^ n by ring,
      hinv, one_pow, mul_one]
  have hr : ψ (↑hu.unit⁻¹) ∈ M.stalkSubalgebra y := by
    rw [Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel.stalkSubalgebra]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  rw [hA, hB]
  exact mul_mem_spanIn (Subalgebra.pow_mem _ hr n) (mem_spanIn_of_mem ⟨b, hb, rfl⟩)
end AffineCharts
end Desingularization.SemistableReduction.SchemeModels
