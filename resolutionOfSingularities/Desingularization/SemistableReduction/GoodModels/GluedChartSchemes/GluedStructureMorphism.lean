import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.GluedSeparated

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Opposite
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {O : Type u} [CommRing O] (θ : O →+* vk.integer)

theorem index_compositum_fg (T : Idx D) : (cmp T.1).FG := compositum_fg fun A hA => (D.chart A (T.sub hA)).1

theorem finiteType_compositumStructureMap (hθ : Function.Surjective θ) (T : Idx D) :
    ((algebraMap vk.integer (cmp T.1)).comp θ).FiniteType :=
  RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType _).1 (index_compositum_fg T)))
    (RingHom.FiniteType.of_surjective θ hθ)

theorem locallyOfFiniteType_openChart_comp_toSpecBase (hθ : Function.Surjective θ) (T : Idx D) : LocallyOfFiniteType (ιT T ≫ GluedSchemeToSpecBase θ) := by
  rw [openChart_comp_toSpecBase]
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (finiteType_compositumStructureMap θ hθ T)

theorem locallyOfFiniteType_toSpecBase (hθ : Function.Surjective θ) : LocallyOfFiniteType (GluedSchemeToSpecBase (D := D) θ) := by
  haveI : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  apply IsZariskiLocalAtSource.of_openCover (Scheme.IsLocallyDirected.openCover (dgm D))
  intro T
  exact locallyOfFiniteType_openChart_comp_toSpecBase θ hθ T

theorem algebraMap_compositum_coe (T : Idx D) (a : vk.integer) :
    ((algebraMap vk.integer (cmp T.1) a : cmp T.1) : Ks) = algebraMap k Ks (a : k) := rfl

theorem flat_compositum (T : Idx D) : Module.Flat vk.integer (cmp T.1) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  rw [Submonoid.smul_def, Algebra.smul_def] at ha
  have ha0 : (a : vk.integer) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  have h1 : (algebraMap vk.integer (cmp T.1) a : cmp T.1) ≠ 0 := by
    intro h
    have h' := congrArg (fun y : cmp T.1 => (y : Ks)) h
    simp only [algebraMap_compositum_coe, ZeroMemClass.coe_zero] at h'
    have : ((a : vk.integer) : k) = 0 := (map_eq_zero_iff _ (algebraMap k Ks).injective).1 h'
    exact ha0 (Subtype.ext this)
  exact (Submodule.mem_bot _).2 ((mul_eq_zero.1 ha).resolve_left h1)

theorem flat_openChart_comp_toSpecBase (hθ : Function.Bijective θ) (T : Idx D) : Flat (ιT T ≫ GluedSchemeToSpecBase θ) := by
  rw [openChart_comp_toSpecBase]
  haveI := flat_compositum T
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.Flat.comp (RingHom.Flat.of_bijective hθ) (RingHom.flat_algebraMap_iff.2 inferInstance))

theorem flat_toSpecBase (hθ : Function.Bijective θ) : Flat (GluedSchemeToSpecBase (D := D) θ) := by
  haveI : IsZariskiLocalAtSource @Flat := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  apply IsZariskiLocalAtSource.of_openCover (Scheme.IsLocallyDirected.openCover (dgm D))
  intro T
  exact flat_openChart_comp_toSpecBase θ hθ T

instance : CompactSpace (gluedScheme D) := by
  haveI : Finite D.s := D.fin.to_subtype
  have hcov : (Set.univ : Set (gluedScheme D)) = ⋃ A : D.s, Set.range (ιT (Idx.one A.2)) := by
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    obtain ⟨T, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (dgm D) x
    obtain ⟨A, hA⟩ := T.ne
    have hsub : (Idx.one (T.sub hA)).1 ⊆ T.1 := by
      intro B hB
      rw [show B = A from Finset.mem_singleton.1 hB]; exact hA
    refine Set.mem_iUnion.2 ⟨⟨A, T.sub hA⟩, specMap (compositum_mono hsub) y, ?_⟩
    change (specMap (compositum_mono hsub) ≫ ιT _) y = _
    rw [specMap_comp_openChart (homOfLE hsub)]; rfl
  exact ⟨hcov ▸ isCompact_iUnion fun A => isCompact_range (ιT _).continuous⟩

theorem quasiCompact_toSpecBase : AlgebraicGeometry.QuasiCompact (GluedSchemeToSpecBase (D := D) θ) :=
  quasiCompact_of_compactSpace _

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end
