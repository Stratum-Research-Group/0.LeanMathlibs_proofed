import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.ChartCompositum

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open scoped NNReal

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field Ks] [Algebra k Ks] {D : Charts vk Ks}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def ιT (T : Idx D) : Spec (CommRingCat.of (cmp T.1)) ⟶ gluedScheme D := colimit.ι (dgm D) T

instance (T : Idx D) : IsOpenImmersion (ιT T) := inferInstanceAs (IsOpenImmersion (colimit.ι (dgm D) T))

theorem specMap_comp_openChart {T T' : Idx D} (f : T ⟶ T') : specMap (compositum_mono (subset_of_hom f)) ≫ ιT T' = ιT T :=
  colimit.w (dgm D) f

def Idx.one {A : Subalgebra vk.integer Ks} (hA : A ∈ D.s) : Idx D :=
  ⟨{A}, Finset.singleton_nonempty A, by simpa using hA⟩

def botPoint (T : Idx D) : Spec (CommRingCat.of (cmp T.1)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (cmp T.1))

theorem specMap_botPoint {T T' : Idx D} (f : T ⟶ T') : specMap (compositum_mono (subset_of_hom f)) (botPoint T) = botPoint T' := by
  apply PrimeSpectrum.ext
  show (⊥ : Ideal (cmp T.1)).comap (Subalgebra.inclusion (compositum_mono (subset_of_hom f))) = ⊥
  exact Ideal.comap_bot_of_injective _ (Subalgebra.inclusion_injective _)

theorem openChart_botPoint_eq (T T' : Idx D) : ιT T (botPoint T) = ιT T' (botPoint T') :=
  (Scheme.IsLocallyDirected.ι_eq_ι_iff (dgm D)).2
    ⟨Idx.union T T', homOfLE (Idx.subset_union_left T T'), homOfLE (Idx.subset_union_right T T'), botPoint _,
      specMap_botPoint (homOfLE (Idx.subset_union_left T T')), specMap_botPoint (homOfLE (Idx.subset_union_right T T'))⟩

theorem botPoint_specializes (T : Idx D) (y : Spec (CommRingCat.of (cmp T.1))) : botPoint T ⤳ y :=
  (PrimeSpectrum.le_iff_specializes (botPoint T : PrimeSpectrum (cmp T.1)) y).1 bot_le

theorem nonempty_chartIndex : Nonempty (Idx D) := by
  obtain ⟨A, hA⟩ := D.ne
  exact ⟨Idx.one hA⟩

def glueGenericPoint (D : Charts vk Ks) : gluedScheme D := ιT (Classical.choice nonempty_chartIndex) (botPoint _)

theorem glueGenericPoint_eq_openChart_botPoint (T : Idx D) : glueGenericPoint D = ιT T (botPoint T) := openChart_botPoint_eq _ _

theorem glueGenericPoint_specializes (x : gluedScheme D) : glueGenericPoint D ⤳ x := by
  obtain ⟨T, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (dgm D) x
  rw [glueGenericPoint_eq_openChart_botPoint T]
  exact (botPoint_specializes T y).map (ιT T).continuous

theorem isGenericPoint_glueGenericPoint : IsGenericPoint (glueGenericPoint D) (Set.univ : Set (gluedScheme D)) :=
  isGenericPoint_iff_specializes.2 fun x => ⟨fun _ => trivial, fun _ => glueGenericPoint_specializes x⟩

instance : IrreducibleSpace (gluedScheme D) :=
  { isPreirreducible_univ := (isGenericPoint_glueGenericPoint (D := D)).isIrreducible.2, toNonempty := ⟨glueGenericPoint D⟩ }

instance : IsReduced (gluedScheme D) := by
  haveI : ∀ T, IsReduced ((Scheme.IsLocallyDirected.openCover (dgm D)).X T) := fun T =>
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (cmp T.1))))
  exact IsReduced.of_openCover (gluedScheme D) (Scheme.IsLocallyDirected.openCover (dgm D))

instance : IsIntegral (gluedScheme D) := isIntegral_of_irreducibleSpace_of_isReduced _

theorem genericPoint_eq_glueGenericPoint : genericPoint (gluedScheme D) = glueGenericPoint D :=
  (genericPoint_spec (gluedScheme D)).eq (by simpa using (isGenericPoint_glueGenericPoint (D := D)))

section
variable {O : Type u} [CommRing O] (θ : O →+* vk.integer)

abbrev toO (T : Idx D) : Spec (CommRingCat.of (cmp T.1)) ⟶ Spec (CommRingCat.of O) :=
  Spec.map (CommRingCat.ofHom ((algebraMap vk.integer (cmp T.1)).comp θ))

def toSpecBaseCocone : Cocone (dgm D) where
  pt := Spec (CommRingCat.of O)
  ι :=
    { app := toO θ
      naturality := fun T T' f => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map]
        show Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        rfl }

def GluedSchemeToSpecBase : gluedScheme D ⟶ Spec (CommRingCat.of O) := colimit.desc (dgm D) (toSpecBaseCocone θ)

theorem openChart_comp_toSpecBase (T : Idx D) : ιT T ≫ GluedSchemeToSpecBase θ = toO θ T := colimit.ι_desc (toSpecBaseCocone θ) T

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
end
