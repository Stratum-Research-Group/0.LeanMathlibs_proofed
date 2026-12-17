import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels

universe u

section
variable {X : Scheme.{u}} (I : X.IdealSheafData)

def germSet (x : X) : Set (X.presheaf.stalk x) :=
  {s | ∃ (U : X.affineOpens) (h : x ∈ (U : X.Opens)) (a : Γ(X, U)), a ∈ I.ideal U ∧
    (X.presheaf.germ (U : X.Opens) x h).hom a = s}

theorem ker_stalkMap_subschemeι (z : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap z).hom = Ideal.span (germSet I (I.subschemeι z)) := by
  apply le_antisymm
  · intro s hs
    rw [RingHom.mem_ker] at hs
    obtain ⟨U₀, hxU₀, b₀, rfl⟩ := X.presheaf.exists_germ_eq s
    obtain ⟨V, hVaff, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU₀
    have hgb : (X.presheaf.germ U₀ _ hxU₀).hom b₀ =
        (X.presheaf.germ V _ hxV).hom (X.presheaf.map (homOfLE hVU).op b₀) :=
      (X.presheaf.germ_res_apply (homOfLE hVU) _ hxV b₀).symm
    rw [hgb] at hs ⊢
    set b := X.presheaf.map (homOfLE hVU).op b₀
    rw [Scheme.Hom.germ_stalkMap_apply] at hs
    have hV' : IsAffineOpen (I.subschemeι ⁻¹ᵁ V) := IsAffineOpen.preimage hVaff I.subschemeι
    letI := TopCat.Presheaf.algebra_section_stalk I.subscheme.presheaf (⟨z, hxV⟩ : I.subschemeι ⁻¹ᵁ V)
    haveI := hV'.isLocalization_stalk ⟨z, hxV⟩
    obtain ⟨⟨m, hm⟩, hmb⟩ := (IsLocalization.map_eq_zero_iff (hV'.primeIdealOf ⟨z, hxV⟩).asIdeal.primeCompl
      (I.subscheme.presheaf.stalk z) ((I.subschemeι.app V).hom b)).mp hs
    obtain ⟨t, rfl⟩ := I.subschemeι_app_surjective ⟨V, hVaff⟩ m
    have htb : t * b ∈ I.ideal ⟨V, hVaff⟩ := by
      rw [← I.ker_subschemeι_app ⟨V, hVaff⟩, RingHom.mem_ker, map_mul]
      exact hmb
    have hunit : IsUnit ((X.presheaf.germ V _ hxV).hom t) := by
      have hloc : IsLocalHom (I.subschemeι.stalkMap z).hom := inferInstance
      apply hloc.map_nonunit
      rw [Scheme.Hom.germ_stalkMap_apply]
      exact IsLocalization.map_units (I.subscheme.presheaf.stalk z)
        (⟨(I.subschemeι.app V).hom t, hm⟩ : (hV'.primeIdealOf ⟨z, hxV⟩).asIdeal.primeCompl)
    obtain ⟨u, hu⟩ := hunit
    have hmem : (X.presheaf.germ V _ hxV).hom (t * b) ∈ Ideal.span (germSet I (I.subschemeι z)) :=
      Ideal.subset_span ⟨⟨V, hVaff⟩, hxV, t * b, htb, rfl⟩
    rw [map_mul, ← hu] at hmem
    have := Ideal.mul_mem_left _ (↑u⁻¹ : X.presheaf.stalk (I.subschemeι z)) hmem
    rwa [← mul_assoc, Units.inv_mul, one_mul] at this
  · rw [Ideal.span_le]
    rintro _ ⟨U, hxU, a, ha, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply]
    have h0 : (I.subschemeι.app U).hom a = 0 := by
      rw [← RingHom.mem_ker, I.ker_subschemeι_app U]
      exact ha
    rw [h0, map_zero]
end

theorem exists_mem_of_mem_span {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {G : Set K}
    {J : Ideal R} (hG : ∀ v ∈ G, ∃ w ∈ J, (w : K) = v) {v : K} (hv : v ∈ _root_.Desingularization.LogRegularModels.spanIn R G) :
    ∃ w ∈ J, (w : K) = v := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact ⟨0, J.zero_mem, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, J.add_mem ha hb, rfl⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨r * a, J.mul_mem_left r ha, rfl⟩

theorem subscheme_regular : RegularSubscheme.{u} := by
  unfold RegularSubscheme
  intro k _ _ K _ _ W _ M C h
  unfold _root_.Desingularization.WeakFactorization.IsRegularCenter at h
  unfold _root_.Desingularization.WeakFactorization.IsRegularScheme
  intro z
  obtain ⟨-, hpts⟩ := h
  obtain ⟨-, hcase⟩ := hpts (M.stalkSubalgebra (C.subschemeι z)) ⟨C.subschemeι z, rfl⟩
  have hJ := Domination.idealOfIdealSheaf_stalkSubalgebra_eq_spanIn_germGenerators M
    (fun a b hab => stalkSubalgebra_injective M hab) C (C.subschemeι z)
  set x := C.subschemeι z with hx
  set R := M.stalkSubalgebra x with hR
  let e := AffineCharts.stalkEquivStalkSubalgebra M x
  have he : ∀ a, ((e a : R) : K) = M.φ ((stalkToFunctionField x).hom a) := fun a => rfl
  have hmap : Ideal.map e (Ideal.span (germSet C x)) =
      _root_.Desingularization.WeakFactorization.idealAt R (M.idealOfIdealSheaf C) := by
    unfold _root_.Desingularization.WeakFactorization.idealAt
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨s, ⟨U, hxU, a, ha, rfl⟩, rfl⟩
      apply Ideal.subset_span
      show ((e _ : R) : K) ∈ M.idealOfIdealSheaf C R
      rw [hJ, he]
      apply Submodule.subset_span
      exact Set.mem_iUnion.2 ⟨U, Set.mem_iUnion.2 ⟨hxU, ⟨a, ha, rfl⟩⟩⟩
    · rw [Ideal.span_le]
      intro r hr
      have hr' : (r : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (Domination.germGenerators M C x) := by
        rw [← hJ]; exact hr
      have hgen : ∀ v ∈ Domination.germGenerators M C x,
          ∃ w ∈ Ideal.map e (Ideal.span (germSet C x)), (w : K) = v := by
        intro v hv
        unfold Domination.germGenerators at hv
        obtain ⟨U, hv⟩ := Set.mem_iUnion.1 hv
        obtain ⟨hxU, hv⟩ := Set.mem_iUnion.1 hv
        obtain ⟨a, ha, rfl⟩ := hv
        exact ⟨e ((W.presheaf.germ U x hxU).hom a),
          Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨U, hxU, a, ha, rfl⟩), rfl⟩
      obtain ⟨w, hw, hwr⟩ := exists_mem_of_mem_span hgen hr'
      have hwr' : w = r := Subtype.ext hwr
      rw [← hwr']
      exact hw
  have hker := ker_stalkMap_subschemeι C z
  have hsurj : Function.Surjective (C.subschemeι.stalkMap z).hom := C.subschemeι.stalkMap_surjective z
  rcases hcase with h1 | ⟨-, hreg⟩
  · exfalso
    have h1' : (1 : R) ∈ Ideal.map e (Ideal.span (germSet C x)) := by
      rw [hmap]
      unfold _root_.Desingularization.WeakFactorization.idealAt
      exact Ideal.subset_span (show ((1 : R) : K) ∈ M.idealOfIdealSheaf C R by simpa using h1)
    obtain ⟨y, hy, hey⟩ := (Ideal.mem_map_of_equiv e (1 : R)).mp h1'
    have hy1 : y = 1 := e.injective (hey.trans (map_one e).symm)
    rw [hy1, ← hker, RingHom.mem_ker, map_one] at hy
    exact one_ne_zero hy
  · haveI := hreg
    exact IsRegularLocalRing.of_ringEquiv
      ((Ideal.quotientEquiv _ _ e hmap.symm).symm.trans
        ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)))

end Desingularization.WeakFactorization.SchemeModels
