import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineGermImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupModelDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntegrallyClosedNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkToSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupport
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IdealPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r y : K} (hr : r ∈ R) (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) :
    r * y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T := by
  have h := Submodule.smul_mem (Submodule.span R T) (⟨r, hr⟩ : R) hy
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_mono_ring {A B : Subalgebra k K} (h : A ≤ B) (T : Set K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A T ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn B T := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x z _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.mul_mem_spanIn (h a.2) h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_spanIn (R : Subalgebra k K) (T : Set K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [Submodule.span_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T' := by
  have h' := Submodule.span_le.mpr h
  exact h'
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.modelIdeal_pullback (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.ModelIdealPullback.{u} p := by
  intro Kf _ _ _ S S' _ _ M M' g hc hd I w
  have hDU := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.dominatesUniquePoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  have hPL := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.pointIsLocal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
  have hset : {f | ∃ R ∈ M.pointSpace, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M'.point w) R ∧ f ∈ M.idealOfSheaf I R} = M.idealOfSheaf I (M.point (g.base w)) := by
    ext f
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, hdy, hf⟩
      have hy : y = g.base w := hDU Kf S M (M'.point w) y (g.base w) (hPL Kf S' M' w) hdy (hd w)
      rw [hy] at hf
      exact hf
    · intro hf
      exact ⟨_, ⟨g.base w, rfl⟩, hd w, hf⟩
  obtain ⟨U, hU, hxU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.exists_isAffineOpen_mem (g.base w)
  have hwU : w ∈ g ⁻¹ᵁ U := hxU
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVU⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open hwU (g ⁻¹ᵁ U).2
  let UA : S.affineOpens := ⟨U, hU⟩
  let VA : S'.affineOpens := ⟨V, hV⟩
  have e : (VA : S'.Opens) ≤ g ⁻¹ᵁ (UA : S.Opens) := hVU
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback
  rw [hset, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.idealOfSheaf_point_eq_spanIn_affineGermImage M hDU hPL I (g.base w) UA hxU,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.idealOfSheaf_point_eq_spanIn_affineGermImage M' hDU hPL (I.comap g) w VA hwV]
  let ψ' : Γ(S', V) →+* Kf := M'.φ.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom.comp (S'.presheaf.germ V w hwV).hom)
  have hψR : ∀ c, ψ' c ∈ M'.point w := fun c => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.stalkToField_mem_point M' w _
  have hψT : ∀ a : Γ(S, U), ψ' ((g.appLE U V e).hom a) =
      M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField (g.base w)).hom ((S.presheaf.germ U (g.base w) hxU).hom a)) := by
    intro a
    show M'.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField w).hom ((S'.presheaf.germ V w hwV).hom ((g.appLE U V e).hom a))) = _
    have k : g.appLE U V e ≫ S'.presheaf.germ V w hwV = S.presheaf.germ U (g.base w) hxU ≫ g.stalkMap w := by
      rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res, Scheme.Hom.germ_stalkMap]
    have k' : (S'.presheaf.germ V w hwV).hom ((g.appLE U V e).hom a) =
        (g.stalkMap w).hom ((S.presheaf.germ U (g.base w) hxU).hom a) := ConcreteCategory.congr_hom k a
    rw [k']
    exact hc w _
  have hTU' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.affineGermImage M' (I.comap g) w VA hwV = ψ' '' ((I.ideal UA).map (g.appLE U V e).hom : Set _) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.affineGermImage
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I g UA VA e]
    rfl
  rw [hTU']
  apply le_antisymm
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le ?_
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_mono_ring (hd w).1 _).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨(g.appLE U V e).hom a, Ideal.mem_map_of_mem _ ha, hψT a⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have hb' : b ∈ Ideal.span ((g.appLE U V e).hom '' (I.ideal UA : Set Γ(S, U))) := hb
    refine Submodule.span_mono (Submodule.subset_span (R := M.point (g.base w))) ?_
    clear hb
    induction hb' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hψT a]
      exact Submodule.subset_span ⟨a, ha, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x z _ _ h1 h2 =>
      rw [map_add]
      exact Submodule.add_mem _ h1 h2
    | smul c x _ h1 =>
      rw [smul_eq_mul, map_mul]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.mul_mem_spanIn (hψR c) h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IdealPullback
