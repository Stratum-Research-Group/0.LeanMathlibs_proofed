import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.StalkClosedPointTo
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace DominatingModel

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_image_eq_image_ideal_map (P : Subalgebra vk.integer K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Set A) :
    span P ((fun a => (ρ a : K)) '' s) = (fun z : P => (z : K)) '' (Ideal.map ρ (Ideal.span s) : Set P) := by
  rw [Ideal.map_span]
  have e : (fun a => (ρ a : K)) '' s = (Algebra.linearMap P K) '' (ρ '' s) := by
    rw [Set.image_image]; rfl
  rw [span, e, Submodule.span_image, Submodule.map_coe]
  rfl

theorem ideal_map_eq_span_singleton_of_span_eq (P : Subalgebra vk.integer K) {A : Type u} [CommRing A] (ρ : A →+* P) (s : Ideal A) (j : P)
    (h : span P ((fun a => (ρ a : K)) '' (s : Set A)) = span P {(j : K)}) : Ideal.map ρ s = Ideal.span {j} := by
  have h1 := span_image_eq_image_ideal_map P ρ (s : Set A)
  have h2 := span_image_eq_image_ideal_map P (RingHom.id P) {j}
  rw [Ideal.span_eq] at h1
  rw [Set.image_singleton, Ideal.map_id] at h2
  have h3 : (fun z : P => (z : K)) '' (Ideal.map ρ s : Set P) = (fun z : P => (z : K)) '' (Ideal.span {j} : Set P) := by
    rw [← h1, ← h2, h]; rfl
  exact SetLike.coe_injective (Set.image_injective.mpr Subtype.val_injective h3)
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

noncomputable def affineIdealGermSet (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) : Set K :=
  (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom a))) '' (I.ideal U : Set Γ(S, (U : S.Opens)))

theorem affineIdealGermSet_subset (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens)) :
    affineIdealGermSet M I x U hx ⊆ M.stalkSubalgebra x := by
  rintro _ ⟨a, -, rfl⟩; exact stalkToField_mem_stalkSubalgebra M x _

theorem affineIdealGermSet_subset_span (I : S.IdealSheafData) (x : S) (U V : S.affineOpens) (hx : x ∈ (U : S.Opens))
    (hxV : x ∈ (V : S.Opens)) : affineIdealGermSet M I x V hxV ⊆ span (M.stalkSubalgebra x) (affineIdealGermSet M I x U hx) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨_, ⟨D, hD, rfl⟩, hxD, hDUV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((U : S.Opens) ⊓ (V : S.Opens) : S.Opens) from ⟨hx, hxV⟩) ((U : S.Opens) ⊓ (V : S.Opens)).isOpen
  let Da : S.affineOpens := ⟨D, hD⟩
  have hDU : Da ≤ U := fun y hy => (hDUV hy).1
  have hDV : Da ≤ V := fun y hy => (hDUV hy).2
  have hv' : (S.presheaf.map (homOfLE hDV).op).hom v ∈ I.ideal Da := by
    rw [← I.map_ideal hDV]; exact Ideal.mem_map_of_mem _ hv
  rw [← I.map_ideal hDU] at hv'
  have hres : ∀ (W1 W2 : S.Opens) (i : W1 ⟶ W2) (hx1 : x ∈ W1) (a : Γ(S, W2)),
      (S.presheaf.germ W1 x hx1).hom ((S.presheaf.map i.op).hom a) = (S.presheaf.germ W2 x (i.le hx1)).hom a :=
    fun W1 W2 i hx1 a => by rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
  let ρ : Γ(S, D) →+* M.stalkSubalgebra x := (StalkFunctionField.stalkEquiv M x).toRingHom.comp (S.presheaf.germ D x hxD).hom
  have hm := Ideal.mem_map_of_mem ρ hv'
  rw [Ideal.map_map] at hm
  have hs := span_image_eq_image_ideal_map (M.stalkSubalgebra x) (ρ.comp (S.presheaf.map (homOfLE hDU).op).hom) (SetLike.coe (I.ideal U))
  rw [Ideal.span_eq] at hs
  have e1 : (fun a => ((ρ.comp (S.presheaf.map (homOfLE hDU).op).hom) a : K)) =
      fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom a)) := by
    funext a
    show StalkFunctionField.stalkToField M x ((S.presheaf.germ D x hxD).hom ((S.presheaf.map (homOfLE hDU).op).hom a)) = _
    exact congrArg (StalkFunctionField.stalkToField M x) (hres D U (homOfLE (show D ≤ (U : S.Opens) from hDU)) hxD a)
  rw [e1] at hs
  have e2 : M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x hxV).hom v)) =
      (ρ ((S.presheaf.map (homOfLE hDV).op).hom v) : K) := by
    show _ = StalkFunctionField.stalkToField M x ((S.presheaf.germ D x hxD).hom ((S.presheaf.map (homOfLE hDV).op).hom v))
    exact (congrArg (StalkFunctionField.stalkToField M x) (hres D V (homOfLE (show D ≤ (V : S.Opens) from hDV)) hxD v)).symm
  show M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (V : S.Opens) x hxV).hom v)) ∈ span (M.stalkSubalgebra x) (affineIdealGermSet M I x U hx)
  rw [e2, affineIdealGermSet, hs]
  exact ⟨_, hm, rfl⟩
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem idealOfIdealSheaf_eq_span_affineIdealGermSet (hDU : DominatingPointUnique vk) (hPL : LocalRingMemSpecSelf vk) (I : S.IdealSheafData) (x : S) (U : S.affineOpens)
    (hx : x ∈ (U : S.Opens)) : M.idealOfIdealSheaf I (M.stalkSubalgebra x) = span (M.stalkSubalgebra x) (affineIdealGermSet M I x U hx) := by
  rw [PullbackIdeal.idealOfIdealSheaf_eq_span_idealGermSet M (fun a b h => PullbackIdeal.stalkSubalgebra_injective M hPL hDU h)]
  have h1 : PullbackIdeal.idealGermSet M I x ⊆ span (M.stalkSubalgebra x) (affineIdealGermSet M I x U hx) := by
    intro z hz
    simp only [PullbackIdeal.idealGermSet, Set.mem_iUnion] at hz
    obtain ⟨V, hxV, hz⟩ := hz
    exact affineIdealGermSet_subset_span M I x U V hx hxV hz
  have h2 : affineIdealGermSet M I x U hx ⊆ PullbackIdeal.idealGermSet M I x := fun z hz =>
    Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hx, hz⟩⟩
  apply le_antisymm
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h1)
  · exact SetLike.coe_subset_coe.mpr (Submodule.span_mono h2)

theorem isLocalSubalgebra_stalkSubalgebra (hPL : LocalRingMemSpecSelf vk) (x : S) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (M.stalkSubalgebra x) :=
  (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 (hPL K S M x)).1
end
end DominatingModel
end Desingularization.SemistableReduction.BlowupModels
