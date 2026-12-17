import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightSubgroups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightZeroNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.HomogeneousSums
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {X X' T : Scheme.{u}} {gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {gX' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X'} (hgX : gX.IsGradedCover) (hgX' : gX'.IsGradedCover) {hY : X' ⟶ X}
  (hHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gX' hY) {π' : X' ⟶ T} {W : X.affineOpens} (hW : W ∈ gX.St) {V0' : T.Opens}
  (hw0 : ∀ y : X', ∀ V' ∈ gX'.St, y ∈ V'.1 → π' y ∈ V0' → ∃ W' ∈ gX'.St, ∃ hW' : W'.1 ≤ π' ⁻¹ᵁ V0',
    y ∈ W'.1 ∧ W'.1 ≤ V'.1 ∧ ∀ b : Γ(T, V0'), (π'.appLE V0' W'.1 hW').hom b ∈ gX'.wt W' 0)
include hgX' hw0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_mem_weight_zero (U : X'.affineOpens) (hU : U ∈ gX'.St) (hUP : U.1 ≤ π' ⁻¹ᵁ V0') (b : Γ(T, V0')) :
    (π'.appLE V0' U.1 hUP).hom b ∈ gX'.wt U 0 := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.mem_weight_of_cover gX' hgX' hU _ 0 fun y hy => ?_
  obtain ⟨W1, hW1, hW1V, hyW1, hW1U, hb⟩ := hw0 y U hU hy (hUP hy)
  refine ⟨W1, hW1, hW1U, hyW1, ?_⟩
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact hb b

include hgX hHom hW

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_good_neighborhood (y : X') (hy : y ∈ hY ⁻¹ᵁ W.1 ⊓ π' ⁻¹ᵁ V0') (V' : X'.affineOpens) (hV' : V' ∈ gX'.St)
    (hyV : y ∈ V'.1) : ∃ W2 ∈ gX'.St, W2.1 ≤ hY ⁻¹ᵁ W.1 ⊓ π' ⁻¹ᵁ V0' ∧ y ∈ W2.1 ∧ W2.1 ≤ V'.1 := by
  obtain ⟨W1, hW1, hW1V0, hyW1, hW1V', -⟩ := hw0 y V' hV' hyV hy.2
  obtain ⟨W2, hW2, hyW2, hW2W1, hW2W⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage gX gX' hgX hgX' hY hHom y W hW hy.1 W1 hW1 hyW1
  exact ⟨W2, hW2, fun z hz => ⟨hW2W hz, hW1V0 (hW2W1 hz)⟩, hyW2, hW2W1.trans hW1V'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.mul_mem_weightSubgroup (l : ℤ) (a : Γ(X, W.1)) (ha : a ∈ gX.wt W l) (b : Γ(T, V0')) :
    (hY.appLE W.1 (hY ⁻¹ᵁ W.1 ⊓ π' ⁻¹ᵁ V0') inf_le_left).hom a *
      (π'.appLE V0' (hY ⁻¹ᵁ W.1 ⊓ π' ⁻¹ᵁ V0') inf_le_right).hom b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup gX' (hY ⁻¹ᵁ W.1 ⊓ π' ⁻¹ᵁ V0') l := by
  intro U hU hUP
  have := (hgX'.2.2.1 U hU).2
  rw [map_mul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have h1 := hHom.2 W hW U hU (hUP.trans inf_le_left) l a ha
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.appLE_mem_weight_zero hgX' hw0 U hU (hUP.trans inf_le_right) b
  have := SetLike.mul_mem_graded h1 h2
  rwa [add_zero] at this

end

section
variable {A : Type*} [AddCommGroup A] (𝒜 : ℤ → AddSubgroup A)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous (x : A) : Prop := ∃ (n : ℕ) (c : Fin n → A) (d : Fin n → ℤ), (∀ k, c k ∈ 𝒜 (d k)) ∧ x = ∑ k, c k

variable {𝒜}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜 0 := ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_of_mem {x : A} {l : ℤ} (hx : x ∈ 𝒜 l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜 x := ⟨1, fun _ => x, fun _ => l, fun _ => hx, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_add {x y : A} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜 x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜 y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜 (x + y) := by
  obtain ⟨n1, c1, d1, h1, rfl⟩ := hx
  obtain ⟨n2, c2, d2, h2, rfl⟩ := hy
  refine ⟨n1 + n2, Fin.append c1 c2, Fin.append d1 d2, fun k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left]; exact h1 i
    · simp only [Fin.append_right]; exact h2 i
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_sum {ι : Type*} (s : Finset ι) (F : ι → A) (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜 (F i)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜 (∑ i ∈ s, F i) :=
  Finset.sum_induction F (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.IsSumOfHomogeneous 𝒜) (fun _ _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_add) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.isSumOfHomogeneous_zero h

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.proj_addMonoidHom_comm {A B : Type*} [CommRing A] [CommRing B] (𝒜 : ℤ → AddSubgroup A) (ℬ : ℤ → AddSubgroup B)
    [GradedRing 𝒜] [GradedRing ℬ] (ψ : A →+ B) (hψ : ∀ m a, a ∈ 𝒜 m → ψ a ∈ ℬ m) (a : A) (l : ℤ) :
    GradedRing.proj ℬ l (ψ a) = ψ (GradedRing.proj 𝒜 l a) := by
  classical
  simp only [GradedRing.proj_apply]
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous x =>
    by_cases h : (‹ℤ›) = l
    · subst h
      rw [DirectSum.decompose_of_mem_same ℬ (hψ _ _ x.2), DirectSum.decompose_coe, DirectSum.of_eq_same]
    · rw [DirectSum.decompose_of_mem_ne ℬ (hψ _ _ x.2) h, DirectSum.decompose_of_mem_ne 𝒜 x.2 h, map_zero]
  | add x y hx hy => simp [DirectSum.decompose_add, hx, hy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.not_mem_basicOpen_sum {Y : Scheme.{u}} {U : Y.Opens} {ι : Type*} (s : Finset ι) (F : ι → Γ(Y, U)) (y : Y)
    (h : ∀ i ∈ s, y ∉ Y.basicOpen (F i)) : y ∉ Y.basicOpen (∑ i ∈ s, F i) :=
  Finset.sum_induction F (fun z => y ∉ Y.basicOpen z)
    (fun a b ha hb hab => (Y.basicOpen_add_le a b hab).elim ha hb) (by simp) h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.HomogeneousSums
