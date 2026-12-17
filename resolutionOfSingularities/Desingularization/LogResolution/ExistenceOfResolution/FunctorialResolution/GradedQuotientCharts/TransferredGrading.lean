import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.TransferredGrading
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.mem_weight_of_local {X Y : Scheme.{u}} {gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X} {gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y} (hgX : gX.IsGradedCover) (hgY : gY.IsGradedCover) {f : Y ⟶ X}
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f) {W : X.affineOpens} (hW : W ∈ gX.St) (hinj : Function.Injective (f.app W.1))
    {t : Γ(X, W.1)} {l : ℤ}
    (hloc : ∀ y ∈ f ⁻¹ᵁ W.1, ∃ V ∈ gY.St, ∃ hV : V.1 ≤ f ⁻¹ᵁ W.1, y ∈ V.1 ∧
      Y.presheaf.map (homOfLE hV).op (f.app W.1 t) ∈ gY.wt V l) : t ∈ gX.wt W l := by
  classical
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gX.wt W) (hgX.2.2.1 W hW).1 (hgX.2.2.1 W hW).2
  have key : ∀ m, m ≠ l → (decompose (gX.wt W) t m : Γ(X, W.1)) = 0 := by
    intro m hm
    apply hinj
    rw [map_zero]
    apply TopCat.Presheaf.section_ext Y.sheaf
    intro y hy
    obtain ⟨V, hV, hVW, hyV, htV⟩ := hloc y hy
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (gY.wt V) (hgY.2.2.1 V hV).1 (hgY.2.2.1 V hV).2
    let ρ : Γ(X, W.1) →+* Γ(Y, V.1) := (Y.presheaf.map (homOfLE hVW).op).hom.comp (f.app W.1).hom
    have hρ : ∀ l', ∀ a ∈ gX.wt W l', ρ a ∈ gY.wt V l' := fun l' a ha => hf.2 W hW V hV hVW l' a ha
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.decompose_map_of_map_mem (gX.wt W) (gY.wt V) ρ hρ t m
    have h0 : (decompose (gY.wt V) (ρ t) m : Γ(Y, V.1)) = 0 := decompose_of_mem_ne (gY.wt V) htV hm.symm
    rw [h0] at h1
    change (Y.presheaf.germ _ y hy) _ = (Y.presheaf.germ _ y hy) 0
    rw [map_zero, ← Y.presheaf.germ_res_apply (homOfLE hVW) y hyV]
    change (Y.presheaf.germ V.1 y hyV) (ρ _) = 0
    rw [← h1, map_zero]
  rw [← DirectSum.sum_support_decompose (gX.wt W) t, Finset.sum_eq_single l]
  · exact SetLike.coe_mem _
  · intro m _ hm
    exact key m hm
  · intro hl
    rw [DFinsupp.notMem_support_iff] at hl
    rw [hl]
    simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_homogeneous_basicOpen {X : Scheme.{u}} {U V : X.affineOpens} (hVU : V.1 ≤ U.1) (𝒜 : ℤ → AddSubgroup Γ(X, U.1))
    (ℬ : ℤ → AddSubgroup Γ(X, V.1)) [GradedRing 𝒜] [GradedRing ℬ]
    (hρ : ∀ m a, a ∈ 𝒜 m → (X.presheaf.map (homOfLE hVU).op).hom a ∈ ℬ m) (x : X) (hx : x ∈ V.1) :
    ∃ (l : ℤ) (s : Γ(X, U.1)), s ∈ 𝒜 l ∧ x ∈ X.basicOpen s ∧ X.basicOpen s ≤ V.1 := by
  have hxU : x ∈ U.1 := hVU hx
  let P := U.2.primeIdealOf ⟨x, hxU⟩
  have hPx : U.2.fromSpec P = x := U.2.fromSpec_primeIdealOf _
  have hImg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage U.2 V.2 hVU P).mp (hPx ▸ hx)
  obtain ⟨l, s, hs, hsP, hD⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_in_image 𝒜 ℬ _ hρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.hasLocalSections_restrict U.2 V.2 hVU) P.asIdeal hImg
  refine ⟨l, s, hs, ?_, ?_⟩
  · rw [← hPx]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff U.2 s P).mpr hsP
  · intro y hy
    have hyU : y ∈ U.1 := X.basicOpen_le s hy
    have hPy : U.2.fromSpec (U.2.primeIdealOf ⟨y, hyU⟩) = y := U.2.fromSpec_primeIdealOf ⟨y, hyU⟩
    rw [← hPy] at hy ⊢
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage U.2 V.2 hVU _).mpr
      (hD _ (PrimeSpectrum.isPrime _) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff U.2 s _).mp hy))

section
variable {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (𝒜 : ℤ → AddSubgroup A)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading (m : ℤ) : AddSubgroup B := (𝒜 m).comap e.symm.toAddMonoidHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading_gradedMonoid [SetLike.GradedMonoid 𝒜] : SetLike.GradedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading e 𝒜) where
  one_mem := by
    show e.symm 1 ∈ 𝒜 0
    rw [map_one]; exact SetLike.GradedOne.one_mem
  mul_mem := fun i j a b ha hb => by
    show e.symm (a * b) ∈ 𝒜 (i + j)
    rw [map_mul]; exact SetLike.GradedMul.mul_mem ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading_isInternal (hi : DirectSum.IsInternal 𝒜) (hm : SetLike.GradedMonoid 𝒜) :
    DirectSum.IsInternal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.transferGrading e 𝒜) := by
  classical
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal 𝒜 hi hm
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.isInternal_of_iSupIndep _ ?_ ?_
  · have h1 := hi.addSubgroup_iSupIndep
    have h2 := h1.map_orderIso (AddEquiv.comapAddSubgroup e.symm.toAddEquiv)
    exact h2
  · intro b
    have hb : b = ∑ i ∈ (decompose 𝒜 (e.symm b)).support, e (decompose 𝒜 (e.symm b) i) := by
      rw [← map_sum, DirectSum.sum_support_decompose, RingEquiv.apply_symm_apply]
    rw [hb]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.mem_iSup_of_mem i ?_
    show e.symm (e _) ∈ 𝒜 i
    rw [RingEquiv.symm_apply_apply]; exact SetLike.coe_mem _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.TransferredGrading
