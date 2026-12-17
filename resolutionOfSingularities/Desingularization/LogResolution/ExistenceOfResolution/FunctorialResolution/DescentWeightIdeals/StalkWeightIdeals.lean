import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GluedIdealSheaf
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.StalkWeightIdeals
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

variable {Y : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.germ_mem_map_span_weight (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hg : g.IsGradedCover) (r : ℕ) (hr : 1 ≤ r)
    (hu : ∀ U ∈ g.St, ∃ v : Γ(Y, U.1)ˣ, (v : Γ(Y, U.1)) ∈ g.wt U (-(r : ℤ)))
    {U W : Y.affineOpens} (hU : U ∈ g.St) (hW : W ∈ g.St) (hWU : W.1 ≤ U.1) (l : ℤ) (x : Y) (hx : x ∈ W.1)
    (b : Γ(Y, W.1)) (hb : b ∈ g.wt W l) :
    Y.presheaf.germ W.1 x hx b ∈
      (Ideal.span (g.wt U l : Set Γ(Y, U.1))).map (Y.presheaf.germ U.1 x (hWU hx)).hom := by
  obtain ⟨-, -, hgr, hres, -⟩ := hg
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hgr U hU).1 (hgr U hU).2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt W) (hgr W hW).1 (hgr W hW).2
  have hφg : ∀ m a, a ∈ g.wt U m → (Y.presheaf.map (homOfLE hWU).op).hom a ∈ g.wt W m :=
    fun m a ha => hres U hU W hW hWU m a ha
  obtain ⟨f0, hf0W, hxf0⟩ := U.2.exists_basicOpen_le ⟨x, hx⟩ (hWU hx)
  have hlocf := U.2.isLocalization_basicOpen f0
  obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, ht⟩ := IsLocalization.surj (Submonoid.powers f0)
    ((Y.presheaf.map (homOfLE hf0W).op).hom b)
  simp only [RingHom.algebraMap_toAlgebra] at ht
  have hgerm : ∀ z (hz : z ∈ Y.basicOpen f0), Y.presheaf.germ W.1 z (hf0W hz) b *
      Y.presheaf.germ U.1 z (Y.basicOpen_le f0 hz) (f0 ^ n) = Y.presheaf.germ U.1 z (Y.basicOpen_le f0 hz) t := by
    intro z hz
    have := congrArg (fun s => Y.presheaf.germ (Y.basicOpen f0) z hz s) ht
    simp only [map_mul] at this
    rwa [Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply] at this
  obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_pow_mul_mem_of_germs_mem (𝒥 := fun _ => ⊥) W.2 (L := ⊥) (fun y hy => Ideal.map_bot)
    (b * (Y.presheaf.map (homOfLE hWU).op).hom (f0 ^ n) - (Y.presheaf.map (homOfLE hWU).op).hom t)
    ((Y.presheaf.map (homOfLE hWU).op).hom f0) (by
      intro z hz
      have hz' : z ∈ W.1 ⊓ Y.basicOpen f0 := by rw [← Scheme.basicOpen_res]; exact hz
      rw [Ideal.mem_bot, map_sub, map_mul, sub_eq_zero, Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply]
      exact hgerm z hz'.2)
  rw [Ideal.mem_bot, mul_sub, sub_eq_zero] at hk
  have hba : b * (Y.presheaf.map (homOfLE hWU).op).hom (f0 ^ (k + n)) =
      (Y.presheaf.map (homOfLE hWU).op).hom (f0 ^ k * t) := by
    rw [pow_add, map_mul, map_mul, map_pow, ← hk]; ring
  let P := Ideal.comap (Y.presheaf.germ U.1 x (hWU hx)).hom (IsLocalRing.maximalIdeal _)
  have hnP : ∀ d, d ∉ P ↔ IsUnit (Y.presheaf.germ U.1 x (hWU hx) d) := fun d => IsLocalRing.notMem_maximalIdeal
  obtain ⟨v, hv⟩ := hu U hU
  have hfP : f0 ^ (k + n) ∉ P :=
    (hnP _).2 (by rw [map_pow]; exact ((Y.mem_basicOpen f0 x (hWU hx)).1 hxf0).pow _)
  obtain ⟨a', ha', d, hdP, hbd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_homogeneous_fraction _ hφg P r hr v hv l b hb _ _ hfP hba
  have e : Y.presheaf.germ W.1 x hx b * Y.presheaf.germ U.1 x (hWU hx) d =
      Y.presheaf.germ U.1 x (hWU hx) a' := by
    have := congrArg (fun s => Y.presheaf.germ W.1 x hx s) hbd
    simp only [map_mul] at this
    rwa [Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply] at this
  have hu' := (hnP d).1 hdP
  have e2 : Y.presheaf.germ W.1 x hx b = Y.presheaf.germ U.1 x (hWU hx) a' * ↑hu'.unit⁻¹ := by
    rw [← e, mul_assoc, IsUnit.mul_val_inv, mul_one]
  rw [e2]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ha'))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_span_weight_eq_of_le (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hg : g.IsGradedCover) (r : ℕ) (hr : 1 ≤ r)
    (hu : ∀ U ∈ g.St, ∃ v : Γ(Y, U.1)ˣ, (v : Γ(Y, U.1)) ∈ g.wt U (-(r : ℤ)))
    {U W : Y.affineOpens} (hU : U ∈ g.St) (hW : W ∈ g.St) (hWU : W.1 ≤ U.1) (l : ℤ) (x : Y) (hx : x ∈ W.1) :
    (Ideal.span (g.wt U l : Set Γ(Y, U.1))).map (Y.presheaf.germ U.1 x (hWU hx)).hom =
      (Ideal.span (g.wt W l : Set Γ(Y, W.1))).map (Y.presheaf.germ W.1 x hx).hom := by
  apply le_antisymm
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    rw [← Y.presheaf.germ_res_apply (homOfLE hWU) x hx a]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (hg.2.2.2.1 U hU W hW hWU l a ha))
  · rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.germ_mem_map_span_weight g hg r hr hu hU hW hWU l x hx b hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_weight_ideal (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hg : g.IsGradedCover) (r : ℕ) (hr : 1 ≤ r)
    (hu : ∀ U ∈ g.St, ∃ v : Γ(Y, U.1)ˣ, (v : Γ(Y, U.1)) ∈ g.wt U (-(r : ℤ))) (l : ℤ) :
    ∃ I : Y.IdealSheafData, g.IsWeightIdeal l I := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.exists_idealSheaf_of_compatible_cover g.St (fun U => Ideal.span (g.wt U l : Set Γ(Y, U.1))) hg.1 ?_
  intro U hU U' hU' x hx hx'
  obtain ⟨W, hW, hxW, hWU, hWU'⟩ := hg.2.1 U hU U' hU' x hx hx'
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_span_weight_eq_of_le g hg r hr hu hU hW hWU l x hxW).trans
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.map_span_weight_eq_of_le g hg r hr hu hU' hW hWU' l x hxW).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.StalkWeightIdeals
