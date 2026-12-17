import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.CoactionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LaurentChartEvalCoords
import Mathlib.RingTheory.Localization.Away.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open AddMonoidAlgebra MvPolynomial
universe u

section
variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {S : Type*} [CommRing S]

noncomputable def singleAddHom (T : Type*) [CommRing T] (l : Γ) : T →+ AddMonoidAlgebra T Γ :=
  { toFun := single l, map_zero' := single_zero l, map_add' := single_add l }

variable (𝒜 : Γ → AddSubgroup S) [GradedRing 𝒜]

theorem singleAddHom_one : ((singleAddHom S (0 : Γ)).comp (𝒜 0).subtype) (@GradedMonoid.GOne.one Γ (fun i => ↥(𝒜 i)) _ _) = 1 := by
  show single (0 : Γ) (1 : S) = 1
  rfl

noncomputable def gradedCoaction : S →+* AddMonoidAlgebra S Γ :=
  (DirectSum.toSemiring (fun l => (singleAddHom S l).comp (𝒜 l).subtype) (singleAddHom_one 𝒜)
    (fun {i j} ai aj => by
      simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, singleAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        single_mul_single]
      rfl)).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

variable {𝒜}

theorem gradedCoaction_of_mem {l : Γ} {s : S} (hs : s ∈ 𝒜 l) : gradedCoaction 𝒜 s = single l s := by
  have e : (DirectSum.decomposeRingEquiv 𝒜) s = DirectSum.decompose 𝒜 s := rfl
  simp only [gradedCoaction, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e,
    DirectSum.decompose_of_mem 𝒜 hs]
  rw [DirectSum.toSemiring_of]
  rfl

theorem ringHom_ext_of_graded {X : Type*} [Semiring X] {f g : S →+* X} (h : ∀ l, ∀ s ∈ 𝒜 l, f s = g s) : f = g := by
  ext s
  refine DirectSum.Decomposition.inductionOn 𝒜 (motive := fun s => f s = g s) (by simp) ?_ ?_ s
  · intro l a
    exact h l a a.2
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

end

section
variable {S : Type u} [CommRing S] (e₁ e₂ : ℕ) (hs : S)

noncomputable def localizingElement : MvPolynomial (Fin (e₁ + e₂)) S := C hs * LaurentChartExtendedIdeal.unitVarsProd S e₁ e₂

abbrev AdjoinedLocalization := Localization.Away (localizingElement e₁ e₂ hs)

noncomputable def toAdjoinedLocalization : S →+* AdjoinedLocalization e₁ e₂ hs := (algebraMap (MvPolynomial (Fin (e₁ + e₂)) S) (AdjoinedLocalization e₁ e₂ hs)).comp C

noncomputable def adjoinedVar (i : Fin (e₁ + e₂)) : AdjoinedLocalization e₁ e₂ hs := algebraMap (MvPolynomial (Fin (e₁ + e₂)) S) (AdjoinedLocalization e₁ e₂ hs) (X i)

theorem algebraMap_localizingElement : algebraMap _ (AdjoinedLocalization e₁ e₂ hs) (localizingElement e₁ e₂ hs) = toAdjoinedLocalization e₁ e₂ hs hs * ∏ i : Fin e₁, adjoinedVar e₁ e₂ hs (Fin.castAdd e₂ i) := by
  simp only [localizingElement, LaurentChartExtendedIdeal.unitVarsProd, map_mul, map_prod, toAdjoinedLocalization, adjoinedVar, RingHom.comp_apply]

theorem isUnit_algebraMap_localizingElement : IsUnit (algebraMap _ (AdjoinedLocalization e₁ e₂ hs) (localizingElement e₁ e₂ hs)) := IsLocalization.Away.algebraMap_isUnit _

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
