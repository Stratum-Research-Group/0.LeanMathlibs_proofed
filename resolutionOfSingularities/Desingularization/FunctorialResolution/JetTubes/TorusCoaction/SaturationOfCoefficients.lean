import Desingularization.FunctorialResolution.JetTubes.TorusCoaction.Saturation
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.JetTubes.TorusCoaction

open AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes.CharacterGradings

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {hρ : IsRepresentation S.ρ}
  {h : MvPolynomial (Fin S.L) k} {wh : CharacterLattice S.jetData.rank}
  {hwh : coactionPoly S hρ (MvPolynomial.rename Sum.inl h) = single wh (MvPolynomial.rename Sum.inl h)}
  {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
  (hst : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (y : S.DilatationPolynomialRing h →ₐ[k] Λ)
    (s : Fin (S.jetData.rank + 2) → Λˣ), MapsToLocallyClosed 𝔞 𝔟 (y : S.DilatationPolynomialRing h →+* Λ) ↔ MapsToLocallyClosed 𝔞 𝔟 (torusAction S hρ h hwh s y : S.DilatationPolynomialRing h →+* Λ))

include hst in
theorem coeff_coactionChart_mem_saturation (f : S.DilatationPolynomialRing h) (hf : f ∈ _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟) (l : CharacterLattice S.jetData.rank) :
    (coactionChart S hρ h hwh f).coeff l ∈ _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟 := by
  intro Λ _ _ _ y hy
  have hy' : MapsToLocallyClosed 𝔞 𝔟
      (((IsScalarTower.toAlgHom k Λ (MvPowerSeries (Fin (S.jetData.rank + 2)) Λ)).comp y :
        S.DilatationPolynomialRing h →ₐ[k] MvPowerSeries (Fin (S.jetData.rank + 2)) Λ) :
        S.DilatationPolynomialRing h →+* MvPowerSeries (Fin (S.jetData.rank + 2)) Λ) :=
    hy.comp (algebraMap Λ (MvPowerSeries (Fin (S.jetData.rank + 2)) Λ))
  have h0 := hf (MvPowerSeries (Fin (S.jetData.rank + 2)) Λ)
    (torusAction S hρ h hwh (oneAddXUnit Λ _)
      ((IsScalarTower.toAlgHom k Λ (MvPowerSeries (Fin (S.jetData.rank + 2)) Λ)).comp y))
    ((hst _ _ _).1 hy')
  rw [torusAction_apply] at h0
  have hmap : mapRingHom (Fin (S.jetData.rank + 2) → ℤ)
      (((IsScalarTower.toAlgHom k Λ (MvPowerSeries (Fin (S.jetData.rank + 2)) Λ)).comp y :
        S.DilatationPolynomialRing h →ₐ[k] MvPowerSeries (Fin (S.jetData.rank + 2)) Λ) :
        S.DilatationPolynomialRing h →+* MvPowerSeries (Fin (S.jetData.rank + 2)) Λ)
        (coactionChart S hρ h hwh f) =
      mapRingHom (Fin (S.jetData.rank + 2) → ℤ) (MvPowerSeries.C (σ := Fin (S.jetData.rank + 2)) (R := Λ))
        (mapRingHom (Fin (S.jetData.rank + 2) → ℤ) (y : S.DilatationPolynomialRing h →+* Λ)
          (coactionChart S hρ h hwh f)) := by
    ext l n
    simp only [coeff_mapRingHom]
    rfl
  rw [hmap] at h0
  have h1 := congrArg (fun F => F.coeff l) (eq_zero_of_evalUnits_oneAddX _ h0)
  simpa [coeff_mapRingHom] using h1

def quotientGenericPoint (P : Ideal (S.DilatationPolynomialRing h)) [P.IsPrime] : S.DilatationPolynomialRing h →ₐ[k] FractionRing (S.DilatationPolynomialRing h ⧸ P) :=
  (IsScalarTower.toAlgHom k (S.DilatationPolynomialRing h ⧸ P) (FractionRing (S.DilatationPolynomialRing h ⧸ P))).comp (Ideal.Quotient.mkₐ k P)

theorem quotientGenericPoint_eq_zero_iff (P : Ideal (S.DilatationPolynomialRing h)) [P.IsPrime] (x : S.DilatationPolynomialRing h) : quotientGenericPoint P x = 0 ↔ x ∈ P := by
  simp [quotientGenericPoint, Ideal.Quotient.eq_zero_iff_mem]

def varUnit (κ : Type u) [Field κ] (n : ℕ) (a : Fin n) : (FractionRing (MvPolynomial (Fin n) κ))ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin n) κ) _ (MvPolynomial.X a)) (algebraMap_X_ne_zero a)

abbrev toFractionRingPoint {κ : Type u} [Field κ] [Algebra k κ] (y : S.DilatationPolynomialRing h →ₐ[k] κ) :
    S.DilatationPolynomialRing h →ₐ[k] FractionRing (MvPolynomial (Fin (S.jetData.rank + 2)) κ) :=
  (IsScalarTower.toAlgHom k κ (FractionRing (MvPolynomial (Fin (S.jetData.rank + 2)) κ))).comp y

theorem torusAction_varUnit_apply {κ : Type u} [Field κ] [Algebra k κ] (y : S.DilatationPolynomialRing h →ₐ[k] κ) (g : S.DilatationPolynomialRing h) :
    torusAction S hρ h hwh (varUnit κ (S.jetData.rank + 2)) (toFractionRingPoint y) g =
      ∑ l ∈ (coactionChart S hρ h hwh g).coeff.support,
        algebraMap κ (FractionRing (MvPolynomial (Fin (S.jetData.rank + 2)) κ)) (y ((coactionChart S hρ h hwh g).coeff l)) *
          laurentMonomial (S.jetData.rank + 2) κ l := by
  rw [torusAction_apply, evalUnits_eq_sum]
  have hsub : (mapRingHom (Fin (S.jetData.rank + 2) → ℤ)
      ((toFractionRingPoint y : S.DilatationPolynomialRing h →ₐ[k] _) :
        S.DilatationPolynomialRing h →+* FractionRing (MvPolynomial (Fin (S.jetData.rank + 2)) κ))
      (coactionChart S hρ h hwh g)).coeff.support ⊆ (coactionChart S hρ h hwh g).coeff.support := by
    intro m hm
    rw [Finsupp.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [coeff_mapRingHom, h0, map_zero]
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [Finsupp.mem_support_iff, not_not] at hm
    rw [hm, zero_mul])]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_mapRingHom]
  congr 1
  rw [laurentMonomial, Units.coe_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  rfl

include hst in
theorem apply_coeff_coactionChart_eq_zero {κ : Type u} [Field κ] [Algebra k κ] (y : S.DilatationPolynomialRing h →ₐ[k] κ)
    (hy : ∀ x ∈ _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟 ⊔ 𝔟, y x = 0) (f : S.DilatationPolynomialRing h) (hf : f ∈ boundaryRadical 𝔞 𝔟) (l : CharacterLattice S.jetData.rank) :
    y ((coactionChart S hρ h hwh f).coeff l) = 0 := by
  have key := fun g => torusAction_varUnit_apply (hρ := hρ) (hwh := hwh) y g
  have hsat : ∀ g ∈ _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟,
      torusAction S hρ h hwh (varUnit κ (S.jetData.rank + 2)) (toFractionRingPoint y) g = 0 := by
    intro g hg
    rw [key]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hy _ (Ideal.mem_sup_left (coeff_coactionChart_mem_saturation hst g hg l)), map_zero, zero_mul]
  have hb : ∀ b ∈ 𝔟, torusAction S hρ h hwh (varUnit κ (S.jetData.rank + 2)) (toFractionRingPoint y) b = 0 := by
    intro b hb
    by_contra hzb
    have hm : MapsToLocallyClosed 𝔞 𝔟
        ((torusAction S hρ h hwh (varUnit κ (S.jetData.rank + 2)) (toFractionRingPoint y) :
          S.DilatationPolynomialRing h →ₐ[k] FractionRing (MvPolynomial (Fin (S.jetData.rank + 2)) κ)) :
          S.DilatationPolynomialRing h →+* FractionRing (MvPolynomial (Fin (S.jetData.rank + 2)) κ)) := by
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [RingHom.mem_ker]
        simpa using hsat a (le_saturation 𝔞 𝔟 ha)
      · exact (map_eq_top_iff_exists_isUnit _ 𝔟).2 ⟨b, hb, by simpa using hzb⟩
    have h0 := ((hst _ (toFractionRingPoint y) (varUnit κ (S.jetData.rank + 2))).2 hm).2
    obtain ⟨b', hb', hu⟩ := (map_eq_top_iff_exists_isUnit _ 𝔟).1 h0
    have hyb : y b' = 0 := hy b' (Ideal.mem_sup_right hb')
    simp [toFractionRingPoint, hyb] at hu
  have hker : _root_.Desingularization.FunctorialResolution.JetTubes.TorusCoaction.saturation 𝔞 𝔟 ⊔ 𝔟 ≤
      RingHom.ker (torusAction S hρ h hwh (varUnit κ (S.jetData.rank + 2)) (toFractionRingPoint y)) :=
    sup_le (fun g hg => by simpa using hsat g hg) (fun g hg => by simpa using hb g hg)
  have hf' : torusAction S hρ h hwh (varUnit κ (S.jetData.rank + 2)) (toFractionRingPoint y) f = 0 := by
    have h1 := Ideal.radical_mono hker (by exact hf)
    rw [(RingHom.ker_isPrime _).radical, RingHom.mem_ker] at h1
    simpa using h1
  rw [key] at hf'
  by_cases hl : l ∈ (coactionChart S hρ h hwh f).coeff.support
  · exact laurentMonomial_linearIndependent _ (fun l => y ((coactionChart S hρ h hwh f).coeff l)) hf' l hl
  · rw [Finsupp.mem_support_iff, not_not] at hl
    rw [hl, map_zero]

include hst in
theorem coeff_coactionChart_mem_boundaryRadical (f : S.DilatationPolynomialRing h) (hf : f ∈ boundaryRadical 𝔞 𝔟) (l : CharacterLattice S.jetData.rank) :
    (coactionChart S hρ h hwh f).coeff l ∈ boundaryRadical 𝔞 𝔟 := by
  unfold boundaryRadical at hf ⊢
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hP, hPp⟩
  have := hPp
  rw [← quotientGenericPoint_eq_zero_iff P]
  refine apply_coeff_coactionChart_eq_zero hst (quotientGenericPoint P) (fun x hx => ?_) f hf l
  rw [quotientGenericPoint_eq_zero_iff]
  exact hP hx

end Desingularization.FunctorialResolution.JetTubes.TorusCoaction
