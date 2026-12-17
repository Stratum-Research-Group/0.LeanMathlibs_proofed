import Foliation.AllRanks.Local.GradedData.RationalChartPolynomialLocalization
import Foliation.Algebra.UnramifiedOverNormalEtale

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Curves.LocalToGlobal GradedData Foliation.AllRanks.Local.GradedData Algebra
open scoped TensorProduct

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kapF_eq {d : ℕ} {t : Fin d → E} {κ' : IntermediateField k E} (hF0 : Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t ≤ κ')
    (h4 : ∃ s : Finset E, κ' = IntermediateField.adjoin k ((s : Set E) ∪ Set.range t)) :
    ∃ S : Finset E, IntermediateField.extendScalars hF0 = IntermediateField.adjoin (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (S : Set E) ∧
      ∀ x ∈ S, x ∈ κ' := by
  obtain ⟨S, hS⟩ := h4
  refine ⟨S, ?_, fun x hx => by rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inl hx)⟩
  apply IntermediateField.restrictScalars_injective (K := k)
  rw [IntermediateField.extendScalars_restrictScalars, IntermediateField.restrictScalars_adjoin, hS]
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (hx | hx)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ hx))
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (hx | hx)
    · exact (IntermediateField.adjoin_le_iff.2 fun y hy =>
        IntermediateField.subset_adjoin _ _ (Or.inr hy)) hx
    · exact IntermediateField.subset_adjoin _ _ (Or.inl hx)

theorem kapF_finite {d : ℕ} {t : Fin d → E} {κ' : IntermediateField k E} (hF0 : Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t ≤ κ')
    (h3 : ∀ x ∈ κ', IsIntegral (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) x)
    (h4 : ∃ s : Finset E, κ' = IntermediateField.adjoin k ((s : Set E) ∪ Set.range t)) :
    FiniteDimensional (Foliation.AllRanks.Local.GradedData.rationalChartBaseField (k := k) t) (IntermediateField.extendScalars hF0) := by
  obtain ⟨S, hS, hSk⟩ := kapF_eq hF0 h4
  rw [hS]
  exact IntermediateField.finiteDimensional_adjoin fun x hx => h3 x (hSk x hx)

variable [CharZero k] {R : Subalgebra k E} {Pm : Set E} [IsLocalRing R]
  (hPm : ∀ r : R, r ∈ maximalIdeal R ↔ (r : E) ∈ Pm)
include hPm

theorem essentiallyEtale_localization_adjoin {F0 κ' : IntermediateField k E} (hF0 : F0 ≤ κ')
    [FiniteDimensional F0 (IntermediateField.extendScalars hF0)] {N : ℕ} (z : Fin N → E)
    (hQR : Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z ≤ R) (P : Subalgebra k E) (hPC : P ≤ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm)
    (hF0P : ∀ x ∈ F0, x ∈ P) (hzP : ∀ j, z j ∈ P) [IsNoetherianRing P] [IsIntegrallyClosed P]
    [IsLocalRing P] (hPloc : ∀ x ∈ P, x ∉ Pm → x⁻¹ ∈ P) :
    @EssentiallyEtale P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) _ _ (Subalgebra.inclusion hPC).toRingHom.toAlgebra := by
  classical
  haveI iCl : IsLocalRing (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := isLocalRing_localizationAt hPm hQR
  have hCR : localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm ≤ R := localizationAt_le_of_le hPm hQR
  have hPR : P ≤ R := hPC.trans hCR
  have hCinv : ∀ x ∈ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm, x ∉ Pm → x⁻¹ ∈ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm :=
    fun _ hx hxP => inv_mem_localizationAt hPm hQR hx hxP
  let f0 : F0 →+* P :=
    { toFun := fun x => ⟨x, hF0P x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI iFP : Algebra F0 P := f0.toAlgebra
  letI iPC : Algebra P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := (Subalgebra.inclusion hPC).toRingHom.toAlgebra
  letI iFC : Algebra F0 (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) :=
    ((algebraMap P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm)).comp (algebraMap F0 P)).toAlgebra
  haveI tFPC : IsScalarTower F0 P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero F0 := charZero_of_injective_algebraMap (algebraMap k F0).injective
  haveI : Algebra.IsSeparable F0 (IntermediateField.extendScalars hF0) := Algebra.IsSeparable.of_integral _ _
  haveI : Algebra.FormallyUnramified F0 (IntermediateField.extendScalars hF0) :=
    Algebra.FormallyUnramified.of_isSeparable _ _
  have hκC : ∀ x ∈ κ', x ∈ localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm := fun x hx => le_localizationAt hPm _ (Foliation.AllRanks.Local.GradedData.mem_restrictScalars_adjoin_of_mem κ' _ hx)
  let g : IntermediateField.extendScalars hF0 →ₐ[F0] localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm :=
    { toFun := fun x => ⟨x, hκC x ((IntermediateField.mem_extendScalars hF0).1 x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let φ : P ⊗[F0] IntermediateField.extendScalars hF0 →ₐ[P] localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm :=
    Algebra.TensorProduct.lift (Algebra.ofId P _) g (fun _ _ => Commute.all _ _)
  have hrange : ∀ (a : E) (ha : a ∈ Algebra.adjoin κ' (Set.range z)),
      (⟨a, le_localizationAt hPm (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) ha⟩ : localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) ∈ φ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine (AlgHom.mem_range φ).2 ⟨⟨z j, hzP j⟩ ⊗ₜ 1, ?_⟩
      rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, mul_one]
      rfl
    | algebraMap r =>
      refine (AlgHom.mem_range φ).2 ⟨1 ⊗ₜ ⟨(r : E), (IntermediateField.mem_extendScalars hF0).2 r.2⟩, ?_⟩
      rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, one_mul]
      rfl
    | add x y hx hy ihx ihy => exact φ.range.add_mem ihx ihy
    | mul x y hx hy ihx ihy => exact φ.range.mul_mem ihx ihy
  let B := φ.range
  let C := localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm
  letI : CommRing P := P.toCommRing
  letI : CommRing B := B.toCommRing
  letI : CommRing C := C.toCommRing
  let aPB : Algebra P B := B.algebra
  let aBC : Algebra B C := B.toAlgebra
  let aPC : Algebra P C := (Subalgebra.inclusion hPC).toRingHom.toAlgebra
  letI : @IsScalarTower P B C aPB.toSMul aBC.toSMul aPC.toSMul :=
    @IsScalarTower.of_algebraMap_eq P B C P.toCommSemiring B.toCommSemiring C.toSemiring
      aPB aBC aPC (fun _ => rfl)
  let M : Submonoid B :=
    { carrier := {b | (((b : localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm)) : E) ∉ Pm}
      one_mem' := one_not_mem_Pm hPm
      mul_mem' := fun {a b} ha hb => mul_not_mem_Pm hPm (hCR (a : localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm).2)
        (hCR (b : localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm).2) ha hb }
  have hloc : IsLocalization M (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := by
    refine ⟨fun y => ?_, fun w => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · exact (subalgebra_isUnit_iff_not_mem_Pm hPm hCR hCinv _).2 y.2
    · obtain ⟨a, ha, s, hs, hs1, hw⟩ := exists_div_of_mem_localizationAt hPm hQR w.2
      refine ⟨(⟨_, hrange a ha⟩, ⟨⟨_, hrange s hs⟩, hs1⟩), Subtype.ext ?_⟩
      show (w : E) * s = a
      rw [hw, div_mul_cancel₀ _ (ne_zero_of_not_mem_Pm hPm hs1)]
    · have : x = y := Subtype.ext hxy
      rw [this]
  have : Algebra.FormallyUnramified B (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.EssFiniteType B (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := Algebra.EssFiniteType.of_isLocalization _ M
  have : Algebra.FormallyUnramified P B :=
    Algebra.FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have : Algebra.EssFiniteType P B :=
    Algebra.EssFiniteType.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hU : Algebra.FormallyUnramified P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := Algebra.FormallyUnramified.comp P B _
  have hE : Algebra.EssFiniteType P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) := Algebra.EssFiniteType.comp P B _
  have hinj : Function.Injective (algebraMap P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm)) := Subalgebra.inclusion_injective _
  have hlh : IsLocalHom (algebraMap P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm)) :=
    subalgebra_inclusion_isLocalHom hPm hPC hPR hPloc hCR hCinv
  exact unramifiedOverNormalIsEssentiallyEtale P (localizationAt (Foliation.AllRanks.Local.GradedData.rationalChartPolynomialAlgebra κ' z) Pm) hinj hlh hE hU

end Foliation.AllRanks.Local.GradedData
