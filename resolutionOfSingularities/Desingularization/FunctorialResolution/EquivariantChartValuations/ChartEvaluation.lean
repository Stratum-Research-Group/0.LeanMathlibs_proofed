import Desingularization.FunctorialResolution.EquivariantChartValuations.InversePoints
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.EquivariantChartValuations

open Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.EquivariantResolution Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ] {r L : ℕ}

noncomputable def inverseCoordinates (G : Matrix (Fin r) (Fin r) (HahnRing κ)) (iu iv : HahnRing κ) : Coordinate r L → HahnRing κ
  | .linear a b => G⁻¹ a b
  | .firstTorus => iu
  | .secondTorus => iv
  | .translation _ => 0

def withTranslation (c0 : Coordinate r L → HahnRing κ) (tv : Fin L → HahnRing κ) : Coordinate r L → HahnRing κ
  | .linear a b => c0 (.linear a b)
  | .firstTorus => c0 .firstTorus
  | .secondTorus => c0 .secondTorus
  | .translation l => tv l

theorem exists_isInversePoint (ρ : LinearRepresentationData k r L) (cr : Coordinate r L → HahnRing κ)
    (hγ : IsUnit ((Matrix.of fun a b => cr (Coordinate.linear a b)).det * cr Coordinate.firstTorus * cr Coordinate.secondTorus)) : ∃ cl, IsInversePoint ρ cl cr := by
  have hγ1 := isUnit_of_mul_isUnit_left hγ
  have hM : IsUnit (Matrix.of fun a b => cr (Coordinate.linear a b)).det := isUnit_of_mul_isUnit_left hγ1
  have hu : IsUnit (cr Coordinate.firstTorus) := isUnit_of_mul_isUnit_right hγ1
  have hv : IsUnit (cr Coordinate.secondTorus) := isUnit_of_mul_isUnit_right hγ
  set M := Matrix.of fun a b => cr (Coordinate.linear a b) with hMdef
  set c0 : Coordinate r L → HahnRing κ := inverseCoordinates (L := L) M (↑hu.unit⁻¹) (↑hv.unit⁻¹) with hc0
  have hD : IsUnit ((Matrix.of fun a b => c0 (Coordinate.linear a b)).det * c0 Coordinate.firstTorus * c0 Coordinate.secondTorus) := by
    have e : (Matrix.of fun a b => c0 (Coordinate.linear a b)) = M⁻¹ := rfl
    rw [e]
    exact ((Matrix.isUnit_nonsing_inv_det M hM).mul (Units.isUnit _)).mul (Units.isUnit _)
  set D := (Matrix.of fun a b => c0 (Coordinate.linear a b)).det * c0 Coordinate.firstTorus * c0 Coordinate.secondTorus with hDdef
  let tv : Fin L → HahnRing κ := fun l =>
    -(∑ m, eval₂Hom (algebraMap k (HahnRing κ)) c0 (ρ.matrix l m) * cr (Coordinate.translation m)) * (↑hD.unit⁻¹ : HahnRing κ) ^ ρ.determinantExponent
  refine ⟨withTranslation c0 tv, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul M hM) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  · exact IsUnit.val_inv_mul hu
  · exact IsUnit.val_inv_mul hv
  · exact hD
  · intro l
    have hsum : ∀ m, eval₂Hom (algebraMap k (HahnRing κ)) (withTranslation c0 tv) (ρ.matrix l m) =
        eval₂Hom (algebraMap k (HahnRing κ)) c0 (ρ.matrix l m) := by
      intro m
      refine MvPolynomial.hom_congr_vars ?_ ?_ rfl
      · ext x
        simp
      · intro i hi _
        cases i with
        | translation j => exact absurd rfl (ρ.vars_ne_translation l m _ hi j)
        | _ => simp [withTranslation]
    have hw : (↑hD.unit⁻¹ : HahnRing κ) ^ ρ.determinantExponent * D ^ ρ.determinantExponent = 1 := by
      rw [← mul_pow, IsUnit.val_inv_mul, one_pow]
    show tv l * D ^ ρ.determinantExponent + _ = 0
    simp only [hsum]
    linear_combination (-(∑ m, eval₂Hom (algebraMap k (HahnRing κ)) c0 (ρ.matrix l m) * cr (Coordinate.translation m))) * hw

section
variable {A : Subalgebra k K} {hh : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

noncomputable def evalFromChart (ev : localizedCoordinateRing r L A hh →ₐ[k] HahnRing κ) : MvPolynomial (Coordinate r L) A →+* HahnRing κ :=
  ev.toRingHom.comp ((Desingularization.Functorial.StableCharts.toFunctionField r L A).codRestrict (localizedCoordinateRing r L A hh) (fun P => Desingularization.Functorial.StableCharts.mem_away_of_mem A hh (Desingularization.Functorial.StableCharts.toFunctionField_mem A P)))

theorem evalFromChart_apply (ev : localizedCoordinateRing r L A hh →ₐ[k] HahnRing κ) (P : MvPolynomial (Coordinate r L) A) :
    evalFromChart ev P = ev ⟨Desingularization.Functorial.StableCharts.toFunctionField r L A P, Desingularization.Functorial.StableCharts.mem_away_of_mem A hh (Desingularization.Functorial.StableCharts.toFunctionField_mem A P)⟩ := rfl

theorem evalFromChart_C (ev : localizedCoordinateRing r L A hh →ₐ[k] HahnRing κ) (y : A →ₐ[k] HahnRing κ)
    (hev : ∀ (a : A) (ha : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a ∈ localizedCoordinateRing r L A hh), ev ⟨_, ha⟩ = y a) (a : A) :
    evalFromChart ev (C a) = y a := by
  have e : Desingularization.Functorial.StableCharts.toFunctionField r L A (C a) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (a : K) := by
    simp only [Desingularization.Functorial.StableCharts.toFunctionField, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.map_C]
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K), MvPolynomial.algebraMap_eq]
    rfl
  have hm : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (a : K) ∈ localizedCoordinateRing r L A hh :=
    e ▸ Desingularization.Functorial.StableCharts.mem_away_of_mem A hh (Desingularization.Functorial.StableCharts.toFunctionField_mem A (C a))
  rw [evalFromChart_apply, ← hev a hm]
  exact congrArg ev (Subtype.ext e)

theorem isUnit_evalFromChart (ev : localizedCoordinateRing r L A hh →ₐ[k] HahnRing κ) {Q : MvPolynomial (Coordinate r L) A} (hQ : Desingularization.Functorial.StableCharts.toFunctionField r L A Q ≠ 0)
    (hQi : (Desingularization.Functorial.StableCharts.toFunctionField r L A Q)⁻¹ ∈ localizedCoordinateRing r L A hh) : IsUnit (evalFromChart ev Q) := by
  have hm := Desingularization.Functorial.StableCharts.mem_away_of_mem A hh (Desingularization.Functorial.StableCharts.toFunctionField_mem A Q)
  have e : (⟨Desingularization.Functorial.StableCharts.toFunctionField r L A Q, hm⟩ * ⟨_, hQi⟩ : localizedCoordinateRing r L A hh) = 1 :=
    Subtype.ext (mul_inv_cancel₀ hQ)
  have h : evalFromChart ev Q * ev ⟨_, hQi⟩ = 1 := by
    rw [evalFromChart_apply, ← map_mul, e, map_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, h⟩

theorem isUnit_evalFromChart_det (ev : localizedCoordinateRing r L A hh →ₐ[k] HahnRing κ) : IsUnit (evalFromChart ev (determinant r L A)) := by
  refine isUnit_evalFromChart ev ?_ ?_
  · rw [Desingularization.Functorial.StableCharts.toFunctionField_det]
    exact Desingularization.Functorial.StableCharts.det_ne_zero K
  · exact Desingularization.Functorial.StableCharts.mem_away_of_mem A hh (Desingularization.Functorial.StableCharts.det_inv_mem A)

theorem hasRegularValue_evalFromChart (ev : localizedCoordinateRing r L A hh →ₐ[k] HahnRing κ) (hhm : hh ∈ coordinateRing r L A) {F : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hF : F ∈ localizedCoordinateRing r L A hh) :
    HasRegularValue A (evalFromChart ev) F (ev ⟨F, hF⟩) := by
  obtain ⟨s, hs0, hsi, hden⟩ := Desingularization.Functorial.StableCharts.exists_common_denominator A hhm
  obtain ⟨P, N, hPN⟩ := hden F hF
  have hsm := Desingularization.Functorial.StableCharts.mem_away_of_mem A hh (Desingularization.Functorial.StableCharts.toFunctionField_mem A s)
  have hPm := Desingularization.Functorial.StableCharts.mem_away_of_mem A hh (Desingularization.Functorial.StableCharts.toFunctionField_mem A P)
  refine ⟨P, s ^ N, ?_, by rw [map_pow]; exact (isUnit_evalFromChart ev hs0 hsi).pow N, ?_⟩
  · rw [← embed_eq_embedPolynomials, map_pow]
    exact hPN
  · have e : (⟨Desingularization.Functorial.StableCharts.toFunctionField r L A P, hPm⟩ : localizedCoordinateRing r L A hh) = ⟨F, hF⟩ * ⟨_, hsm⟩ ^ N :=
      Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_pow]; exact hPN.symm)
    rw [map_pow, evalFromChart_apply, evalFromChart_apply, e, map_mul, map_pow]

end

section
variable {A : Subalgebra k K} (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (E : MvPolynomial (Coordinate r L ⊕ Coordinate r L) A →+* HahnRing κ)

def regularValueSubalgebra (hAlg : ∀ c : k, ∃ v, HasRegularValue A E (extendAction α (α (algebraMap k K c))) v) : Subalgebra k K where
  carrier := {u | ∃ v, HasRegularValue A E (extendAction α (α u)) v}
  mul_mem' := by
    rintro a b ⟨v, hv⟩ ⟨v', hv'⟩
    exact ⟨v * v', by rw [map_mul, map_mul]; exact hv.mul hv'⟩
  one_mem' := ⟨1, by rw [map_one, map_one]; exact hasRegularValue_one⟩
  add_mem' := by
    rintro a b ⟨v, hv⟩ ⟨v', hv'⟩
    exact ⟨v + v', by rw [map_add, map_add]; exact hv.add hv'⟩
  zero_mem' := ⟨0, by rw [map_zero, map_zero]; exact hasRegularValue_zero⟩
  algebraMap_mem' := hAlg

theorem isUnitIn_regularValueSubalgebra_of_isUnit (hAlg : ∀ c : k, ∃ v, HasRegularValue A E (extendAction α (α (algebraMap k K c))) v) {x : K} {v : HahnRing κ}
    (hv : HasRegularValue A E (extendAction α (α x)) v) (hu : IsUnit v) : _root_.Desingularization.LogRegularModels.IsUnitIn (regularValueSubalgebra α E hAlg) x := by
  obtain ⟨v', hv'⟩ : ∃ v', HasRegularValue A E (extendAction α (α x⁻¹)) v' := by
    refine ⟨(↑hu.unit⁻¹ : HahnRing κ), ?_⟩
    rw [map_inv₀, map_inv₀]
    exact hv.inv hu
  refine ⟨⟨v, hv⟩, ?_, ⟨v', hv'⟩⟩
  rintro rfl
  rw [map_zero, map_zero] at hv
  exact hv.ne_zero hu rfl

theorem regularValueSubalgebra_isLocalSubalgebra (hAlg : ∀ c : k, ∃ v, HasRegularValue A E (extendAction α (α (algebraMap k K c))) v) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (regularValueSubalgebra α E hAlg) := by
  intro x hx
  obtain ⟨v, hv⟩ := hx
  by_cases hu : IsUnit v
  · exact Or.inl (isUnitIn_regularValueSubalgebra_of_isUnit α E hAlg hv hu)
  · refine Or.inr (isUnitIn_regularValueSubalgebra_of_isUnit α E hAlg (v := 1 - v) ?_ (isUnit_one_sub_of_not_isUnit hu))
    rw [map_sub, map_sub, map_one, map_one, sub_eq_add_neg, sub_eq_add_neg]
    exact hasRegularValue_one.add hv.neg

end

end Desingularization.FunctorialResolution.EquivariantChartValuations
