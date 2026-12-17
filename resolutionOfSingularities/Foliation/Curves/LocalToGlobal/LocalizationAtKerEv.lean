import Foliation.Curves.LocalToGlobal.HenselizationLocalIndEtaleOverLocalization
import Foliation.Curves.LocalToGlobal.HenselianChartRings
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

set_option linter.style.haveILetI false

universe u

open Polynomial IsLocalRing

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting

theorem _root_.Foliation.Curves.LocalToGlobal.isLocalization_atPrime_of_units_of_fractions {H L : Type u} [CommRing H] [CommRing L] [Algebra H L] (q : Ideal H) [q.IsPrime]
    (hinj : Function.Injective (algebraMap H L))
    (hunit : ∀ b : H, b ∉ q → IsUnit (algebraMap H L b))
    (hsurj : ∀ z : L, ∃ a b : H, b ∉ q ∧ z * algebraMap H L b = algebraMap H L a) :
    IsLocalization.AtPrime L q := by
  rw [IsLocalization.AtPrime, isLocalization_iff]
  refine ⟨fun y => hunit y y.2, fun z => ?_, fun {x y} h => ⟨1, by rw [hinj h]⟩⟩
  obtain ⟨a, b, hb, e⟩ := hsurj z
  exact ⟨(a, ⟨b, hb⟩), e⟩

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

theorem _root_.Foliation.Curves.LocalToGlobal.localizationAt_mono {H1 H2 : Subalgebra k E} (h : H1 ≤ H2) (P : Set E) : Curves.LocalToGlobal.localizationAt H1 P ≤ Curves.LocalToGlobal.localizationAt H2 P := by
  apply Algebra.adjoin_mono
  rintro z ⟨a, ha, b, hb, hbP, rfl⟩
  exact ⟨a, h ha, b, h hb, hbP, rfl⟩

noncomputable def _root_.Foliation.Curves.LocalToGlobal.kerEvPrime (hS : S.IsStandard) (H : Subalgebra k E) (hHO : H ≤ S.strictHenselization) : Ideal H :=
  (RingHom.ker (evAlgHom hS).toRingHom).comap (Subalgebra.inclusion hHO).toRingHom

theorem _root_.Foliation.Curves.LocalToGlobal.mem_kerEvPrime (hS : S.IsStandard) {H : Subalgebra k E} (hHO : H ≤ S.strictHenselization) (h : H) :
    h ∈ Curves.LocalToGlobal.kerEvPrime hS H hHO ↔ S.residueEval h = 0 := Iff.rfl

instance _root_.Foliation.Curves.LocalToGlobal.kerEvPrime_isPrime (hS : S.IsStandard) (H : Subalgebra k E) (hHO : H ≤ S.strictHenselization) : (Curves.LocalToGlobal.kerEvPrime hS H hHO).IsPrime := by
  haveI : (RingHom.ker (evAlgHom hS).toRingHom).IsPrime := RingHom.ker_isPrime _
  exact Ideal.comap_isPrime _ _

theorem _root_.Foliation.Curves.LocalToGlobal.ev_ne_zero_of_isUnit_of_le_Osh (hS : S.IsStandard) {Q : Subalgebra k E} (hQO : Q ≤ S.strictHenselization) (x : Q) (hx : IsUnit x) :
    S.residueEval x ≠ 0 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have e1 := congrArg (fun z : Q => (z : E)) hy
  simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at e1
  intro h0
  have := hS.residueEval_mul _ (hQO x.2) _ (hQO y.2)
  rw [e1, ev_map_one hS, h0, zero_mul] at this
  exact one_ne_zero this

theorem _root_.Foliation.Curves.LocalToGlobal.isLocalization_atPrime_kerEvPrime_of_between (hS : S.IsStandard) {H L : Subalgebra k E} (hHO : H ≤ S.strictHenselization) (hHL : H ≤ L)
    (hLl : L ≤ Curves.LocalToGlobal.localizationAt H S.residueEvalKernel) (hinv : ∀ b ∈ H, S.residueEval b ≠ 0 → b⁻¹ ∈ L) :
    @IsLocalization.AtPrime H _ L _ (Subalgebra.inclusion hHL).toRingHom.toAlgebra (Curves.LocalToGlobal.kerEvPrime hS H hHO) _ := by
  letI : Algebra H L := (Subalgebra.inclusion hHL).toRingHom.toAlgebra
  refine Curves.LocalToGlobal.isLocalization_atPrime_of_units_of_fractions _ (fun x y h => Subtype.ext (congrArg (fun z : L => (z : E)) h)) (fun b hb => ?_)
    (fun z => ?_)
  · have hb0 : S.residueEval b ≠ 0 := hb
    have hbne : (b : E) ≠ 0 := by intro e; rw [e, ev_map_zero hS] at hb0; exact hb0 rfl
    refine IsUnit.of_mul_eq_one (⟨(b : E)⁻¹, hinv b b.2 hb0⟩ : L) (Subtype.ext ?_)
    show (b : E) * (b : E)⁻¹ = 1
    exact mul_inv_cancel₀ hbne
  · obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_div_of_mem_localizationAt hS hHO (hLl z.2)
    have hbne : b ≠ 0 := by intro e; rw [e, ev_map_zero hS] at hb0; exact hb0 rfl
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, Subtype.ext ?_⟩
    show (z : E) * b = a
    rw [e, div_mul_cancel₀ _ hbne]

theorem _root_.Foliation.Curves.LocalToGlobal.adjoin_coefficientFieldAndParams_eq_adjoin_coords_over_FTaField (hS : S.IsStandard) :
    ((Algebra.adjoin k S.coefficientFieldAndParams : Subalgebra k E) : Set E) =
      ((Algebra.adjoin (FTaField hS) (Set.range S.regularParams) : Subalgebra (FTaField hS) E) : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with hx | ⟨i, rfl⟩
      · have := (Algebra.adjoin (FTaField hS) (Set.range S.regularParams)).algebraMap_mem (⟨x, hx⟩ : FTaField hS)
        exact this
      · exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r =>
      have := (Algebra.adjoin (FTaField hS) (Set.range S.regularParams)).algebraMap_mem (algebraMap k (FTaField hS) r)
      rw [← IsScalarTower.algebraMap_apply] at this
      exact this
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    | algebraMap f => exact Algebra.subset_adjoin (Or.inl f.2)
    | add x y _ _ hx hy => exact (Algebra.adjoin k S.coefficientFieldAndParams).add_mem hx hy
    | mul x y _ _ hx hy => exact (Algebra.adjoin k S.coefficientFieldAndParams).mul_mem hx hy

theorem _root_.Foliation.Curves.LocalToGlobal.adjoin_coefficientFieldAndParams_isNoetherianRing (hS : S.IsStandard) : IsNoetherianRing (Algebra.adjoin k S.coefficientFieldAndParams) := by
  classical
  let D' : Subalgebra (FTaField hS) E := Algebra.adjoin (FTaField hS) (Set.range S.regularParams)
  haveI : Algebra.FiniteType (FTaField hS) D' := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨Finset.univ.image S.regularParams, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  haveI : IsNoetherianRing D' := Algebra.FiniteType.isNoetherianRing (FTaField hS) D'
  have hsub : (Algebra.adjoin k S.coefficientFieldAndParams).toSubring = D'.toSubring :=
    SetLike.ext' (Curves.LocalToGlobal.adjoin_coefficientFieldAndParams_eq_adjoin_coords_over_FTaField hS)
  exact isNoetherianRing_of_ringEquiv D' (RingEquiv.subringCongr hsub).symm

theorem _root_.Foliation.Curves.LocalToGlobal.localizationAt_adjoin_coefficientFieldAndParams_Pn_isNoetherianRing (hS : S.IsStandard) : IsNoetherianRing (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) := by
  have hDO := adjoin_coefficientFieldAndParams_le_Osh hS
  haveI := Curves.LocalToGlobal.adjoin_coefficientFieldAndParams_isNoetherianRing hS
  letI : Algebra (Algebra.adjoin k S.coefficientFieldAndParams) (Curves.LocalToGlobal.localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) :=
    (Subalgebra.inclusion (le_localizationAt hS _)).toRingHom.toAlgebra
  haveI hloc := Curves.LocalToGlobal.isLocalization_atPrime_kerEvPrime_of_between hS hDO (le_localizationAt hS _) le_rfl
    (fun b hb h0 => inv_mem_localizationAt hS hDO (le_localizationAt hS _ hb) h0)
  exact @IsLocalization.isNoetherianRing _ _ (Curves.LocalToGlobal.kerEvPrime hS _ hDO).primeCompl _ _ _ hloc inferInstance

end Foliation.CodimOne.CurvesInputs
