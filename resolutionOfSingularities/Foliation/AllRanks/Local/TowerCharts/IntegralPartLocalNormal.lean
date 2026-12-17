import Foliation.AllRanks.Local.TowerCharts.GaloisActionConclusion
import Foliation.CodimOne.Local.HenselizationAtOriginRegular
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular
import Foliation.Curves.LocalToGlobal.IntersectionWithSubfield

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem isRegularLocalRing_R [CharZero k] (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsRegularLocalRing C.R := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  let kapR : C.κ →+* C.R :=
    { toFun := fun c => ⟨c, hk c c.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  letI : Algebra C.κ C.R := kapR.toAlgebra
  haveI : CharZero C.κ := charZero_of_injective_algebraMap (algebraMap k C.κ).injective
  have hHA : CodimOne.Local.Statement.IsHenselizationAtOrigin C.κ C.R C.vars := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : C.R) = algebraMap C.κ C.R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : C.R →+* B => g z) this
  exact CodimOne.Local.isRegularLocalRing_of_isHenselizationAtOrigin C.vars hHA

theorem isIntegrallyClosed_R [CharZero k] (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsIntegrallyClosed C.R := by
  haveI := isRegularLocalRing_R hH
  exact Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing C.R

theorem isLocalRing_R (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsLocalRing C.R := by
  obtain ⟨-, hHL, -⟩ := hH
  exact hHL.toIsLocalRing

theorem mem_S_iff_mem_R_and_Ktil {z : E} : z ∈ C.S ↔ z ∈ C.R ∧ z ∈ C.chartGaloisExtension := Iff.rfl

theorem S_le_R : C.S ≤ C.R := inf_le_left

theorem A_le_R_of_isChart (hCh : C.IsChart) : D.A ≤ C.R := fun z hz => hCh.A_subset_R ⟨z, hz⟩

theorem mem_Ktil_of_mem_K {z : E} (hz : z ∈ D.K) : z ∈ C.chartGaloisExtension := C.chartGaloisExtension.algebraMap_mem ⟨z, hz⟩

theorem isUnit_S_iff_isUnit_R {z : E} (hz : z ∈ C.S) : IsUnit (⟨z, hz⟩ : C.S) ↔ IsUnit (⟨z, hz.1⟩ : C.R) := by
  constructor
  · intro h
    exact h.map (Subalgebra.inclusion (S_le_R (C := C)))
  · intro h
    obtain ⟨v, hv⟩ := h.exists_right_inv
    have hvE : z * (v : E) = 1 := congrArg Subtype.val hv
    have hz0 : z ≠ 0 := by rintro rfl; simp at hvE
    have hveq : (v : E) = z⁻¹ := eq_inv_of_mul_eq_one_right hvE
    have hvK : (v : E) ∈ C.chartGaloisExtension := by rw [hveq]; exact C.chartGaloisExtension.inv_mem hz.2
    exact IsUnit.of_mul_eq_one ⟨v, v.2, hvK⟩ (Subtype.ext hvE)

theorem isLocalRing_S (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsLocalRing C.S := by
  haveI := isLocalRing_R hH
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  have ha' : ¬ IsUnit (⟨a, a.2.1⟩ : C.R) := fun h => ha ((isUnit_S_iff_isUnit_R a.2).2 h)
  have hb' : ¬ IsUnit (⟨b, b.2.1⟩ : C.R) := fun h => hb ((isUnit_S_iff_isUnit_R b.2).2 h)
  intro hab
  have hab' : IsUnit (⟨((a + b : C.S) : E), (a + b).2.1⟩ : C.R) := (isUnit_S_iff_isUnit_R (a + b).2).1 hab
  have hsum : (⟨((a + b : C.S) : E), (a + b).2.1⟩ : C.R) = ⟨a, a.2.1⟩ + ⟨b, b.2.1⟩ := rfl
  rw [hsum] at hab'
  exact IsLocalRing.nonunits_add ha' hb' hab'

theorem inv_mem_S_of_isUnit_R {z : E} (hz : z ∈ C.S) (hu : IsUnit (⟨z, hz.1⟩ : C.R)) : z⁻¹ ∈ C.S := by
  obtain ⟨v, hv⟩ := ((isUnit_S_iff_isUnit_R hz).2 hu).exists_right_inv
  have hvE : z * (v : E) = 1 := congrArg Subtype.val hv
  have : (v : E) = z⁻¹ := eq_inv_of_mul_eq_one_right hvE
  rw [← this]; exact v.2

theorem exists_A_mul_isIntegral (hV : D.IsValidWithoutGoodOrDensity n ρ) (x : E) :
    ∃ d ∈ D.A, d ≠ 0 ∧ IsIntegral D.A (d * x) := by
  let φ : D.A →+* D.K :=
    { toFun := fun a => ⟨a, hV.A_subset_K a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra D.A D.K := φ.toAlgebra
  have hinj : Function.Injective (algebraMap D.A D.K) := fun a b h =>
    Subtype.ext (congrArg (fun z : D.K => (z : E)) h)
  haveI : FaithfulSMul D.A D.K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing D.A D.K := IsFractionRing.of_field D.A D.K (fun z => by
    obtain ⟨a, ha, b, hb, -, e⟩ := hV.K_eq_fractions (z : E) z.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [e]; rfl)
  haveI : IsScalarTower D.A D.K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := hV.isAlgebraic
  have hxK : IsAlgebraic D.K x := Algebra.IsAlgebraic.isAlgebraic x
  have hxA : IsAlgebraic D.A x := (IsFractionRing.isAlgebraic_iff D.A D.K E).2 hxK
  obtain ⟨y, hy0, hy⟩ := hxA.exists_integral_multiple
  refine ⟨y, y.2, fun h => hy0 (Subtype.ext h), ?_⟩
  have : y • x = (y : E) * x := rfl
  rwa [this] at hy

theorem mem_R_of_mem_Ktil_of_isIntegral [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {x : E} (hx : x ∈ C.chartGaloisExtension)
    (hi : IsIntegral D.A x) : x ∈ C.R := by
  obtain ⟨hCh, hA, hB, -, hS4⟩ := hR
  haveI := isIntegrallyClosed_R hCh.isHenselizationAtOrigin
  exact Curves.LocalToGlobal.mem_of_isIntegral_of_isIntegrallyClosed C.R (exists_div_R_of_mem_chartGaloisExtension hV hCh hA hB hS4 x hx) (isIntegral_of_subalgebra_le (A_le_R_of_isChart hCh) hi)

theorem mem_S_of_mem_Ktil_of_isIntegral [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {x : E} (hx : x ∈ C.chartGaloisExtension)
    (hi : IsIntegral D.A x) : x ∈ C.S := ⟨mem_R_of_mem_Ktil_of_isIntegral hV hR hx hi, hx⟩

theorem mem_S_of_mem_A [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {z : E} (hz : z ∈ D.A) : z ∈ C.S :=
  ⟨A_le_R_of_isChart hR.1 hz, mem_Ktil_of_mem_K (hV.A_subset_K hz)⟩

theorem exists_div_S_of_mem_Ktil [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) :
    ∀ x ∈ C.chartGaloisExtension, ∃ a ∈ C.S, ∃ b ∈ C.S, b ≠ 0 ∧ x = a / b := by
  intro x hx
  obtain ⟨d, hdA, hd0, hdi⟩ := exists_A_mul_isIntegral hV x
  have hdK : d ∈ C.chartGaloisExtension := mem_Ktil_of_mem_K (hV.A_subset_K hdA)
  refine ⟨d * x, mem_S_of_mem_Ktil_of_isIntegral hV hR (C.chartGaloisExtension.mul_mem hdK hx) hdi, d, mem_S_of_mem_A hV hR hdA, hd0, ?_⟩
  field_simp

theorem isIntegrallyClosed_S [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) : IsIntegrallyClosed C.S := by
  have hR' := hR
  obtain ⟨hCh, hA, hB, -, hS4⟩ := hR'
  haveI := isIntegrallyClosed_R hCh.isHenselizationAtOrigin
  exact Curves.LocalToGlobal.isIntegrallyClosed_inf_intermediateField C.R (C.chartGaloisExtension.restrictScalars k) (exists_div_R_of_mem_chartGaloisExtension hV hCh hA hB hS4)
    (exists_div_S_of_mem_Ktil hV hR)

end

end Foliation.AllRanks.Local.TowerCharts
