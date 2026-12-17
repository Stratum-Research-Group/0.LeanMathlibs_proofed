import Foliation.Curves.GlobalStep.KummerLocalFlatnessStatement
import Foliation.Curves.GlobalStep.IntegralClosureLocalization
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion
import Foliation.Algebra.IntegralClosureFinite
import Foliation.Compat.Algebra.LocalizationAndDomination
import Foliation.Curves.GlobalStep.CotangentNilpotenceSubalgebra
import Foliation.Curves.GlobalStep.KummerInertia

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification IsLocalRing

universe u

set_option linter.style.haveILetI false

theorem flat_of_essentiallyEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (h : Algebra.EssentiallyEtale A B) :
    Module.Flat A B := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := h
  haveI := hE
  haveI : Module.Flat E (Localization.AtPrime q) := IsLocalization.flat _ q.primeCompl
  haveI : Module.Flat A (Localization.AtPrime q) := Module.Flat.trans A E _
  exact Module.Flat.of_linearEquiv e.toLinearEquiv.symm

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem kummerNormalizationLocallyFlatUnramified : KummerNormalizationLocallyFlatUnramified.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ _ y hyl hyno hyic hyfr F m s G u hm hG hu hsup Ot OF hOt hOF M MF hM hMF _ _
  classical
  haveI := hM.isPrime
  have := perfectBaseField_of_charZero' k
  have hOtdef : Ot = integralClosureSubalgebra y L := SetLike.coe_injective (hOt.trans (coe_integralClosureSubalgebra y L).symm)
  have hOFdef : OF = integralClosureSubalgebra y F := SetLike.coe_injective (hOF.trans (coe_integralClosureSubalgebra y F).symm)
  subst hOtdef hOFdef
  set ι : F →ₐ[k] L := F.val.restrictScalars k with hι
  let incl : integralClosureSubalgebra y F →+* integralClosureSubalgebra y L :=
    { toFun := fun x => ⟨ι x, (mem_integralClosureSubalgebra_coe_iff y F (x : F)).2 x.2⟩
      map_one' := Subtype.ext (map_one ι), map_mul' := fun a b => Subtype.ext (map_mul ι (a : F) b),
      map_zero' := Subtype.ext (map_zero ι), map_add' := fun a b => Subtype.ext (map_add ι (a : F) b) }
  have hMFeq : MF = M.comap incl := Ideal.ext fun x => hMF x.1 x.2 _
  haveI hMFp : MF.IsPrime := hMFeq ▸ Ideal.comap_isPrime incl M
  have hAB : ∀ x ∈ localizationAt (integralClosureSubalgebra y F) MF, ι x ∈ localizationAt (integralClosureSubalgebra y L) M := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hMFp).1 hx
    have hb' : incl b ∉ M := fun h => hb (hMFeq ▸ h)
    rw [map_div₀, div_eq_mul_inv]
    exact (localizationAt _ M).mul_mem (mem_localizationAt_of_mem _ _ (incl a).2) (inv_mem_localizationAt _ M hb')
  let φ : localizationAt (integralClosureSubalgebra y F) MF →+* localizationAt (integralClosureSubalgebra y L) M :=
    { toFun := fun x => ⟨ι x, hAB x x.2⟩
      map_one' := Subtype.ext (map_one ι), map_mul' := fun a b => Subtype.ext (map_mul ι (a : F) b),
      map_zero' := Subtype.ext (map_zero ι), map_add' := fun a b => Subtype.ext (map_add ι (a : F) b) }
  have hφ : ∀ z, (φ z : L) = ((z : F) : L) := fun z => rfl
  have hlocφ : IsLocalHom φ := by
    refine ⟨fun x hx => ?_⟩
    rw [isUnit_iff_coe_ne_zero_and_inv_mem] at hx ⊢
    obtain ⟨hx0, hxi⟩ := hx
    have hx0' : (x : F) ≠ 0 := fun h => hx0 (by show ι (x : F) = 0; rw [h, map_zero])
    refine ⟨hx0', ?_⟩
    obtain ⟨a, b, hb, hab⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hMFp).1 x.2
    have hb0 : (b : F) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact MF.zero_mem)
    have ha0 : (a : F) ≠ 0 := fun h => hx0' (by rw [hab, h, zero_div])
    have haM : incl a ∉ M := by
      intro h
      rcases isNonunitIn_localizationAt_of_mem _ M hM.isPrime h with h' | h'
      · exact ha0 ((map_eq_zero_iff ι ι.injective).1 h')
      · apply h'
        have e : ((incl a : integralClosureSubalgebra y L) : L)⁻¹ = (φ x : L)⁻¹ * (ι b)⁻¹ := by
          show (ι a)⁻¹ = (ι (x : F))⁻¹ * (ι b)⁻¹
          rw [hab, map_div₀, inv_div, div_eq_mul_inv]
          have : ι (b : F) ≠ 0 := (map_ne_zero_iff ι ι.injective).2 hb0
          field_simp
        rw [e]
        have hb' : incl b ∉ M := fun h => hb (hMFeq ▸ h)
        exact (localizationAt _ M).mul_mem hxi (inv_mem_localizationAt _ M hb')
    have haMF : a ∉ MF := fun h => haM (by rw [hMFeq] at h; exact h)
    rw [hab, inv_div, div_eq_mul_inv]
    exact (localizationAt _ MF).mul_mem (mem_localizationAt_of_mem _ _ b.2) (inv_mem_localizationAt _ MF haMF)
  have hBase := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hle : integralClosureSubalgebra y F ≤ localizationAt (integralClosureSubalgebra y F) MF := fun x hx => mem_localizationAt_of_mem _ _ hx
  obtain ⟨p, hp, hpU, hAp, hlocA⟩ := hBase.atPrime hle ⟨MF, hMFp, rfl⟩
  letI iA : Algebra (integralClosureSubalgebra y F) (localizationAt (integralClosureSubalgebra y F) MF) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := hlocA
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hfin := Algebra.integralClosureFiniteCharZero y K L F
  haveI : IsNoetherianRing (Algebra.integralClosureIn y F) := IsNoetherianRing.of_finite y _
  let eqv : integralClosureSubalgebra y F ≃+* Algebra.integralClosureIn y F :=
    { toFun := fun x => ⟨ι x, Algebra.mem_integralClosureIn.2
        ⟨(mem_integralClosureSubalgebra y L).1 ((mem_integralClosureSubalgebra_coe_iff y F (x : F)).2 x.2), (x : F).2⟩⟩
      invFun := fun z => ⟨⟨z, (Algebra.mem_integralClosureIn.1 z.2).2⟩,
        (mem_integralClosureSubalgebra_coe_iff y F _).1 ((mem_integralClosureSubalgebra y L).2 (Algebra.mem_integralClosureIn.1 z.2).1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun a b => Subtype.ext (map_mul ι (a : F) b)
      map_add' := fun a b => Subtype.ext (map_add ι (a : F) b) }
  haveI hOFno : IsNoetherianRing (integralClosureSubalgebra y F) := isNoetherianRing_of_ringEquiv _ eqv.symm
  haveI hAno : IsNoetherianRing (localizationAt (integralClosureSubalgebra y F) MF) := IsLocalization.isNoetherianRing p.primeCompl _ hOFno
  have hfracA : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (localizationAt (integralClosureSubalgebra y F) MF) := fun x => by
    obtain ⟨a, b, ha, hb, hb0, hab⟩ := exists_mul_eq_of_integralClosureSubalgebra y F x
    exact ⟨a, mem_localizationAt_of_mem _ _ ha, b, mem_localizationAt_of_mem _ _ hb, hb0, by rw [← hab, mul_div_assoc, div_self hb0, mul_one]⟩
  haveI hAfr : IsFractionRing (localizationAt (integralClosureSubalgebra y F) MF) F := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hfracA
  letI iy : Algebra y (integralClosureSubalgebra y F) := (baseToIntegralClosure y (integralClosureSubalgebra y F) (coe_integralClosureSubalgebra y F)).toAlgebra
  haveI := algebra_isIntegral_baseToIntegralClosure y (integralClosureSubalgebra y F) (coe_integralClosureSubalgebra y F)
  haveI : IsScalarTower y (integralClosureSubalgebra y F) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (integralClosureSubalgebra y F) (localizationAt (integralClosureSubalgebra y F) MF) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hnormA : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (localizationAt (integralClosureSubalgebra y F) MF) := by
    intro x hx
    obtain ⟨⟨c, hc⟩, hcx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
    rw [Submonoid.mk_smul, Algebra.smul_def] at hcx
    have hcx' : IsIntegral y ((c : F) * x) := isIntegral_trans _ hcx
    have hmem : (c : F) * x ∈ integralClosureSubalgebra y F := (mem_integralClosureSubalgebra y F).2 hcx'
    have hcU : IsUnitIn (localizationAt _ MF) (c : F) := by
      by_contra h; exact hc ((hpU c).2 h)
    have : x = ((c : F) * x) * (c : F)⁻¹ := by field_simp [hcU.2.1]
    rw [this]; exact mul_mem (mem_localizationAt_of_mem _ _ hmem) hcU.2.2
  haveI hAic : IsIntegrallyClosed (localizationAt (integralClosureSubalgebra y F) MF) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isIntegrallyClosed_of_isNormal hAfr hnormA
  letI iAL : Algebra (localizationAt (integralClosureSubalgebra y F) MF) (localizationAt (integralClosureSubalgebra y L) M) := φ.toAlgebra
  haveI : IsLocalHom (algebraMap (localizationAt (integralClosureSubalgebra y F) MF) (localizationAt (integralClosureSubalgebra y L) M)) := hlocφ
  haveI : IsScalarTower (integralClosureSubalgebra y F) (localizationAt (integralClosureSubalgebra y F) MF) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower y (integralClosureSubalgebra y F) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hTB : ∀ x : L, IsIntegral (localizationAt (integralClosureSubalgebra y F) MF) x → x ∈ localizationAt (integralClosureSubalgebra y L) M := by
    intro x hx
    obtain ⟨⟨c, hc⟩, hcx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
    rw [Submonoid.mk_smul, Algebra.smul_def] at hcx
    have hcx' : IsIntegral y (ι c * x) := isIntegral_trans _ hcx
    have hmem : ι c * x ∈ integralClosureSubalgebra y L := (mem_integralClosureSubalgebra y L).2 hcx'
    have hcU : IsUnitIn (localizationAt _ MF) (c : F) := by
      by_contra h; exact hc ((hpU c).2 h)
    have hci : (ι c)⁻¹ ∈ localizationAt (integralClosureSubalgebra y L) M := by rw [← map_inv₀]; exact hAB _ hcU.2.2
    have hc0 : ι c ≠ 0 := (map_ne_zero_iff ι ι.injective).2 hcU.2.1
    have : x = (ι c * x) * (ι c)⁻¹ := by field_simp
    rw [this]; exact mul_mem (mem_localizationAt_of_mem _ _ hmem) hci
  have hnoeth := hAno
  haveI hAFL : IsScalarTower (localizationAt (integralClosureSubalgebra y F) MF) F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional F L := FiniteDimensional.right K F L
  haveI : IsGalois F L := IsGalois.tower_top_of_isGalois K F L
  let incl2 : integralClosure (localizationAt (integralClosureSubalgebra y F) MF) L →+* localizationAt (integralClosureSubalgebra y L) M :=
    { toFun := fun x => ⟨x, hTB x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let NN : Ideal (integralClosure (localizationAt (integralClosureSubalgebra y F) MF) L) := (maximalIdeal _).comap incl2
  haveI : NN.IsPrime := Ideal.comap_isPrime _ _
  have huB : ∀ j, u j ∈ localizationAt (integralClosureSubalgebra y L) M ∧ (u j)⁻¹ ∈ localizationAt (integralClosureSubalgebra y L) M ∧ u j ≠ 0 := by
    intro j
    obtain ⟨hGy, hG0, hGi⟩ := hG j
    have hu0 : u j ≠ 0 := fun h => hG0 (by
      have := hu j; rw [h, zero_pow hm.ne'] at this
      exact (map_eq_zero_iff _ (algebraMap K L).injective).1 this.symm)
    refine ⟨mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y L).2 (IsIntegral.of_pow hm ?_)),
      mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y L).2 (IsIntegral.of_pow hm ?_)), hu0⟩
    · rw [hu j]; exact isIntegral_algebraMap (x := (⟨G j, hGy⟩ : y))
    · rw [inv_pow, hu j, ← map_inv₀]; exact isIntegral_algebraMap (x := (⟨(G j)⁻¹, hGi⟩ : y))
  have huT' : ∀ j (z : L), z ^ m = algebraMap K L (G j) → IsIntegral (localizationAt (integralClosureSubalgebra y F) MF) z := by
    intro j z hz
    refine IsIntegral.of_pow hm ?_
    rw [hz]
    have hGA : (G j : K) ∈ y := (hG j).1
    have e : algebraMap K L (G j) = algebraMap (localizationAt (integralClosureSubalgebra y F) MF) L
        ⟨algebraMap K F (G j), mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y F).2 (isIntegral_algebraMap (x := (⟨G j, hGA⟩ : y))))⟩ :=
      rfl
    rw [e]; exact isIntegral_algebraMap
  have huT : ∀ j, IsIntegral (localizationAt (integralClosureSubalgebra y F) MF) (u j) := fun j => huT' j _ (hu j)
  have hI : ∀ σ : L ≃ₐ[F] L, σ ∈ (⊥ : Subgroup (L ≃ₐ[F] L)) ↔
      ∀ x y : integralClosure (localizationAt (integralClosureSubalgebra y F) MF) L, (y : L) = σ x → y - x ∈ NN := by
    intro σ
    rw [Subgroup.mem_bot]
    constructor
    · rintro rfl x y hxy
      have : y = x := Subtype.ext hxy
      rw [this, sub_self]; exact NN.zero_mem
    · intro h
      have hσT : ∀ j, IsIntegral (localizationAt (integralClosureSubalgebra y F) MF) (σ (u j)) := fun j => huT' j _ (by
        rw [← map_pow, hu j, IsScalarTower.algebraMap_apply K F L]; exact σ.commutes _)
      refine eq_one_of_mem_kummer_inertia F hm G u hu hsup (localizationAt (integralClosureSubalgebra y L) M) huB σ (fun j => hTB _ (hσT j)) fun j => ?_
      exact h ⟨u j, huT j⟩ ⟨σ (u j), hσT j⟩ rfl
  have hFU0 := (Algebra.unramifiedIffLeInertiaField (localizationAt (integralClosureSubalgebra y F) MF) F L NN ⊥ hI ⊤).1 (by simp)
  set T' := Algebra.integralClosureIn (localizationAt (integralClosureSubalgebra y F) MF) (⊤ : IntermediateField F L) with hT'
  have hT'le : T' ≤ integralClosure (localizationAt (integralClosureSubalgebra y F) MF) L := inf_le_left
  let ψ : T' →+* localizationAt (integralClosureSubalgebra y L) M := incl2.comp (Subalgebra.inclusion hT'le).toRingHom
  letI iTB : Algebra T' (localizationAt (integralClosureSubalgebra y L) M) := ψ.toAlgebra
  letI iyA : Algebra y (localizationAt (integralClosureSubalgebra y F) MF) :=
    ((Subalgebra.inclusion hle).toRingHom.comp (baseToIntegralClosure y (integralClosureSubalgebra y F) (coe_integralClosureSubalgebra y F))).toAlgebra
  haveI : IsScalarTower y (localizationAt (integralClosureSubalgebra y F) MF) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hlocB : IsLocalization (NN.comap (Subalgebra.inclusion hT'le)).primeCompl (localizationAt (integralClosureSubalgebra y L) M) := by
    refine ⟨fun t => ?_, fun z => ?_, fun {x₁ x₂} hxy => ?_⟩
    · have ht : ψ t ∉ maximalIdeal _ := t.2
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at ht
      exact ht
    · obtain ⟨a, b, hb, hz⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hM.isPrime).1 z.2
      have hint : ∀ c : integralClosureSubalgebra y L, (c : L) ∈ T' := fun c => Algebra.mem_integralClosureIn.2
        ⟨((mem_integralClosureSubalgebra y L).1 c.2).tower_top, IntermediateField.mem_top⟩
      have hbq : (⟨b, hint b⟩ : T') ∈ (NN.comap (Subalgebra.inclusion hT'le)).primeCompl := by
        show ψ ⟨b, hint b⟩ ∉ maximalIdeal _
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_coe_ne_zero_and_inv_mem]
        have hb0 : (b : L) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact M.zero_mem)
        exact ⟨hb0, inv_mem_localizationAt _ M hb⟩
      refine ⟨(⟨a, hint a⟩, ⟨⟨b, hint b⟩, hbq⟩), Subtype.ext ?_⟩
      have hb0 : (b : L) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact M.zero_mem)
      show (z : L) * b = a
      rw [hz]; field_simp
    · exact ⟨1, by rw [Submonoid.coe_one, one_mul, one_mul]; have h2 := congrArg Subtype.val hxy; exact Subtype.ext h2⟩
  haveI := hlocB
  haveI : IsScalarTower (localizationAt (integralClosureSubalgebra y F) MF) T' (localizationAt (integralClosureSubalgebra y L) M) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FormallyUnramified (localizationAt (integralClosureSubalgebra y F) MF)
      (Localization.AtPrime (NN.comap (Subalgebra.inclusion hT'le))) := hFU0
  haveI hFU : Algebra.FormallyUnramified (localizationAt (integralClosureSubalgebra y F) MF) (localizationAt (integralClosureSubalgebra y L) M) :=
    Algebra.FormallyUnramified.of_equiv ((IsLocalization.algEquiv (NN.comap (Subalgebra.inclusion hT'le)).primeCompl
      (Localization.AtPrime (NN.comap (Subalgebra.inclusion hT'le))) (localizationAt (integralClosureSubalgebra y L) M)).restrictScalars
        (localizationAt (integralClosureSubalgebra y F) MF))
  haveI hfinT : Module.Finite (localizationAt (integralClosureSubalgebra y F) MF) T' :=
    Algebra.integralClosureFiniteCharZero (localizationAt (integralClosureSubalgebra y F) MF) F L ⊤
  haveI : Algebra.EssFiniteType T' (localizationAt (integralClosureSubalgebra y L) M) :=
    Algebra.EssFiniteType.of_isLocalization _ (NN.comap (Subalgebra.inclusion hT'le)).primeCompl
  haveI : Algebra.EssFiniteType (localizationAt (integralClosureSubalgebra y F) MF) (localizationAt (integralClosureSubalgebra y L) M) :=
    Algebra.EssFiniteType.comp _ T' _
  have hinj : Function.Injective (algebraMap (localizationAt (integralClosureSubalgebra y F) MF) (localizationAt (integralClosureSubalgebra y L) M)) :=
    fun a b h => by have h2 := congrArg Subtype.val h; exact Subtype.ext (ι.injective h2)
  have hess := Algebra.unramifiedOverNormalIsEssentiallyEtale (localizationAt (integralClosureSubalgebra y F) MF) (localizationAt (integralClosureSubalgebra y L) M) hinj hlocφ
    inferInstance inferInstance
  haveI hfl : Module.Flat (localizationAt (integralClosureSubalgebra y F) MF) (localizationAt (integralClosureSubalgebra y L) M) := flat_of_essentiallyEtale hess
  have hmm := Algebra.FormallyUnramified.map_maximalIdeal (R := localizationAt (integralClosureSubalgebra y F) MF) (S := localizationAt (integralClosureSubalgebra y L) M)
  have hsep := (Algebra.FormallyUnramified.iff_map_maximalIdeal_eq (R := localizationAt (integralClosureSubalgebra y F) MF)
    (S := localizationAt (integralClosureSubalgebra y L) M)).1 hFU
  refine ⟨φ, hφ, hlocφ, hfl, hmm, fun _ => ?_⟩
  exact hsep.1.isAlgebraic

end Foliation.Curves.GlobalStep
