import Foliation.AllRanks.Global.LocalGoodness.DivisorialValuationExtension
import Foliation.AllRanks.Global.LocalGoodness.ValuationSubringExtension
import Foliation.AllRanks.Global.LocalGoodness.GoodStarEtaleDescent
import Foliation.Curves.GlobalStep.DiscreteValuationSubalgebra
import Foliation.Curves.GlobalStep.NormalisedValuationOfDVR

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.LocalGoodness

open IsLocalRing

universe u

theorem addValuation_zpow_eq {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ)) (x : F) (a : ℤ)
    (hx : v x = (a : WithTop ℤ)) (n : ℤ) : v (x ^ n) = ((n * a : ℤ) : WithTop ℤ) := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
  | negSucc m =>
    rw [zpow_negSucc, AddValuation.map_inv, AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul]
    show ((-(((m + 1 : ℕ) : ℤ) * a) : ℤ) : WithTop ℤ) = _
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem nsmul_top_withTop {n : ℕ} (hn : 0 < n) : n • (⊤ : WithTop ℤ) = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [succ_nsmul, WithTop.add_top]

section Abs

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def valuationSubalgebraOfField (μ : AddValuation K (WithTop ℤ)) (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) :
    Subalgebra k K where
  carrier := {x | 0 ≤ μ x}
  mul_mem' {a b} ha hb := by
    show 0 ≤ μ (a * b)
    rw [AddValuation.map_mul]; exact add_nonneg ha hb
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (AddValuation.map_add μ a b)
  algebraMap_mem' c := by
    show 0 ≤ μ (algebraMap k K c)
    by_cases hc : c = 0
    · rw [hc, map_zero, AddValuation.map_zero]; exact le_top
    · rw [hk c hc]

theorem addValuation_inv_nonneg_of_not_nonneg (μ : AddValuation K (WithTop ℤ)) {z : K} (hz : ¬ 0 ≤ μ z) : 0 ≤ μ z⁻¹ := by
  have hz0 : z ≠ 0 := by
    rintro rfl; exact hz (by rw [AddValuation.map_zero]; exact le_top)
  obtain ⟨a, ha⟩ := Curves.GlobalStep.val_exists_intCast_of_ne_zero μ z hz0
  rw [ha] at hz
  have ha' : a < 0 := by
    by_contra h; push Not at h; exact hz (WithTop.coe_le_coe.2 h)
  rw [AddValuation.map_inv, ha]
  show ((0 : ℤ) : WithTop ℤ) ≤ ((-a : ℤ) : WithTop ℤ)
  exact WithTop.coe_le_coe.2 (by omega)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem exists_normalized_valuation_of_valuationSubring_over [CharZero k] [FiniteDimensional K L] (μ : AddValuation K (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k K c) = 0) (s : K) (hs : μ s = 1) (V : ValuationSubring L)
    (hV : ∀ x : K, algebraMap K L x ∈ V ↔ 0 ≤ μ x) :
    ∃ ν : AddValuation L (WithTop ℤ), (∀ z : ℤ, ∃ f : L, ν f = (z : WithTop ℤ)) ∧
      (∀ y : L, y ∈ V ↔ 0 ≤ ν y) ∧ ∃ e : ℕ, 0 < e ∧ ∀ x : K, ν (algebraMap K L x) = e • μ x := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let W := valuationSubalgebraOfField μ hk
  have hWmem : ∀ x : K, x ∈ W ↔ x ∈ (⊤ : IntermediateField k K) ∧ 0 ≤ μ x :=
    fun x => ⟨fun h => ⟨IntermediateField.mem_top, h⟩, fun h => h.2⟩
  haveI : IsDiscreteValuationRing W := Curves.GlobalStep.valSubalgebra_isDiscreteValuationRing μ s hs ⊤ IntermediateField.mem_top W hWmem
  haveI : FaithfulSMul W K := (faithfulSMul_iff_algebraMap_injective W K).2 Subtype.val_injective
  haveI : IsFractionRing W K := IsFractionRing.of_field W K (fun z => by
    by_cases hz : 0 ≤ μ z
    · exact ⟨⟨z, hz⟩, 1, by simp⟩
    · exact ⟨1, ⟨z⁻¹, addValuation_inv_nonneg_of_not_nonneg μ hz⟩, by simp⟩)
  haveI hDed : IsDedekindDomain (integralClosure W L) := integralClosure.isDedekindDomain W K L
  haveI hfrOt : IsFractionRing (integralClosure W L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension W K L (integralClosure W L)

  have hVmax := V.isMax_toLocalSubring
  let φ : W →+* V.toLocalSubring.toSubring :=
    ((algebraMap K L).comp (algebraMap W K)).codRestrict V.toLocalSubring.toSubring (fun w => (hV w).2 w.2)
  have hOtV : ∀ y ∈ integralClosure W L, y ∈ V := by
    intro y hy
    have hyW : IsIntegral W y := hy
    have h1 : IsIntegral V.toLocalSubring.toSubring ((RingHom.id L) y) :=
      IsIntegral.map_of_comp_eq φ (RingHom.id L) (by ext w; rfl) hyW
    exact LocalSubring.mem_of_isMax_of_isIntegral hVmax h1
  let OtS : Subring L := (integralClosure W L).toSubring
  have hOtS : OtS ≤ V.toSubring := fun y hy => hOtV y hy
  haveI hVloc : IsLocalRing V.toSubring := V.toLocalSubring.isLocalRing
  let M : Ideal OtS := (maximalIdeal V.toSubring).comap (Subring.inclusion hOtS)
  haveI hMp : M.IsPrime := by
    show (Ideal.comap (Subring.inclusion hOtS) (maximalIdeal V.toSubring)).IsPrime
    exact Ideal.comap_isPrime _ _
  haveI : IsDedekindDomain OtS := hDed

  have hs0 : s ≠ 0 := Curves.GlobalStep.ne_zero_of_val_eq_one μ s hs
  have hsW : s ∈ W := show 0 ≤ μ s by rw [hs]; exact WithTop.coe_le_coe.2 zero_le_one
  have hsOt : algebraMap K L s ∈ integralClosure W L := isIntegral_algebraMap (R := W) (x := (⟨s, hsW⟩ : W))
  have hneg : ¬ (0 : WithTop ℤ) ≤ -1 := by
    show ¬ ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ)
    rw [WithTop.coe_le_coe]; omega
  have hsM : (⟨algebraMap K L s, hsOt⟩ : OtS) ∈ M := by
    show Subring.inclusion hOtS ⟨_, hsOt⟩ ∈ maximalIdeal V.toSubring
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : (algebraMap K L s) * (w : L) = 1 := congrArg Subtype.val hw
    have hinv : (algebraMap K L s⁻¹) ∈ V := by
      rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hw']; exact w.2
    rw [hV, AddValuation.map_inv, hs] at hinv
    exact hneg hinv
  have hM0 : M ≠ ⊥ := by
    intro h
    have h1 : (⟨algebraMap K L s, hsOt⟩ : OtS) ∈ (⊥ : Ideal OtS) := h ▸ hsM
    have h2 : algebraMap K L s = 0 := congrArg Subtype.val ((Ideal.mem_bot).1 h1)
    exact hs0 ((map_eq_zero _).1 h2)

  let R := LocalSubring.ofPrime OtS M
  haveI hRdvr : IsDiscreteValuationRing R.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := OtS) (hP := hM0) (Aₘ := R.toSubring)
  have hRV : R.toSubring ≤ V.toSubring := by
    intro y hy
    obtain ⟨a, b, hb, hab⟩ := exists_mul_eq_of_mem_localSubring_ofPrime OtS M hy
    have hbu : IsUnit (Subring.inclusion hOtS b) := by
      by_contra hnu
      exact hb (show Subring.inclusion hOtS b ∈ maximalIdeal V.toSubring from (IsLocalRing.mem_maximalIdeal _).2 hnu)
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv'.1 hbu
    have hw' : (w : L) * (b : L) = 1 := congrArg Subtype.val hw
    have hy' : y = (w : L) * (a : L) := by
      rw [hab, ← mul_assoc, hw', one_mul]
    rw [hy']
    exact V.toSubring.mul_mem w.2 (hOtS a.2)
  have hloc : IsLocalHom (Subring.inclusion hRV) := by
    refine ((IsLocalRing.local_hom_TFAE (Subring.inclusion hRV)).out 4 1).mp ?_
    conv_lhs => rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M R.toSubring]
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact hx
  have hRval : ∀ x : L, x ∈ R.toSubring ∨ x⁻¹ ∈ R.toSubring := by
    intro x
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := integralClosure W L) x
    have hb0 : (b : L) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    let a' : R.toSubring := ⟨a, LocalSubring.le_ofPrime OtS M a.2⟩
    let b' : R.toSubring := ⟨b, LocalSubring.le_ofPrime OtS M b.2⟩
    have hab' : x = (a : L) / (b : L) := hab.symm
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond a' b'
    · have hc' : (a : L) * (c : L) = (b : L) := congrArg Subtype.val hc
      have ha0 : (a : L) ≠ 0 := fun h0 => hb0 (by rw [← hc', h0, zero_mul])
      right
      have : x⁻¹ = (c : L) := by
        rw [hab', inv_div, ← hc']; field_simp
      rw [this]; exact c.2
    · have hc' : (b : L) * (c : L) = (a : L) := congrArg Subtype.val hc
      left
      have : x = (c : L) := by
        rw [hab', ← hc']; field_simp
      rw [this]; exact c.2
  let B : ValuationSubring L := { R.toSubring with mem_or_inv_mem' := hRval }
  have hRmax : IsMax R := LocalSubring.isMax_iff.2 ⟨B, LocalSubring.toSubring_injective rfl⟩
  have hRVeq : R = V.toLocalSubring := hRmax.eq_of_le (LocalSubring.le_def.2 ⟨hRV, hloc⟩)
  have hVR : ∀ y, y ∈ V ↔ y ∈ R.toSubring := by
    intro y; rw [hRVeq]; rfl

  let Rk : Subalgebra k L :=
    { R.toSubring with
      algebraMap_mem' := fun c => (hVR _).1 (by
        rw [IsScalarTower.algebraMap_apply k K L]; exact (hV _).2 (W.algebraMap_mem c)) }
  haveI : IsDiscreteValuationRing Rk := hRdvr
  obtain ⟨ν, hν⟩ := Curves.GlobalStep.exists_isNormalizedValuationOf_of_isDVR Rk (fun x => by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := integralClosure W L) x
    have hb0 : (b : L) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    exact ⟨a, LocalSubring.le_ofPrime OtS M a.2, b, LocalSubring.le_ofPrime OtS M b.2, hb0, hab.symm⟩)
  have hνV : ∀ y : L, y ∈ V ↔ 0 ≤ ν y := by
    intro y
    rw [hVR]
    exact (Set.ext_iff.1 hν.1 y).symm

  set s' := algebraMap K L s with hs'
  have hs'0 : s' ≠ 0 := (map_ne_zero _).2 hs0
  have hνs_nn : 0 ≤ ν s' := (hνV s').1 ((hV s).2 hsW)
  have hνs_ne : ν s' ≠ 0 := by
    intro h0
    have h1 : 0 ≤ ν s'⁻¹ := by rw [AddValuation.map_inv, h0, neg_zero]
    have h2 := (hV s⁻¹).1 (by rw [map_inv₀]; exact (hνV _).2 h1)
    rw [AddValuation.map_inv, hs] at h2
    exact hneg h2
  obtain ⟨e0, he0⟩ := Curves.GlobalStep.val_exists_intCast_of_ne_zero ν s' hs'0
  have he0pos : 0 < e0 := by
    rw [he0] at hνs_nn hνs_ne
    have h1 : (0 : ℤ) ≤ e0 := WithTop.coe_le_coe.1 hνs_nn
    have h2 : e0 ≠ 0 := fun h => hνs_ne (by rw [h]; rfl)
    omega
  have hepos : 0 < e0.toNat := by omega
  refine ⟨ν, hν.2, hνV, e0.toNat, hepos, fun x => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, AddValuation.map_zero, AddValuation.map_zero, nsmul_top_withTop hepos]
  obtain ⟨n, hn⟩ := Curves.GlobalStep.val_exists_intCast_of_ne_zero μ x hx0
  set u : K := x * s ^ (-n) with hu
  have hs1 : μ s = ((1 : ℤ) : WithTop ℤ) := hs
  have hμu : μ u = 0 := by
    rw [hu, AddValuation.map_mul, hn, addValuation_zpow_eq μ s 1 hs1 (-n)]
    show (((n + -n * 1 : ℤ)) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ)
    congr 1; ring
  have hu0 : u ≠ 0 := mul_ne_zero hx0 (zpow_ne_zero _ hs0)
  have hνu : ν (algebraMap K L u) = 0 := by
    have h1 : 0 ≤ ν (algebraMap K L u) := (hνV _).1 ((hV u).2 (le_of_eq hμu.symm))
    have h2 : 0 ≤ ν (algebraMap K L u)⁻¹ := by
      rw [← map_inv₀]
      exact (hνV _).1 ((hV _).2 (by rw [AddValuation.map_inv, hμu, neg_zero]))
    obtain ⟨b, hb⟩ := Curves.GlobalStep.val_exists_intCast_of_ne_zero ν (algebraMap K L u) ((map_ne_zero (algebraMap K L)).2 hu0)
    rw [AddValuation.map_inv, hb] at h2
    rw [hb] at h1 ⊢
    have h1' : (0 : ℤ) ≤ b := WithTop.coe_le_coe.1 h1
    have h2' : (0 : ℤ) ≤ -b := WithTop.coe_le_coe.1 h2
    have : b = 0 := by omega
    rw [this]; rfl
  have hxu : x = u * s ^ n := by
    rw [hu, mul_assoc, ← zpow_add₀ hs0, neg_add_cancel, zpow_zero, mul_one]
  have hL : ν (algebraMap K L x) = ((n * e0 : ℤ) : WithTop ℤ) := by
    conv_lhs => rw [hxu]
    rw [map_mul, map_zpow₀, AddValuation.map_mul, hνu, zero_add, addValuation_zpow_eq ν s' e0 he0 n]
  rw [hL, hn, ← WithTop.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, Int.toNat_of_nonneg he0pos.le]
  ring

end Abs

section InE

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

open InvariantIdeals

theorem fg_of_isEtaleInclusion {C' Cc : Subalgebra k E} (hfg : C'.FG) (h : C' ≤ Cc) (he : IsEtaleInclusion h) : Cc.FG := by
  letI : Algebra C' Cc := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k C' Cc := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale C' Cc := he
  haveI : Algebra.FiniteType k C' := (Subalgebra.fg_iff_finiteType C').1 hfg
  haveI : Algebra.FiniteType C' Cc := inferInstance
  haveI : Algebra.FiniteType k Cc := Algebra.FiniteType.trans (S := C') inferInstance inferInstance
  exact (Subalgebra.fg_iff_finiteType Cc).2 inferInstance

theorem divisorialValuationExtendsAlongEtale : DivisorialValuationExtendsAlongEtale.{u} k E := by
  intro hc hk hE C' Cc hfg hCc h he halg μ hμ hC'O Q hQ hQc
  haveI := hQ
  obtain ⟨V, hVCc, hVμ⟩ := exists_valuationSubring_extending_of_isEtaleInclusion h he μ hμ.1 hC'O Q hQc
  have h12 : fractionFieldIn C' ≤ fractionFieldIn Cc := fractionFieldIn_le_of_le h
  have hfg2 : (⊤ : IntermediateField k (fractionFieldIn Cc)).FG := fractionFieldIn_fg_of_fg Cc (fg_of_isEtaleInclusion hfg h he)
  letI : Algebra (fractionFieldIn C') (fractionFieldIn Cc) := (IntermediateField.inclusion h12).toRingHom.toAlgebra
  haveI : IsScalarTower k (fractionFieldIn C') (fractionFieldIn Cc) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType k (fractionFieldIn Cc) := IntermediateField.fg_top_iff.1 hfg2
  haveI : Algebra.EssFiniteType (fractionFieldIn C') (fractionFieldIn Cc) := Algebra.EssFiniteType.of_comp k (fractionFieldIn C') (fractionFieldIn Cc)
  let ι : fractionFieldIn Cc →ₐ[fractionFieldIn C'] E :=
    { toRingHom := ((fractionFieldIn Cc).val : fractionFieldIn Cc →+* E)
      commutes' := fun _ => rfl }
  haveI : Algebra.IsAlgebraic (fractionFieldIn C') (fractionFieldIn Cc) :=
    ⟨fun x => (isAlgebraic_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 (halg (x : E))⟩
  haveI : Module.Finite (fractionFieldIn C') (fractionFieldIn Cc) := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨s, hs⟩ := hμ.2.1 1
  obtain ⟨ν, hsurj, hνV, e, he0, hνμ⟩ := exists_normalized_valuation_of_valuationSubring_over (k := k) μ hμ.1 s hs V (fun x => hVμ x)
  refine ⟨ν, isDivisorial_of_intermediateField_extension h12 halg hfg2 μ hμ ν hsurj e he0 hνμ, fun x hx => ?_, e, he0, hνμ⟩
  exact ⟨IntermediateField.subset_adjoin k _ hx, (hνV _).1 (hVCc x hx)⟩

end InE

theorem goodStarEtaleDescent {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) :
    GoodStarEtaleDescent K F X π :=
  goodStarEtaleDescent_of_divisorialValuationExtendsAlongEtale divisorialValuationExtendsAlongEtale

end Foliation.AllRanks.Global.LocalGoodness
