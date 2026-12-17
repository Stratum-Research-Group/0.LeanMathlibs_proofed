import Foliation.AllRanks.Local.TowerCharts.InvariantRingNoetherian
import Foliation.Algebra.InertiaFieldCriterion
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.IntegralClosureFinite
import Foliation.Curves.Local.Uniformization.IntegralClosureEssEtale
namespace Foliation.AllRanks.Local.TowerCharts end Foliation.AllRanks.Local.TowerCharts
namespace Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure end Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts Algebra

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} {O₁ : Subalgebra k E}

def _root_.Foliation.AllRanks.Local.TowerCharts.snToKummerFieldInKtilde (hA : C.MonomialCondition) : C.Sn →+* kummerFieldInKtilde C where
  toFun z := ⟨⟨z, (mem_Sn.1 z.2).2.1⟩, (mem_Sn.1 z.2).2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable [CharZero k] (h : IsLocalizedIntegralClosure n ρ D C O₁)
include h

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isLocalization_S_of_integralClosureKtil_le [Algebra C.Sn C.chartGaloisExtension] (T : Subalgebra C.Sn C.chartGaloisExtension) (ψ : T →+* C.S)
    (hψ : ∀ t, ((ψ t : C.S) : E) = ((t : C.chartGaloisExtension) : E)) (q : Ideal T) [q.IsPrime]
    (hq : ∀ t : T, t ∈ q ↔ ((t : C.chartGaloisExtension) : E) ∈ C.maximalIdealSet)
    (hBT : ∀ a ∈ integralClosureKtil C O₁, ∃ t : T, ((t : C.chartGaloisExtension) : E) = a) :
    @IsLocalization T _ q.primeCompl C.S _ ψ.toAlgebra := by
  letI : Algebra T C.S := ψ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have htm : ((t : C.chartGaloisExtension) : E) ∉ C.maximalIdealSet := fun hm => ht ((hq _).2 hm)
    have hS' : ((t : C.chartGaloisExtension) : E) ∈ C.S := by rw [← hψ]; exact (ψ t).2
    have e1 : ψ t = ⟨((t : C.chartGaloisExtension) : E), hS'⟩ := Subtype.ext (hψ t)
    show IsUnit (ψ t)
    rw [e1]
    exact (isUnit_S_iff_isUnit_R hS').2 (not_not.1 ((IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hS'.1).not.1 htm))
  · intro z
    have hz2 : (z : E) ∈ C.S := z.2
    have hz3 := (IsLocalizedIntegralClosure.mem_S_iff_exists_div h).1 hz2
    rcases hz3 with ⟨a, ha, b, hb, hbm, e⟩
    obtain ⟨ta, hta⟩ := hBT a ha
    obtain ⟨tb, htb⟩ := hBT b hb
    have htb' : tb ∈ q.primeCompl := fun hm => hbm (htb ▸ (hq _).1 hm)
    refine ⟨⟨ta, ⟨tb, htb'⟩⟩, Subtype.ext ?_⟩
    show ((z * ψ tb : C.S) : E) = ((ψ ta : C.S) : E)
    rw [Subalgebra.coe_mul, hψ, hψ, hta, htb, e]
    field_simp [IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet h hbm]
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h1 : ((ψ x : C.S) : E) = ((ψ y : C.S) : E) := congrArg Subtype.val hxy
    rw [hψ, hψ] at h1
    have : x = y := Subtype.ext (Subtype.ext h1)
    rw [this]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.essentiallyEtale_Sn_S_of_formallyUnramified [Algebra C.Sn C.chartGaloisExtension] (T : Subalgebra C.Sn C.chartGaloisExtension) (q : Ideal T) (hqP : q.IsPrime)
    (hq : ∀ t : T, t ∈ q ↔ ((t : C.chartGaloisExtension) : E) ∈ C.maximalIdealSet)
    (hTS : ∀ t : T, ((t : C.chartGaloisExtension) : E) ∈ C.S)
    (hBT : ∀ a ∈ integralClosureKtil C O₁, ∃ t : T, ((t : C.chartGaloisExtension) : E) = a)
    (hcoe : ∀ z : C.Sn, ((algebraMap C.Sn C.chartGaloisExtension z : C.chartGaloisExtension) : E) = z)
    (hfin : Module.Finite C.Sn T) (hU : Algebra.FormallyUnramified C.Sn (Localization.AtPrime q)) :
    @EssentiallyEtale C.Sn C.S _ _ (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom.toAlgebra := by
  haveI := hfin
  haveI := hU
  haveI := hqP
  letI : Algebra T (Localization.AtPrime q) := OreLocalization.instAlgebra
  haveI := IsLocalizedIntegralClosure.isNoetherianRing_Sn h
  haveI := IsLocalizedIntegralClosure.isIntegrallyClosed_Sn h
  haveI := IsLocalizedIntegralClosure.isLocalRing_Sn h
  haveI : IsLocalRing C.S := isLocalRing_S (IsLocalizedIntegralClosure.isHenselizationAtOrigin h)
  let ψ : T →+* C.S :=
    { toFun := fun t => ⟨((t : C.chartGaloisExtension) : E), hTS t⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra T C.S := ψ.toAlgebra
  letI : Algebra C.Sn C.S := (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom.toAlgebra
  have hψ : ∀ z : C.Sn, algebraMap T C.S (algebraMap C.Sn T z) = algebraMap C.Sn C.S z := fun z =>
    Subtype.ext (by
      show (((algebraMap C.Sn T z : T) : C.chartGaloisExtension) : E) = ((Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h) z : C.S) : E)
      rw [Subalgebra.coe_inclusion, Subalgebra.coe_algebraMap, hcoe])
  have hloc : @IsLocalization T _ q.primeCompl C.S _ ψ.toAlgebra :=
    IsLocalizedIntegralClosure.isLocalization_S_of_integralClosureKtil_le h T ψ (fun _ => rfl) q hq hBT
  let e0 := @IsLocalization.algEquiv T _ q.primeCompl (Localization.AtPrime q) _ _ _ C.S _ ψ.toAlgebra hloc
  let e : Localization.AtPrime q ≃ₐ[C.Sn] C.S :=
    { e0.toRingEquiv with
      commutes' := fun z => by
        show e0 (algebraMap C.Sn (Localization.AtPrime q) z) = algebraMap C.Sn C.S z
        rw [IsScalarTower.algebraMap_apply C.Sn T (Localization.AtPrime q), e0.commutes, hψ] }
  haveI : Algebra.EssFiniteType C.Sn (Localization.AtPrime q) := Algebra.EssFiniteType.comp C.Sn T _
  have hinjS : Function.Injective (algebraMap C.Sn C.S) := Subalgebra.inclusion_injective _
  have hlocalS : IsLocalHom (algebraMap C.Sn C.S) := by
    refine ⟨fun z hz => (IsLocalizedIntegralClosure.isUnit_Sn_iff h z).2 ?_⟩
    have hzS : (z : E) ∈ C.S := IsLocalizedIntegralClosure.sn_le_S h z.2
    have e1 : (algebraMap C.Sn C.S z) = ⟨(z : E), hzS⟩ := Subtype.ext (Subalgebra.coe_inclusion _ _)
    rw [e1, isUnit_S_iff_isUnit_R hzS] at hz
    exact (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hzS.1).not.2 (not_not.2 hz)
  have hinjL : Function.Injective (algebraMap C.Sn (Localization.AtPrime q)) := by
    intro a b hab
    apply hinjS
    rw [← e.commutes, ← e.commutes, hab]
  have hlocalL : IsLocalHom (algebraMap C.Sn (Localization.AtPrime q)) :=
    ⟨fun z hz => hlocalS.map_nonunit z (by rw [← e.commutes]; exact hz.map e)⟩
  have hE := unramifiedOverNormalIsEssentiallyEtale C.Sn (Localization.AtPrime q) hinjL hlocalL inferInstance inferInstance
  exact Curves.Local.Uniformization.essentiallyEtale_of_algEquiv hE e

set_option maxHeartbeats 1000000 in
theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.essentiallyEtale_Sn_S :
    @EssentiallyEtale C.Sn C.S _ _ (Subalgebra.inclusion (IsLocalizedIntegralClosure.sn_le_S h)).toRingHom.toAlgebra := by
  classical
  haveI := IsLocalizedIntegralClosure.finiteDimensional_Ktil h; haveI := IsLocalizedIntegralClosure.isGalois_Ktil h
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  haveI := IsLocalizedIntegralClosure.isNoetherianRing_Sn h
  haveI := IsLocalizedIntegralClosure.isIntegrallyClosed_Sn h
  haveI := IsLocalizedIntegralClosure.isLocalRing_Sn h
  have hR := IsLocalizedIntegralClosure.isOfRationalType h
  have hV := IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h
  haveI : IsLocalRing C.S := isLocalRing_S (IsLocalizedIntegralClosure.isHenselizationAtOrigin h)
  haveI : IsIntegrallyClosed C.S := isIntegrallyClosed_S hV hR

  let F := kummerFieldInKtilde C
  letI : Algebra C.Sn F := (snToKummerFieldInKtilde (IsLocalizedIntegralClosure.hasValueLatticeBasis h)).toAlgebra
  letI : Algebra C.Sn C.chartGaloisExtension := ((algebraMap F C.chartGaloisExtension).comp (snToKummerFieldInKtilde (IsLocalizedIntegralClosure.hasValueLatticeBasis h))).toAlgebra
  haveI : IsScalarTower C.Sn F C.chartGaloisExtension := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcoeP : ∀ z : C.Sn, ((algebraMap C.Sn C.chartGaloisExtension z : C.chartGaloisExtension) : E) = (z : E) := fun _ => rfl
  haveI : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  haveI : CharZero F := charZero_of_injective_ringHom (algebraMap D.K F).injective
  have hinjF : Function.Injective (algebraMap C.Sn F) := by
    intro a b hab
    apply Subtype.ext
    have := congrArg (fun x : F => ((x : C.chartGaloisExtension) : E)) hab
    exact this
  haveI : FaithfulSMul C.Sn F := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjF
  haveI : IsFractionRing C.Sn F := IsFractionRing.of_field C.Sn F (fun z => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := IsLocalizedIntegralClosure.exists_div_of_mem_kummerFieldOverK h ((mem_kummerFieldInKtilde_iff _).1 z.2)
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    rw [IntermediateField.coe_div, IntermediateField.coe_div]
    exact e)

  let valN : C.chartGaloisExtension →ₐ[C.Sn] E :=
    { (C.chartGaloisExtension.val : C.chartGaloisExtension →ₐ[D.K] E).toRingHom with commutes' := fun _ => rfl }
  have hvalN : Function.Injective valN := Subtype.val_injective

  have intS : ∀ x : C.chartGaloisExtension, IsIntegral C.Sn x → (x : E) ∈ C.S := by
    intro x hx
    have h1 : IsIntegral C.Sn (x : E) := hx.map valN
    have h2 : IsIntegral C.S (x : E) := isIntegral_of_subalgebra_le (IsLocalizedIntegralClosure.sn_le_S h) h1
    exact Curves.LocalToGlobal.mem_of_isIntegral_of_isIntegrallyClosed C.S (exists_div_S_of_mem_Ktil hV hR (x : E) x.2) h2
  let ι : integralClosure C.Sn C.chartGaloisExtension →+* C.R :=
    { toFun := fun x => ⟨((x : C.chartGaloisExtension) : E), (intS x x.2).1⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let NN : Ideal (integralClosure C.Sn C.chartGaloisExtension) := (maximalIdeal C.R).comap ι
  haveI : NN.IsPrime := Ideal.comap_isPrime _ _
  have memNN : ∀ x : integralClosure C.Sn C.chartGaloisExtension, x ∈ NN ↔ ((x : C.chartGaloisExtension) : E) ∈ C.maximalIdealSet := fun x =>
    (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (intS x x.2).1).symm

  have intB : ∀ a (ha : a ∈ integralClosureKtil C O₁), IsIntegral C.Sn (⟨a, ha.2⟩ : C.chartGaloisExtension) := by
    intro a ha
    have h1 : IsIntegral C.Sn a := isIntegral_of_subalgebra_le
      ((IsLocalizedIntegralClosure.le_integralClosureKummerField h).trans (IsLocalizedIntegralClosure.integralClosureKummerField_le_Sn h)) ha.1
    exact (isIntegral_algHom_iff valN hvalN).1 h1

  have hI : ∀ σ : C.chartGaloisExtension ≃ₐ[F] C.chartGaloisExtension, σ ∈ (⊥ : Subgroup (C.chartGaloisExtension ≃ₐ[F] C.chartGaloisExtension)) ↔
      ∀ x y : integralClosure C.Sn C.chartGaloisExtension, (y : C.chartGaloisExtension) = σ (x : C.chartGaloisExtension) → y - x ∈ NN := by
    intro σ
    constructor
    · intro hσ x y hxy
      rw [Subgroup.mem_bot] at hσ
      subst hσ
      have : y = x := Subtype.ext hxy
      rw [this, sub_self]; exact NN.zero_mem
    · intro hσ
      rw [Subgroup.mem_bot]
      let g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension := σ.restrictScalars D.K
      have hτ : ∀ {z : E} (hz : z ∈ C.chartGaloisExtension), galoisLift C g z = ((σ ⟨z, hz⟩ : C.chartGaloisExtension) : E) :=
        fun hz => galoisLift_apply hV g hz
      have hB : ∀ a (ha : a ∈ integralClosureKtil C O₁), galoisLift C g a - a ∈ C.maximalIdealSet := by
        intro a ha
        let xa : integralClosure C.Sn C.chartGaloisExtension := ⟨⟨a, ha.2⟩, intB a ha⟩
        let σP : C.chartGaloisExtension →ₐ[C.Sn] C.chartGaloisExtension := (σ : C.chartGaloisExtension →ₐ[F] C.chartGaloisExtension).restrictScalars C.Sn
        let ya : integralClosure C.Sn C.chartGaloisExtension := ⟨σ ⟨a, ha.2⟩, (intB a ha).map σP⟩
        have hm := (memNN (ya - xa)).1 (hσ xa ya rfl)
        rw [hτ ha.2]
        exact hm
      have hS : ∀ z ∈ C.S, galoisLift C g z ∈ C.S ∧ galoisLift C g z - z ∈ C.maximalIdealSet := by
        intro z hz
        obtain ⟨a, ha, b, hb, hbm, rfl⟩ := (IsLocalizedIntegralClosure.mem_S_iff_exists_div h).1 hz
        have hbR := IsLocalizedIntegralClosure.integralClosureKtil_le_R h hb
        have haR := IsLocalizedIntegralClosure.integralClosureKtil_le_R h ha
        have hτa := IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h g ha
        have hτb := IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h g hb
        have hτbR := IsLocalizedIntegralClosure.integralClosureKtil_le_R h hτb
        have hτaR := IsLocalizedIntegralClosure.integralClosureKtil_le_R h hτa
        have m1 := hB a ha
        have m2 := hB b hb
        have hτbm : galoisLift C g b ∉ C.maximalIdealSet := by
          intro hm
          apply hbm
          have : b = galoisLift C g b - (galoisLift C g b - b) := by ring
          rw [this]; exact IsLocalizedIntegralClosure.sub_mem_maximalIdealSet h hm m2
        have hb0 := IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet h hbm
        have hτb0 := IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet h hτbm
        rw [map_div₀]
        refine ⟨⟨?_, C.chartGaloisExtension.div_mem (mem_integralClosureKtil.1 hτa).2 (mem_integralClosureKtil.1 hτb).2⟩, ?_⟩
        · rw [div_eq_mul_inv]; exact C.R.mul_mem hτaR (IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet h hτbR hτbm)
        · have e : galoisLift C g a / galoisLift C g b - a / b =
              ((galoisLift C g a - a) * b - a * (galoisLift C g b - b)) * (b * galoisLift C g b)⁻¹ := by
            field_simp; ring
          rw [e]
          refine IsLocalizedIntegralClosure.mul_mem_maximalIdealSet h (IsLocalizedIntegralClosure.sub_mem_maximalIdealSet h (IsLocalizedIntegralClosure.mul_mem_maximalIdealSet h m1 hbR) ?_)
            (IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet h (C.R.mul_mem hbR hτbR) (IsLocalizedIntegralClosure.mul_not_mem_maximalIdealSet h hbR hτbR hbm hτbm))
          rw [mul_comm]; exact IsLocalizedIntegralClosure.mul_mem_maximalIdealSet h m2 haR
      have hfixF : ∀ {z : E} (hz : z ∈ kummerFieldOverK C), galoisLift C g z = z := by
        intro z hz
        have hzK := kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hz
        rw [hτ hzK]
        have := σ.commutes (⟨⟨z, hzK⟩, hz⟩ : F)
        exact congrArg Subtype.val this
      have hfixall := h.concl5 (galoisLift C g) (fun z hz => (hS z hz).1) (fun z hz => (hS z hz).2)
        (fun i => hfixF (by rw [← kummerRoots_castAdd]; exact kummerRoots_mem_kummerFieldOverK _))
        (fun i => hfixF (by rw [← kummerRoots_natAdd]; exact kummerRoots_mem_kummerFieldOverK _))
      refine AlgEquiv.ext fun w => Subtype.ext ?_
      rw [AlgEquiv.one_apply]
      have := hfixall (w : E) w.2
      rw [hτ w.2] at this
      exact this
  have hTop : (⊤ : IntermediateField F C.chartGaloisExtension) ≤
      IntermediateField.fixedField (⊥ : Subgroup (C.chartGaloisExtension ≃ₐ[F] C.chartGaloisExtension)) := by
    intro x _
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    rw [Subgroup.mem_bot] at hf
    rw [hf]; rfl
  have hU := (unramifiedIffLeInertiaField C.Sn F C.chartGaloisExtension NN ⊥ hI ⊤).1 hTop

  exact IsLocalizedIntegralClosure.essentiallyEtale_Sn_S_of_formallyUnramified h (integralClosureIn C.Sn (⊤ : IntermediateField F C.chartGaloisExtension))
    (NN.comap (Subalgebra.inclusion (inf_le_left : integralClosureIn C.Sn (⊤ : IntermediateField F C.chartGaloisExtension) ≤
      integralClosure C.Sn C.chartGaloisExtension))) (Ideal.comap_isPrime _ _)
    (fun t => memNN _) (fun t => intS t t.2.1) (fun a ha => ⟨⟨⟨a, ha.2⟩, intB a ha, trivial⟩, rfl⟩) hcoeP
    (integralClosureFiniteCharZero C.Sn F C.chartGaloisExtension ⊤) hU

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
