import Foliation.AllRanks.Local.TowerCharts.IntegralClosureSetup
namespace Foliation.AllRanks.Local.TowerCharts end Foliation.AllRanks.Local.TowerCharts
namespace Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure end Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts

theorem _root_.Foliation.AllRanks.Local.TowerCharts.exists_mem_forall_not_mem_primes {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] (i₀ : ι) (P : ι → Ideal A)
    (hP : ∀ i, (P i).IsPrime) (J : Ideal A) (hJ : ∀ i, ¬ J ≤ P i) : ∃ c ∈ J, ∀ i, c ∉ P i := by
  classical
  by_contra hc
  push_neg at hc
  have hsub : (J : Set A) ⊆ ⋃ i ∈ (Finset.univ : Finset ι), (P i : Set A) := by
    intro c hcJ
    obtain ⟨i, hi⟩ := hc c hcJ
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ i)) hi
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime i₀ i₀ (fun i _ _ _ => hP i)).1 hsub
  exact hJ i hi

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} {O₁ : Subalgebra k E}
variable [CharZero k] (h : IsLocalizedIntegralClosure n ρ D C O₁)

noncomputable def _root_.Foliation.AllRanks.Local.TowerCharts.galoisLiftIntegralClosureKtil (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) : integralClosureKtil C O₁ →+* integralClosureKtil C O₁ where
  toFun b := ⟨galoisLift C g b, IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h g b.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

noncomputable def _root_.Foliation.AllRanks.Local.TowerCharts.galoisLiftPreimageMaximalIdeal (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) : Ideal (integralClosureKtil C O₁) :=
  (@maximalIdeal C.R _ (IsLocalizedIntegralClosure.isLocalRing_R h)).comap ((Subalgebra.inclusion (IsLocalizedIntegralClosure.integralClosureKtil_le_R h)).toRingHom.comp (galoisLiftIntegralClosureKtil h g))

noncomputable def _root_.Foliation.AllRanks.Local.TowerCharts.maximalIdealContractionKummer : Ideal (integralClosureKummerField C O₁) :=
  (@maximalIdeal C.R _ (IsLocalizedIntegralClosure.isLocalRing_R h)).comap (Subalgebra.inclusion ((IsLocalizedIntegralClosure.integralClosureKummerField_le_integralClosureKtil h).trans (IsLocalizedIntegralClosure.integralClosureKtil_le_R h)))

include h

theorem _root_.Foliation.AllRanks.Local.TowerCharts.mem_galoisLiftPreimageMaximalIdeal (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) (b : integralClosureKtil C O₁) : b ∈ galoisLiftPreimageMaximalIdeal h g ↔ galoisLift C g b ∈ C.maximalIdealSet := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (IsLocalizedIntegralClosure.integralClosureKtil_le_R h (IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h g b.2))]
  rfl

theorem _root_.Foliation.AllRanks.Local.TowerCharts.galoisLiftPreimageMaximalIdeal_isPrime (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) : (galoisLiftPreimageMaximalIdeal h g).IsPrime := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  exact Ideal.comap_isPrime _ _

theorem _root_.Foliation.AllRanks.Local.TowerCharts.mem_maximalIdealContractionKummer (b : integralClosureKummerField C O₁) : b ∈ maximalIdealContractionKummer h ↔ (b : E) ∈ C.maximalIdealSet := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h ((IsLocalizedIntegralClosure.integralClosureKummerField_le_integralClosureKtil h).trans (IsLocalizedIntegralClosure.integralClosureKtil_le_R h) b.2)]
  rfl

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_mem_forall_tau_not_mem_maximalIdealSet (J : Ideal (integralClosureKtil C O₁)) (hJ : ∀ g ∈ kummerGaloisSubgroup C, ∀ c ∈ J, galoisLiftIntegralClosureKtil h g c ∈ J) {β : integralClosureKtil C O₁}
    (hβ : β ∈ J) (hβm : (β : E) ∉ C.maximalIdealSet) : ∃ c ∈ J, ∀ g ∈ kummerGaloisSubgroup C, galoisLift C g (c : E) ∉ C.maximalIdealSet := by
  classical
  haveI := IsLocalizedIntegralClosure.finiteDimensional_Ktil h
  haveI : Fintype (kummerGaloisSubgroup C) := Fintype.ofFinite _
  have hJ' : ∀ g : kummerGaloisSubgroup C, ¬ J ≤ galoisLiftPreimageMaximalIdeal h g := by
    intro g hle
    have hmem : galoisLiftIntegralClosureKtil h (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)⁻¹ β ∈ J := hJ _ (inv_mem g.2) β hβ
    have := (mem_galoisLiftPreimageMaximalIdeal h _ _).1 (hle hmem)
    apply hβm
    have e : galoisLift C (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) ((galoisLiftIntegralClosureKtil h (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)⁻¹ β : integralClosureKtil C O₁) : E) = β :=
      galoisLift_galoisLift_inv (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) _ (β.2.2)
    rw [← e]; exact this
  obtain ⟨c, hcJ, hc⟩ := exists_mem_forall_not_mem_primes (1 : kummerGaloisSubgroup C) (fun g => galoisLiftPreimageMaximalIdeal h g) (fun g => galoisLiftPreimageMaximalIdeal_isPrime h g) J hJ'
  exact ⟨c, hcJ, fun g hg hm => hc ⟨g, hg⟩ ((mem_galoisLiftPreimageMaximalIdeal h _ _).2 hm)⟩

section Norm
variable [Fintype (kummerGaloisSubgroup C)]

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.nrm_mem_integralClosureKtil {c : E} (hc : c ∈ integralClosureKtil C O₁) : galoisNorm C (kummerGaloisSubgroup C) c ∈ integralClosureKtil C O₁ :=
  prod_mem fun g _ => IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h _ hc

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.nrm_mem_R {c : E} (hc : c ∈ integralClosureKtil C O₁) : galoisNorm C (kummerGaloisSubgroup C) c ∈ C.R := IsLocalizedIntegralClosure.integralClosureKtil_le_R h (IsLocalizedIntegralClosure.nrm_mem_integralClosureKtil h hc)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.nrm_not_mem_maximalIdealSet {c : E} (hc : c ∈ integralClosureKtil C O₁) (hg : ∀ g ∈ kummerGaloisSubgroup C, galoisLift C g c ∉ C.maximalIdealSet) :
    galoisNorm C (kummerGaloisSubgroup C) c ∉ C.maximalIdealSet := by
  intro hm
  unfold galoisNorm at hm
  obtain ⟨g, -, hgm⟩ := ((IsLocalizedIntegralClosure.prod_mem_R_and_mem_maximalIdealSet_iff h Finset.univ _ (fun g => IsLocalizedIntegralClosure.integralClosureKtil_le_R h (IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h _ hc))).2).1 hm
  exact hg g g.2 hgm

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.nrm_mem_kummerFieldOverK {c : E} (hc : c ∈ integralClosureKtil C O₁) : galoisNorm C (kummerGaloisSubgroup C) c ∈ kummerFieldOverK C := by
  haveI := IsLocalizedIntegralClosure.finiteDimensional_Ktil h; haveI := IsLocalizedIntegralClosure.isGalois_Ktil h
  refine mem_kummerFieldOverK_of_forall_fixed (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) ?_ (fun g hg => galoisLift_galoisNorm (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) hc.2 hg)
  exact prod_mem fun g _ => galoisLift_mem_Ktil (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) _ hc.2

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_nrm_eq_mul {c : E} (hc : c ∈ integralClosureKtil C O₁) :
    ∃ p ∈ integralClosureKtil C O₁, galoisNorm C (kummerGaloisSubgroup C) c = c * p := by
  classical
  exact ⟨_, prod_mem fun g _ => IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h _ hc, galoisNorm_eq_mul_prod (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) hc.2⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.avg_mem_integralClosureKtil {t : E} (ht : t ∈ integralClosureKtil C O₁) : galoisAverage C (kummerGaloisSubgroup C) t ∈ integralClosureKtil C O₁ := by
  unfold galoisAverage
  refine mul_mem ?_ (sum_mem fun g _ => IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h _ ht)
  have : ((Fintype.card (kummerGaloisSubgroup C) : E))⁻¹ = algebraMap k E ((Fintype.card (kummerGaloisSubgroup C) : k))⁻¹ := by
    rw [map_inv₀, map_natCast]
  rw [this]; exact (integralClosureKtil C O₁).algebraMap_mem _

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.avg_mem_integralClosureKummerField {t : E} (ht : t ∈ integralClosureKtil C O₁) : galoisAverage C (kummerGaloisSubgroup C) t ∈ integralClosureKummerField C O₁ := by
  haveI := IsLocalizedIntegralClosure.finiteDimensional_Ktil h; haveI := IsLocalizedIntegralClosure.isGalois_Ktil h
  have hB := IsLocalizedIntegralClosure.avg_mem_integralClosureKtil h ht
  rw [mem_integralClosureKummerField]
  exact ⟨hB.1, mem_kummerFieldOverK_of_forall_fixed (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) hB.2 (fun g hg => galoisLift_galoisAverage (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) ht.2 hg)⟩

end Norm

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.integralClosureKummerField_le_Sn : integralClosureKummerField C O₁ ≤ C.Sn := by
  intro z hz
  have hB := IsLocalizedIntegralClosure.integralClosureKummerField_le_integralClosureKtil h hz
  exact mem_Sn.2 ⟨IsLocalizedIntegralClosure.integralClosureKtil_le_R h hB, hB.2, (mem_integralClosureKummerField.1 hz).2⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.sn_le_S : C.Sn ≤ C.S := fun _ hz => hz.1

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isUnit_Sn_iff (z : C.Sn) : IsUnit z ↔ (z : E) ∉ C.maximalIdealSet := by
  have hzR : (z : E) ∈ C.R := (mem_Sn.1 z.2).1
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hzR, not_not]
  constructor
  · intro hu; exact hu.map (Subalgebra.inclusion (fun x hx => (mem_Sn.1 hx).1) : C.Sn →ₐ[k] C.R)
  · intro hu
    obtain ⟨hR, hK, hN⟩ := mem_Sn.1 z.2
    have hinv := IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet h hR ((IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hR).not.2 (not_not.2 hu))
    have hz0 : (z : E) ≠ 0 := fun h0 => by
      have := hu.ne_zero; exact this (Subtype.ext h0)
    have hm : (z : E)⁻¹ ∈ C.Sn := mem_Sn.2 ⟨hinv, C.chartGaloisExtension.inv_mem hK, (kummerFieldOverK C).inv_mem hN⟩
    exact IsUnit.of_mul_eq_one ⟨_, hm⟩ (Subtype.ext (mul_inv_cancel₀ hz0))

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isLocalRing_Sn : IsLocalRing C.Sn := by
  have : Nontrivial C.Sn := ⟨⟨0, 1, fun h0 => zero_ne_one (congrArg Subtype.val h0)⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb hab => ?_
  rw [mem_nonunits_iff, IsLocalizedIntegralClosure.isUnit_Sn_iff h, not_not] at ha hb
  rw [IsLocalizedIntegralClosure.isUnit_Sn_iff h] at hab
  exact hab (IsLocalizedIntegralClosure.add_mem_maximalIdealSet h ha hb)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.sn_eq_localizationAt_integralClosureKummerField : C.Sn = localizationAt (integralClosureKummerField C O₁) (maximalIdealContractionKummer h) := by
  classical
  haveI := IsLocalizedIntegralClosure.finiteDimensional_Ktil h; haveI := IsLocalizedIntegralClosure.isGalois_Ktil h
  haveI : Fintype (kummerGaloisSubgroup C) := Fintype.ofFinite _
  apply le_antisymm
  · intro z hz
    obtain ⟨hzR, hzK, hzN⟩ := mem_Sn.1 hz
    obtain ⟨a, ha, b, hb, hbm, rfl⟩ := (IsLocalizedIntegralClosure.mem_S_iff_exists_div h).1 ⟨hzR, hzK⟩
    have hb0 : b ≠ 0 := IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet h hbm
    set z := a / b with hz
    let J : Ideal (integralClosureKtil C O₁) :=
      { carrier := {c | (c : E) * z ∈ integralClosureKtil C O₁}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_setOf_eq, Subalgebra.coe_add, add_mul] at hx hy ⊢
          exact add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun c x hx => by
          simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at hx ⊢
          exact mul_mem c.2 hx }
    have hJ : ∀ g ∈ kummerGaloisSubgroup C, ∀ c ∈ J, galoisLiftIntegralClosureKtil h g c ∈ J := by
      intro g hg c hc
      show galoisLift C g (c : E) * z ∈ integralClosureKtil C O₁
      rw [← galoisLift_apply_of_mem_kummerGaloisSubgroup (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hg hzN, ← map_mul]
      exact IsLocalizedIntegralClosure.tau_mem_integralClosureKtil h g hc
    have hβ : (⟨b, hb⟩ : integralClosureKtil C O₁) ∈ J := by
      show b * z ∈ integralClosureKtil C O₁
      rw [hz, mul_div_cancel₀ _ hb0]; exact ha
    obtain ⟨c, hcJ, hc⟩ := IsLocalizedIntegralClosure.exists_mem_forall_tau_not_mem_maximalIdealSet h J hJ hβ hbm
    obtain ⟨p, hp, hN⟩ := IsLocalizedIntegralClosure.exists_nrm_eq_mul h c.2
    set N := galoisNorm C (kummerGaloisSubgroup C) (c : E)
    have hNB := IsLocalizedIntegralClosure.nrm_mem_integralClosureKtil h c.2
    have hNm := IsLocalizedIntegralClosure.nrm_not_mem_maximalIdealSet h c.2 hc
    have hNK := IsLocalizedIntegralClosure.nrm_mem_kummerFieldOverK h c.2
    have hN0 : N ≠ 0 := IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet h hNm
    have hNz : N * z ∈ integralClosureKtil C O₁ := by
      rw [hN, mul_comm (c : E) p, mul_assoc]; exact mul_mem hp hcJ
    have hNBn : N ∈ integralClosureKummerField C O₁ := mem_integralClosureKummerField.2 ⟨hNB.1, hNK⟩
    have hNzBn : N * z ∈ integralClosureKummerField C O₁ := mem_integralClosureKummerField.2 ⟨hNz.1, mul_mem hNK hzN⟩
    refine Algebra.subset_adjoin ⟨⟨N * z, hNzBn⟩, ⟨N, hNBn⟩, fun hM => hNm ((mem_maximalIdealContractionKummer h _).1 hM), ?_⟩
    field_simp
  · rw [localizationAt, Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, hbM, rfl⟩
    have hbm : (b : E) ∉ C.maximalIdealSet := fun hm => hbM ((mem_maximalIdealContractionKummer h b).2 hm)
    have ha' := IsLocalizedIntegralClosure.integralClosureKummerField_le_Sn h a.2
    have hb' := IsLocalizedIntegralClosure.integralClosureKummerField_le_Sn h b.2
    obtain ⟨haR, haK, haN⟩ := mem_Sn.1 ha'
    obtain ⟨hbR, hbK, hbN⟩ := mem_Sn.1 hb'
    refine mem_Sn.2 ⟨?_, div_mem haK hbK, div_mem haN hbN⟩
    rw [div_eq_mul_inv]; exact C.R.mul_mem haR (IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet h hbR hbm)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.maximalIdealContractionKummer_isMaximal : (maximalIdealContractionKummer h).IsMaximal := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  letI := IsLocalizedIntegralClosure.isLocalRing_base h
  letI : Algebra O₁ (integralClosureKummerField C O₁) := (Subalgebra.inclusion (IsLocalizedIntegralClosure.le_integralClosureKummerField h)).toRingHom.toAlgebra
  let f : integralClosureKummerField C O₁ →ₐ[O₁] E :=
    { (integralClosureKummerField C O₁).val.toRingHom with commutes' := fun _ => rfl }
  have hf : Function.Injective f := Subtype.val_injective
  haveI : Algebra.IsIntegral O₁ (integralClosureKummerField C O₁) :=
    ⟨fun b => (isIntegral_algHom_iff f hf).1 (mem_integralClosureKummerField.1 b.2).1⟩
  haveI : (maximalIdealContractionKummer h).IsPrime := Ideal.comap_isPrime _ _
  apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O₁)
  have : Ideal.under O₁ (maximalIdealContractionKummer h) = maximalIdeal O₁ := by
    ext o
    rw [Ideal.mem_comap, mem_maximalIdealContractionKummer, mem_maximalIdeal, mem_nonunits_iff]
    show (o : E) ∈ C.maximalIdealSet ↔ _
    rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h (IsLocalizedIntegralClosure.mem_R_of_mem h o.2)]
    constructor
    · intro hn hu; exact hn (hu.map (Subalgebra.inclusion (fun x hx => IsLocalizedIntegralClosure.mem_R_of_mem h hx) : O₁ →ₐ[k] C.R))
    · intro hn hu
      apply hn
      have hinv := IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet h (IsLocalizedIntegralClosure.mem_R_of_mem h o.2) ((IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h (IsLocalizedIntegralClosure.mem_R_of_mem h o.2)).not.2 (not_not.2 hu))
      have ho0 : (o : E) ≠ 0 := fun h0 => by
        have := hu.ne_zero; exact this (Subtype.ext h0)
      have hinvO : (o : E)⁻¹ ∈ O₁ := IsLocalizedIntegralClosure.mem_of_mem_S_of_mem_K h ⟨hinv, C.chartGaloisExtension.inv_mem (IsLocalizedIntegralClosure.mem_S_of_mem h o.2).2⟩
        (D.K.inv_mem (IsLocalizedIntegralClosure.mem_K_of_mem h o.2))
      exact IsUnit.of_mul_eq_one ⟨_, hinvO⟩ (Subtype.ext (mul_inv_cancel₀ ho0))
  rw [this]; exact maximalIdeal.isMaximal O₁

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_div_of_mem_kummerFieldOverK {x : E} (hx : x ∈ kummerFieldOverK C) : ∃ a ∈ C.Sn, ∃ b ∈ C.Sn, b ≠ 0 ∧ x = a / b := by
  obtain ⟨d, hdA, hd0, hdi⟩ := exists_A_mul_isIntegral (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) x
  have hxK : x ∈ C.chartGaloisExtension := kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hx
  have hdK : d ∈ D.K := (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h).A_subset_K hdA
  have hdN : d ∈ kummerFieldOverK C := (kummerFieldOverK C).algebraMap_mem ⟨d, hdK⟩
  have hdS := mem_S_of_mem_A (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (IsLocalizedIntegralClosure.isOfRationalType h) hdA
  have hdxS := mem_S_of_mem_Ktil_of_isIntegral (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (IsLocalizedIntegralClosure.isOfRationalType h) (C.chartGaloisExtension.mul_mem hdS.2 hxK) hdi
  refine ⟨d * x, mem_Sn.2 ⟨hdxS.1, hdxS.2, mul_mem hdN hx⟩, d, mem_Sn.2 ⟨hdS.1, hdS.2, hdN⟩, hd0, ?_⟩
  field_simp

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.sn_eq_R_inf_kummerFieldOverK : C.Sn = C.R ⊓ ((kummerFieldOverK C).restrictScalars k).toSubalgebra := by
  ext z
  rw [mem_Sn]
  constructor
  · rintro ⟨a, -, c⟩; exact ⟨a, c⟩
  · rintro ⟨a, c⟩; exact ⟨a, kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) c, c⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isIntegrallyClosed_Sn : IsIntegrallyClosed C.Sn := by
  have hR := IsLocalizedIntegralClosure.isOfRationalType h
  obtain ⟨hCh, hA, hB, -, hS4⟩ := hR
  haveI := isIntegrallyClosed_R hCh.isHenselizationAtOrigin
  have e := IsLocalizedIntegralClosure.sn_eq_R_inf_kummerFieldOverK h
  have : IsIntegrallyClosed ↥(C.R ⊓ ((kummerFieldOverK C).restrictScalars k).toSubalgebra) := by
    refine Curves.LocalToGlobal.isIntegrallyClosed_inf_intermediateField C.R ((kummerFieldOverK C).restrictScalars k) (fun x hx => ?_) (fun x hx => ?_)
    · exact exists_div_R_of_mem_chartGaloisExtension (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) hCh hA hB hS4 x (kummerFieldOverK_le_Ktil hA hx)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := IsLocalizedIntegralClosure.exists_div_of_mem_kummerFieldOverK h hx
      rw [e] at ha hb
      exact ⟨a, ha, b, hb, hb0, rfl⟩
  rw [e]; exact this

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
