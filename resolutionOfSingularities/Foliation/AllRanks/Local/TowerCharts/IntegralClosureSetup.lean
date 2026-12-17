import Foliation.AllRanks.Local.TowerCharts.GaloisNormsAndAverages
namespace Foliation.AllRanks.Local.TowerCharts end Foliation.AllRanks.Local.TowerCharts
namespace Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure end Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

structure _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure (n ρ : ℕ) (D : UniformizationData k Ω E) (C : RationalChart D) (O₁ : Subalgebra k E) : Prop where
  hypC : RationalChartSetting n ρ D C
  concl2 : IntegralPartEtaleRegular D C
  concl5 : InertiaFixingBoundaryTrivial D C
  coe_eq_S_inter_K : (O₁ : Set E) = (C.S : Set E) ∩ D.K
  S_eq_locSet_integralClosure : C.S = RationalChart.localizationAway ((integralClosure O₁ E).restrictScalars k ⊓
    (C.chartGaloisExtension.restrictScalars k).toSubalgebra) C.maximalIdealSet

variable (C) in

def _root_.Foliation.AllRanks.Local.TowerCharts.integralClosureKtil (O₁ : Subalgebra k E) : Subalgebra k E :=
  (integralClosure O₁ E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra

variable (C) in

def _root_.Foliation.AllRanks.Local.TowerCharts.integralClosureKummerField (O₁ : Subalgebra k E) : Subalgebra k E := kummerNormalization D.K O₁ C.kummerRoots C.chartRootOrder

section Basic

variable {O₁ : Subalgebra k E}

theorem _root_.Foliation.AllRanks.Local.TowerCharts.mem_integralClosureKtil {z : E} : z ∈ integralClosureKtil C O₁ ↔ IsIntegral O₁ z ∧ z ∈ C.chartGaloisExtension := Iff.rfl

theorem _root_.Foliation.AllRanks.Local.TowerCharts.mem_kprime_iff_mem_kummerFieldOverK {z : E} : z ∈ kummerExtension D.K C.kummerRoots C.chartRootOrder ↔ z ∈ kummerFieldOverK C := by
  unfold kummerExtension kummerFieldOverK
  rw [IntermediateField.mem_restrictScalars, Set.union_comm]

theorem _root_.Foliation.AllRanks.Local.TowerCharts.mem_integralClosureKummerField {z : E} : z ∈ integralClosureKummerField C O₁ ↔ IsIntegral O₁ z ∧ z ∈ kummerFieldOverK C :=
  and_congr (mem_integralClosure_iff _ _) mem_kprime_iff_mem_kummerFieldOverK

theorem _root_.Foliation.AllRanks.Local.TowerCharts.mem_Sn {z : E} : z ∈ C.Sn ↔ z ∈ C.R ∧ z ∈ C.chartGaloisExtension ∧ z ∈ kummerFieldOverK C := ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

variable [CharZero k] (h : IsLocalizedIntegralClosure n ρ D C O₁)
include h

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity : D.IsValidWithoutGoodOrDensity n ρ := h.hypC.1
theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isOfRationalType : C.IsOfRationalType := h.hypC.2.2
theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.hasValueLatticeBasis : C.MonomialCondition := h.hypC.2.2.2.1
theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isHenselizationAtOrigin : IsHenselizationAtOrigin C.κ C.R C.vars := h.hypC.2.2.1.isHenselizationAtOrigin

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isLocalRing_R : IsLocalRing C.R := TowerCharts.isLocalRing_R (IsLocalizedIntegralClosure.isHenselizationAtOrigin h)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.finiteDimensional_Ktil : FiniteDimensional D.K C.chartGaloisExtension := h.hypC.2.2.2.2.2.2.2 |> fun _ =>
  (galoisTowerAndAction_of_rationalChartSetting h.hypC).1.1
theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isGalois_Ktil : IsGalois D.K C.chartGaloisExtension := (galoisTowerAndAction_of_rationalChartSetting h.hypC).1.2

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_K_of_mem {z : E} (hz : z ∈ O₁) : z ∈ D.K := by
  have : z ∈ (O₁ : Set E) := hz
  rw [h.coe_eq_S_inter_K] at this; exact this.2

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_S_of_mem {z : E} (hz : z ∈ O₁) : z ∈ C.S := by
  have : z ∈ (O₁ : Set E) := hz
  rw [h.coe_eq_S_inter_K] at this; exact this.1

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_R_of_mem {z : E} (hz : z ∈ O₁) : z ∈ C.R := (IsLocalizedIntegralClosure.mem_S_of_mem h hz).1

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_of_mem_S_of_mem_K {z : E} (hS : z ∈ C.S) (hK : z ∈ D.K) : z ∈ O₁ := by
  have : z ∈ (C.S : Set E) ∩ D.K := ⟨hS, hK⟩
  rw [← h.coe_eq_S_inter_K] at this; exact this

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit {z : E} (hz : z ∈ C.R) : z ∈ C.maximalIdealSet ↔ ¬ IsUnit (⟨z, hz⟩ : C.R) :=
  ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨hz, h'⟩⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal {z : E} (hz : z ∈ C.R) :
    z ∈ C.maximalIdealSet ↔ (⟨z, hz⟩ : C.R) ∈ @maximalIdeal C.R _ (IsLocalizedIntegralClosure.isLocalRing_R h) := by
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hz, @mem_maximalIdeal _ _ (IsLocalizedIntegralClosure.isLocalRing_R h), mem_nonunits_iff]

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.zero_mem_maximalIdealSet : (0 : E) ∈ C.maximalIdealSet := ⟨C.R.zero_mem, fun hu => by
  have := hu.ne_zero; exact this rfl⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet {z : E} (hz : z ∉ C.maximalIdealSet) : z ≠ 0 := fun h0 => hz (h0 ▸ IsLocalizedIntegralClosure.zero_mem_maximalIdealSet h)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mul_mem_maximalIdealSet {a b : E} (ha : a ∈ C.maximalIdealSet) (hb : b ∈ C.R) : a * b ∈ C.maximalIdealSet := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  obtain ⟨haR, hna⟩ := ha
  refine (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (C.R.mul_mem haR hb)).2 ?_
  have : (⟨a * b, C.R.mul_mem haR hb⟩ : C.R) = ⟨a, haR⟩ * ⟨b, hb⟩ := rfl
  rw [this]
  exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 hna)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.add_mem_maximalIdealSet {a b : E} (ha : a ∈ C.maximalIdealSet) (hb : b ∈ C.maximalIdealSet) : a + b ∈ C.maximalIdealSet := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  obtain ⟨haR, hna⟩ := ha
  obtain ⟨hbR, hnb⟩ := hb
  refine (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (C.R.add_mem haR hbR)).2 ?_
  have : (⟨a + b, C.R.add_mem haR hbR⟩ : C.R) = ⟨a, haR⟩ + ⟨b, hbR⟩ := rfl
  rw [this]
  exact Ideal.add_mem _ ((mem_maximalIdeal _).2 hna) ((mem_maximalIdeal _).2 hnb)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.sub_mem_maximalIdealSet {a b : E} (ha : a ∈ C.maximalIdealSet) (hb : b ∈ C.maximalIdealSet) : a - b ∈ C.maximalIdealSet := by
  rw [sub_eq_add_neg]
  refine IsLocalizedIntegralClosure.add_mem_maximalIdealSet h ha ?_
  have : -b = b * (-1) := by ring
  rw [this]; exact IsLocalizedIntegralClosure.mul_mem_maximalIdealSet h hb (C.R.neg_mem C.R.one_mem)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mul_not_mem_maximalIdealSet {a b : E} (haR : a ∈ C.R) (hbR : b ∈ C.R) (ha : a ∉ C.maximalIdealSet) (hb : b ∉ C.maximalIdealSet) :
    a * b ∉ C.maximalIdealSet := by
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h haR, not_not] at ha
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hbR, not_not] at hb
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h (C.R.mul_mem haR hbR), not_not]
  have : (⟨a * b, C.R.mul_mem haR hbR⟩ : C.R) = ⟨a, haR⟩ * ⟨b, hbR⟩ := rfl
  rw [this]; exact ha.mul hb

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet {z : E} (hz : z ∈ C.R) (hn : z ∉ C.maximalIdealSet) : z⁻¹ ∈ C.R := by
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h hz, not_not] at hn
  obtain ⟨v, hv⟩ := hn.exists_right_inv
  have hvE : z * (v : E) = 1 := congrArg Subtype.val hv
  rw [← eq_inv_of_mul_eq_one_right hvE]; exact v.2

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.prod_mem_R_and_mem_maximalIdealSet_iff {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i, f i ∈ C.R) :
    (∏ i ∈ s, f i) ∈ C.R ∧ ((∏ i ∈ s, f i) ∈ C.maximalIdealSet ↔ ∃ i ∈ s, f i ∈ C.maximalIdealSet) := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  let fR : ι → C.R := fun i => ⟨f i, hf i⟩
  have hc : ((∏ i ∈ s, fR i : C.R) : E) = ∏ i ∈ s, f i := by
    rw [show ((∏ i ∈ s, fR i : C.R) : E) = C.R.val (∏ i ∈ s, fR i) from rfl, map_prod]; rfl
  have hmem : (∏ i ∈ s, f i) ∈ C.R := hc ▸ (∏ i ∈ s, fR i).2
  refine ⟨hmem, ?_⟩
  rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h hmem]
  have : (⟨∏ i ∈ s, f i, hmem⟩ : C.R) = ∏ i ∈ s, fR i := Subtype.ext hc.symm
  have hpr := (IsLocalRing.maximalIdeal.isMaximal C.R).isPrime
  rw [this, Ideal.IsPrime.prod_mem_iff]
  exact exists_congr fun i => and_congr Iff.rfl (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (hf i)).symm

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.isLocalRing_base : IsLocalRing O₁ := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  have hunit : ∀ z : O₁, IsUnit z ↔ (z : E) ∉ C.maximalIdealSet := by
    intro z
    rw [IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h (IsLocalizedIntegralClosure.mem_R_of_mem h z.2), not_not]
    constructor
    · intro hu; exact hu.map (Subalgebra.inclusion (fun x hx => IsLocalizedIntegralClosure.mem_R_of_mem h hx) : O₁ →ₐ[k] C.R)
    · intro hu
      have hinv := IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet h (IsLocalizedIntegralClosure.mem_R_of_mem h z.2) ((IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_not_isUnit h (IsLocalizedIntegralClosure.mem_R_of_mem h z.2)).not.2 (not_not.2 hu))
      have hz0 : (z : E) ≠ 0 := fun h0 => by
        have := hu.ne_zero; exact this (Subtype.ext h0)
      have hinvO : (z : E)⁻¹ ∈ O₁ := IsLocalizedIntegralClosure.mem_of_mem_S_of_mem_K h ⟨hinv, C.chartGaloisExtension.inv_mem (IsLocalizedIntegralClosure.mem_S_of_mem h z.2).2⟩
        (D.K.inv_mem (IsLocalizedIntegralClosure.mem_K_of_mem h z.2))
      exact IsUnit.of_mul_eq_one ⟨_, hinvO⟩ (Subtype.ext (mul_inv_cancel₀ hz0))
  have : Nontrivial O₁ := ⟨⟨0, 1, fun h0 => zero_ne_one (congrArg Subtype.val h0)⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb hab => ?_
  rw [mem_nonunits_iff, hunit, not_not] at ha hb
  rw [hunit] at hab
  exact hab (IsLocalizedIntegralClosure.add_mem_maximalIdealSet h ha hb)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.integralClosureKtil_le_S : integralClosureKtil C O₁ ≤ C.S := by
  intro z hz
  rw [h.S_eq_locSet_integralClosure]
  refine Algebra.subset_adjoin ⟨z, hz, 1, (integralClosureKtil C O₁).one_mem, ?_, (div_one z).symm⟩
  intro hm
  obtain ⟨h1, hn⟩ := hm
  exact hn isUnit_one

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.integralClosureKtil_le_R : integralClosureKtil C O₁ ≤ C.R := (IsLocalizedIntegralClosure.integralClosureKtil_le_S h).trans S_le_R

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.integralClosureKummerField_le_integralClosureKtil : integralClosureKummerField C O₁ ≤ integralClosureKtil C O₁ := by
  intro z hz
  rw [mem_integralClosureKummerField] at hz
  exact ⟨hz.1, kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) hz.2⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.le_integralClosureKummerField : O₁ ≤ integralClosureKummerField C O₁ := by
  intro z hz
  rw [mem_integralClosureKummerField]
  exact ⟨isIntegral_self_of_mem O₁ hz, (kummerFieldOverK C).algebraMap_mem ⟨z, IsLocalizedIntegralClosure.mem_K_of_mem h hz⟩⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_S_iff_exists_div {z : E} : z ∈ C.S ↔ ∃ a ∈ integralClosureKtil C O₁, ∃ b ∈ integralClosureKtil C O₁, b ∉ C.maximalIdealSet ∧ z = a / b := by
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  let q : Ideal (integralClosureKtil C O₁) := (maximalIdeal C.R).comap (Subalgebra.inclusion (IsLocalizedIntegralClosure.integralClosureKtil_le_R h))
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hqm : ∀ b : integralClosureKtil C O₁, b ∈ q ↔ (b : E) ∈ C.maximalIdealSet := fun b => (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (IsLocalizedIntegralClosure.integralClosureKtil_le_R h b.2)).symm
  have heq : C.S = localizationAt (integralClosureKtil C O₁) q := by
    rw [h.S_eq_locSet_integralClosure]
    unfold RationalChart.localizationAway localizationAt
    congr 1
    ext z
    constructor
    · rintro ⟨a, ha, b, hb, hbm, rfl⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hbq => hbm ((hqm _).1 hbq), rfl⟩
    · rintro ⟨a, b, hbq, rfl⟩
      exact ⟨a, a.2, b, b.2, fun hbm => hbq ((hqm _).2 hbm), rfl⟩
  rw [heq, Slicing.mem_localizationAt_iff _ q hq]
  constructor
  · rintro ⟨a, b, hbq, rfl⟩
    exact ⟨a, a.2, b, b.2, fun hbm => hbq ((hqm _).2 hbm), rfl⟩
  · rintro ⟨a, ha, b, hb, hbm, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hbq => hbm ((hqm _).1 hbq), rfl⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.tau_mem_integralClosureKtil (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ integralClosureKtil C O₁) : galoisLift C g z ∈ integralClosureKtil C O₁ :=
  ⟨isIntegral_algEquiv_apply (fun x hx => IsLocalizedIntegralClosure.mem_K_of_mem h hx) (galoisLift C g) hz.1, galoisLift_mem_Ktil (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) g hz.2⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.tau_mem_kummerFieldOverK (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ kummerFieldOverK C) : galoisLift C g z ∈ kummerFieldOverK C := by
  have hact := (galoisTowerAndAction_of_rationalChartSetting h.hypC).2.2 (galoisLift C g)
  have hle : (kummerFieldOverK C).map (galoisLift C g : E →ₐ[D.K] E) ≤ kummerFieldOverK C := by
    rw [kummerFieldOverK, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with hw | ⟨i, rfl⟩
    · apply mem_kummerFieldOverK_of_pow_chartRootOrder_eq_one
      show (galoisLift C g w) ^ C.chartRootOrder = 1
      rw [← map_pow, show w ^ C.chartRootOrder = 1 from hw, map_one]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · obtain ⟨ζ, hζ, e⟩ := hact.2.1 j
        show galoisLift C g (C.kummerRoots (Fin.castAdd D.numBoundary j)) ∈ kummerFieldOverK C
        rw [kummerRoots_castAdd]
        rw [show C.xPrimeE j = C.xPrimeE j from rfl] at e
        rw [e]
        refine mul_mem (mem_kummerFieldOverK_of_pow_chartRootOrder_eq_one hζ) ?_
        rw [← kummerRoots_castAdd]; exact kummerRoots_mem_kummerFieldOverK _
      · obtain ⟨ζ, hζ, e⟩ := hact.2.2.1 j
        show galoisLift C g (C.kummerRoots (Fin.natAdd C.r j)) ∈ kummerFieldOverK C
        rw [kummerRoots_natAdd, e]
        refine mul_mem (mem_kummerFieldOverK_of_pow_chartRootOrder_eq_one hζ) ?_
        rw [← kummerRoots_natAdd]; exact kummerRoots_mem_kummerFieldOverK _
  exact hle ⟨z, hz, rfl⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ integralClosureKummerField C O₁) : galoisLift C g z ∈ integralClosureKummerField C O₁ := by
  rw [mem_integralClosureKummerField] at hz ⊢
  exact ⟨isIntegral_algEquiv_apply (fun x hx => IsLocalizedIntegralClosure.mem_K_of_mem h hx) (galoisLift C g) hz.1, IsLocalizedIntegralClosure.tau_mem_kummerFieldOverK h g hz.2⟩

end Basic

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
