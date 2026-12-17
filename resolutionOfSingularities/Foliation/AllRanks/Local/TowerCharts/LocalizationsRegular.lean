import Foliation.AllRanks.Local.TowerCharts.MaximalIdealsConjugate
import Foliation.AllRanks.Local.TowerCharts.InertiaTrivialOnKtilde
import Foliation.AllRanks.Local.GradedData.HenselianChartStructure
namespace Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure end Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts Algebra

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} {O₁ : Subalgebra k E}
variable [CharZero k] (h : IsLocalizedIntegralClosure n ρ D C O₁)
include h

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_Ktil_of_mem_localizationAt (M' : Ideal (integralClosureKummerField C O₁)) {z : E} (hz : z ∈ localizationAt (integralClosureKummerField C O₁) M') : z ∈ C.chartGaloisExtension := by
  have : localizationAt (integralClosureKummerField C O₁) M' ≤ (C.chartGaloisExtension.restrictScalars k).toSubalgebra := by
    rw [localizationAt, Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, -, rfl⟩
    exact C.chartGaloisExtension.div_mem (kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) (mem_integralClosureKummerField.1 a.2).2) (kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) (mem_integralClosureKummerField.1 b.2).2)
  exact this hz

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_localizationAt_of_mem_integralClosureKummerField (M' : Ideal (integralClosureKummerField C O₁)) (hM' : M'.IsMaximal) {z : E} (hz : z ∈ integralClosureKummerField C O₁) :
    z ∈ localizationAt (integralClosureKummerField C O₁) M' :=
  Algebra.subset_adjoin ⟨⟨z, hz⟩, 1, fun h1 => hM'.ne_top ((Ideal.eq_top_iff_one _).2 h1), by
    rw [OneMemClass.coe_one, div_one]⟩

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.localizationAt_map_tau_eq_Sn (M' : Ideal (integralClosureKummerField C O₁)) (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)
    (hg : ∀ b : integralClosureKummerField C O₁, b ∈ M' ↔ galoisLift C g (b : E) ∈ C.maximalIdealSet) :
    (localizationAt (integralClosureKummerField C O₁) M').map (((galoisLift C g).restrictScalars k : E ≃ₐ[k] E) : E →ₐ[k] E) = C.Sn := by
  have hK : ∀ b : integralClosureKummerField C O₁, (b : E) ∈ C.chartGaloisExtension := fun b => kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) (mem_integralClosureKummerField.1 b.2).2
  rw [IsLocalizedIntegralClosure.sn_eq_localizationAt_integralClosureKummerField h]
  unfold localizationAt
  rw [AlgHom.map_adjoin]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨a, b, hb, rfl⟩, rfl⟩
    refine Algebra.subset_adjoin ⟨⟨galoisLift C g a, IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h g a.2⟩, ⟨galoisLift C g b, IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h g b.2⟩, ?_, ?_⟩
    · intro hM; exact hb ((hg b).2 ((mem_maximalIdealContractionKummer h _).1 hM))
    · show ((galoisLift C g).restrictScalars k) ((a : E) / b) = galoisLift C g a / galoisLift C g b
      rw [AlgEquiv.restrictScalars_apply, map_div₀]
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, hb, rfl⟩
    refine Algebra.subset_adjoin ⟨_, ⟨⟨galoisLift C g⁻¹ a, IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h _ a.2⟩, ⟨galoisLift C g⁻¹ b, IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h _ b.2⟩,
      ?_, rfl⟩, ?_⟩
    · intro hM'
      rw [hg] at hM'
      apply hb
      rw [mem_maximalIdealContractionKummer]
      have e := galoisLift_galoisLift_inv (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) g (hK b)
      rw [← e]; exact hM'
    · show ((galoisLift C g).restrictScalars k) (galoisLift C g⁻¹ a / galoisLift C g⁻¹ b) = (a : E) / b
      rw [AlgEquiv.restrictScalars_apply, map_div₀, galoisLift_galoisLift_inv (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) g (hK a),
        galoisLift_galoisLift_inv (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) g (hK b)]

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_integralClosureKummerField_of_pow_eq_one {ζ : E} (hζ : ζ ^ C.chartRootOrder = 1) : ζ ∈ integralClosureKummerField C O₁ := by
  rw [mem_integralClosureKummerField]
  refine ⟨IsIntegral.of_pow (chartRootOrder_pos (IsLocalizedIntegralClosure.hasValueLatticeBasis h)) ?_, mem_kummerFieldOverK_of_pow_chartRootOrder_eq_one hζ⟩
  rw [hζ]; exact isIntegral_one

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_isPartOfRegularSystem_kummerRoots_localizationAt (M' : Ideal (integralClosureKummerField C O₁)) (hM' : M'.IsMaximal) :
    ∃ _ : IsRegularLocalRing (localizationAt (integralClosureKummerField C O₁) M'), ∃ nb : Fin (C.r + D.numBoundary) → localizationAt (integralClosureKummerField C O₁) M',
      (∀ i, (nb i : E) = C.kummerRoots i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb := by
  obtain ⟨g, hg⟩ := IsLocalizedIntegralClosure.exists_tau_of_isMaximal h M' hM'
  obtain ⟨hreg, nb, hnb, hbd⟩ := IsLocalizedIntegralClosure.exists_isPartOfRegularSystem_kummerRoots_Sn h
  haveI := hreg
  let e' : E ≃ₐ[k] E := (galoisLift C g).restrictScalars k
  have hmap := IsLocalizedIntegralClosure.localizationAt_map_tau_eq_Sn h M' g hg
  let φ1 := AlgEquiv.subalgebraMap e' (localizationAt (integralClosureKummerField C O₁) M')
  let φ2 := Subalgebra.equivOfEq _ _ hmap
  let ψ0 : localizationAt (integralClosureKummerField C O₁) M' ≃ₐ[k] C.Sn := φ1.trans φ2
  have hψ0 : ∀ x, ((ψ0 x : C.Sn) : E) = galoisLift C g (x : E) := fun x => rfl
  let ψ : C.Sn ≃+* localizationAt (integralClosureKummerField C O₁) M' := ψ0.symm.toRingEquiv
  have hψ : ∀ y : C.Sn, ((ψ y : localizationAt (integralClosureKummerField C O₁) M') : E) = galoisLift C g⁻¹ (y : E) := by
    intro y
    have h1 : galoisLift C g ((ψ y : localizationAt (integralClosureKummerField C O₁) M') : E) = (y : E) := by
      rw [← hψ0]; exact congrArg Subtype.val (ψ0.apply_symm_apply y)
    rw [← h1, galoisLift_inv_galoisLift (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) g (IsLocalizedIntegralClosure.mem_Ktil_of_mem_localizationAt h M' (ψ y).2)]
  haveI : IsRegularLocalRing (localizationAt (integralClosureKummerField C O₁) M') := IsRegularLocalRing.of_ringEquiv ψ

  have hact := (galoisTowerAndAction_of_rationalChartSetting h.hypC).2.2 (galoisLift C g⁻¹)
  have hζ : ∀ i, ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ galoisLift C g⁻¹ (C.kummerRoots i) = ζ * C.kummerRoots i := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [kummerRoots_castAdd]; exact hact.2.1 a
    · rw [kummerRoots_natAdd]; exact hact.2.2.1 b
  choose ζ hζ1 hζ2 using hζ
  have hζ0 : ∀ i, ζ i ≠ 0 := fun i h0 => by
    have := hζ1 i
    rw [h0, zero_pow (chartRootOrder_pos (IsLocalizedIntegralClosure.hasValueLatticeBasis h)).ne'] at this
    exact zero_ne_one this
  have hζinv : ∀ i, (ζ i)⁻¹ ^ C.chartRootOrder = 1 := fun i => by rw [inv_pow, hζ1 i, inv_one]
  let u : Fin (C.r + D.numBoundary) → localizationAt (integralClosureKummerField C O₁) M' := fun i =>
    ⟨(ζ i)⁻¹, IsLocalizedIntegralClosure.mem_localizationAt_of_mem_integralClosureKummerField h M' hM' (IsLocalizedIntegralClosure.mem_integralClosureKummerField_of_pow_eq_one h (hζinv i))⟩
  have hu : ∀ i, IsUnit (u i) := fun i =>
    IsUnit.of_mul_eq_one (⟨ζ i, IsLocalizedIntegralClosure.mem_localizationAt_of_mem_integralClosureKummerField h M' hM' (IsLocalizedIntegralClosure.mem_integralClosureKummerField_of_pow_eq_one h (hζ1 i))⟩ : localizationAt (integralClosureKummerField C O₁) M')
      (Subtype.ext (by rw [Subalgebra.coe_mul, OneMemClass.coe_one]; exact inv_mul_cancel₀ (hζ0 i)))
  refine ⟨inferInstance, fun i => u i * ψ (nb i), fun i => ?_, isPartOfRegularSystem_ringEquiv_unit_mul ψ nb hbd u hu⟩
  rw [Subalgebra.coe_mul, hψ, hnb, hζ2]
  show (ζ i)⁻¹ * (ζ i * C.kummerRoots i) = C.kummerRoots i
  rw [← mul_assoc, inv_mul_cancel₀ (hζ0 i), one_mul]

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.g1_mem (i : Fin (C.r + D.numBoundary)) : C.kummerRadicands i ∈ O₁ := by
  have hA := IsLocalizedIntegralClosure.hasValueLatticeBasis h
  have hV := IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h
  have hS4 := h.hypC.2.2.2.2.2.2
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have e : C.kummerRadicands (Fin.castAdd D.numBoundary a) = C.xPrimeE a ^ C.chartRootOrder := by simp [RationalChart.kummerRadicands, RationalChart.xPrimeE]
    rw [e]
    refine IsLocalizedIntegralClosure.mem_of_mem_S_of_mem_K h ⟨C.R.pow_mem (C.monomialParam a).2 _, (show C.xPrimeE a ^ C.chartRootOrder ∈ C.chartGaloisExtension from pow_mem (GaloisDescent.xPrimeE_mem_Ktil a) C.chartRootOrder)⟩ (xPrimeE_pow_chartRootOrder_mem_K hA a)
  · have e : C.kummerRadicands (Fin.natAdd C.r b) = C.sigmaE b ^ C.chartRootOrder := by simp [RationalChart.kummerRadicands, RationalChart.sigmaE]
    rw [e]
    refine IsLocalizedIntegralClosure.mem_of_mem_S_of_mem_K h ⟨C.R.pow_mem (C.boundaryParam b).2 _, (show C.sigmaE b ^ C.chartRootOrder ∈ C.chartGaloisExtension from pow_mem (GaloisDescent.sigmaE_mem_Ktil hA b) C.chartRootOrder)⟩ ?_
    have hn := hA.2.2.2.2.2.2.2.2.2 b
    have hne : C.laurentMonomial (C.boundaryExponent b) ≠ 0 := laurentMonomial_ne_zero hA _
    have hsg : C.sigmaE b = D.n b / C.laurentMonomial (C.boundaryExponent b) := by
      rw [hn, mul_div_assoc, div_self hne, mul_one]; rfl
    rw [hsg, div_pow]
    refine D.K.div_mem ?_ ?_
    · obtain ⟨d, hd⟩ := hS4.1
      rw [hd, pow_mul]
      exact pow_mem (n_pow_rootOrder_mem_K hV b) _
    · unfold RationalChart.laurentMonomial
      rw [← Finset.prod_pow]
      refine prod_mem fun j _ => ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      exact zpow_mem (xPrimeE_pow_chartRootOrder_mem_K hA j) _

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.kummerRoots_pow_mp_eq_kummerRadicands (i : Fin (C.r + D.numBoundary)) : C.kummerRoots i ^ C.chartRootOrder = C.kummerRadicands i := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [RationalChart.kummerRadicands, RationalChart.kummerRoots]
  · simp [RationalChart.kummerRadicands, RationalChart.kummerRoots]

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.regularLocalizationOfNormalization : RegularLocalizationOfNormalization D C O₁ := by
  refine ⟨⟨maximalIdealContractionKummer h, IsLocalizedIntegralClosure.maximalIdealContractionKummer_isMaximal h, IsLocalizedIntegralClosure.sn_eq_localizationAt_integralClosureKummerField h⟩, ⟨IsLocalizedIntegralClosure.sn_le_S h, IsLocalizedIntegralClosure.essentiallyEtale_Sn_S h⟩, IsLocalizedIntegralClosure.exists_isPartOfRegularSystem_kummerRoots_Sn h,
    ⟨IsLocalizedIntegralClosure.sn_le_R h, IsLocalizedIntegralClosure.localIndEtale_Sn_R h⟩, ?_⟩
  exact ⟨chartRootOrder_pos (IsLocalizedIntegralClosure.hasValueLatticeBasis h), IsLocalizedIntegralClosure.g1_mem h, IsLocalizedIntegralClosure.kummerRoots_pow_mp_eq_kummerRadicands h, fun M' hM' => IsLocalizedIntegralClosure.exists_isPartOfRegularSystem_kummerRoots_localizationAt h M' hM'⟩

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts

theorem l1P1_6CSt_of_l1P1_2CSt_of_l1P1_5CSt (h2 : IntegralPartEtaleRegularHolds.{u}) (h5 : InertiaFixingBoundaryTrivialHolds.{u}) : NormalizedPartWeakDataHolds.{u} := by
  intro k Ω E _ _ _ _ _ _ _ D n ρ C hH O₁ hO hS
  exact IsLocalizedIntegralClosure.regularLocalizationOfNormalization ⟨hH, h2 k Ω E D n ρ C hH, h5 k Ω E D n ρ C hH, hO, hS⟩

theorem l1P1_6CSt : NormalizedPartWeakDataHolds.{u} :=
  l1P1_6CSt_of_l1P1_2CSt_of_l1P1_5CSt (rationalChartLocalStructure_of_indEtaleStructure GradedData.henselianChartStructure) (inertiaFixingBoundaryTrivialHolds_of_localEtaleStructure GradedData.henselianChartStructure)

end Foliation.AllRanks.Local.TowerCharts
