import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.EtaleCriterion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem carrierOfBirationalCharts_of_denominatorsAlongUnitSection (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : CoeffSpanProperties vk) (hS : PowerSeriesExtensionProperties vk) (hU : CommutativeAlgebra.LogCharts.EtaleOfFormallyUnramifiedInjective vk) (hF : DenominatorsAlongUnitSection vk) :
    CarrierOfBirationalCharts vk := by
  intro K _ _ A p B₁ B₂ s t hch hk hT hv1 hv2 hu1 hf1 hu2 hf2 hd12 hd21 ha1 ha2
  obtain ⟨-, -, hic, hft⟩ := hB.chart hch
  obtain ⟨θ, -, hθX, hθC, -, -⟩ := hS.til p.τ p.id0
  have i1 : Function.Injective s := CarrierOfBirationalCharts.injective_of_X_C_eq_injective B₁ s (RingHom.id _) Function.injective_id
    (fun i => by simpa using hv1.2.1 i) (fun a => by simpa using hv1.2.2 a)
  have i2 : Function.Injective t := CarrierOfBirationalCharts.injective_of_X_C_eq_injective B₂ t θ.toRingEquiv.toRingHom θ.injective
    (fun i => by rw [hv2.2.1 i]; exact (hθX i).symm) (fun a => by rw [hv2.2.2 a]; exact (hθC a).symm)
  have e1 := CarrierOfBirationalCharts.etale_of_formallyUnramified_of_injective hU A B₁ s i1 hu1 hf1
  have e2 := CarrierOfBirationalCharts.etale_of_formallyUnramified_of_injective hU A B₂ t i2 hu2 hf2
  let Cs : PowerSeriesHom vk K (Fin p.N) := IsScalarTower.toAlgHom k K (MvPowerSeries (Fin p.N) K)
  have hCs : ∀ f, Cs f = C f := fun f => by simp [Cs, MvPowerSeries.algebraMap_apply]
  have hCm : IsDeformationMap Cs := fun f => by rw [hCs]; simp
  have hCk : MapsCoeffsInto Cs A := fun f hf d => by
    classical
    rw [hCs, coeff_C]; split_ifs
    · exact hf
    · exact A.zero_mem
  have hv1' : IsStructureMapThrough Cs A B₁ s := ⟨hv1.1, hv1.2.1, fun a => by rw [hCs]; exact hv1.2.2 a⟩
  have hpm : IsDeformationMap p.τ := p.id0
  have hCL : MapsFieldOfDefinitionToPowerSeries vk ⇑Cs := by
    obtain ⟨L, hL, -⟩ := p.lev
    exact ⟨L, hL, fun f hf d => by rw [hCs]; exact C_mem_seriesWithCoeffsIn hf d⟩
  obtain ⟨e₁, he₁, ce₁, h21⟩ := CarrierOfBirationalCharts.exists_constantCoeff_eq_one_pow_mul_mem hF hch Cs p.τ B₁ B₂ s t hCm hCL hCk hv1' e1 p.lev hv2 e2 hf2 hd21
  obtain ⟨e₂, he₂, ce₂, h12⟩ := CarrierOfBirationalCharts.exists_constantCoeff_eq_one_pow_mul_mem hF hch p.τ Cs B₂ B₁ t s hpm p.lev hk hv2 e2 hCL hv1' e1 hf1 hd12
  obtain ⟨g₁, cg₁, ha1⟩ := ha1
  obtain ⟨g₂, cg₂, ha2⟩ := ha2
  have inv : ∀ F : MvPowerSeries (Fin p.N) K, constantCoeff F = 1 → F * F⁻¹ = 1 := fun F hF1 =>
    MvPowerSeries.mul_inv_cancel F (by rw [hF1]; exact one_ne_zero)
  have cinv : ∀ F : MvPowerSeries (Fin p.N) K, HasCoeffsIn (A : Set K) F → constantCoeff F = 1 →
      HasCoeffsIn (A : Set K) F⁻¹ := fun F hF0 hF1 =>
    (hA.coefIn_inv hF0 (by rw [hF1]; exact ⟨A.one_mem, one_ne_zero, by simpa using A.one_mem⟩)).1
  obtain ⟨E₁, hE₁, ⟨w₁, hw₁, hEw₁⟩, hz₁⟩ := CarrierOfBirationalCharts.exists_adjoin_localizationAway B₁ B₂ he₁ g₁.2 he₂ g₂.2 (inv _ ce₁) (inv _ ce₂)
    (inv _ cg₁) (inv _ cg₂) h21
  obtain ⟨E₂, hE₂, ⟨w₂, hw₂, hEw₂⟩, hz₂⟩ := CarrierOfBirationalCharts.exists_adjoin_localizationAway B₂ B₁ he₂ g₂.2 he₁ g₁.2 (inv _ ce₂) (inv _ ce₁)
    (inv _ cg₂) (inv _ cg₁) h12
  set B := Algebra.adjoin vk.integer ((B₁ : Set (MvPowerSeries (Fin p.N) K)) ∪ B₂ ∪
    ({e₁⁻¹, e₂⁻¹, (g₁ : MvPowerSeries (Fin p.N) K)⁻¹, (g₂ : MvPowerSeries (Fin p.N) K)⁻¹} :
      Set (MvPowerSeries (Fin p.N) K))) with hBdef
  have hS' : Algebra.adjoin vk.integer ((B₂ : Set (MvPowerSeries (Fin p.N) K)) ∪ B₁ ∪
      ({e₂⁻¹, e₁⁻¹, (g₂ : MvPowerSeries (Fin p.N) K)⁻¹, (g₁ : MvPowerSeries (Fin p.N) K)⁻¹} :
        Set (MvPowerSeries (Fin p.N) K))) = B := by
    rw [hBdef]; congr 1; ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe]; tauto
  rw [hS'] at hw₂ hz₂
  have l1 : B₁ ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl hx))
  have l2 : B₂ ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl (Or.inr hx))
  have hinvB : ∀ x ∈ ({e₁⁻¹, e₂⁻¹, (g₁ : MvPowerSeries (Fin p.N) K)⁻¹, (g₂ : MvPowerSeries (Fin p.N) K)⁻¹} :
      Set (MvPowerSeries (Fin p.N) K)), x ∈ B := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  let ι₁ := (Subalgebra.inclusion l1).toRingHom
  let ι₂ := (Subalgebra.inclusion l2).toRingHom
  have et1 := CarrierOfBirationalCharts.etale_inclusion_of_localizationAway l1 hE₁ ⟨w₁, hw₁, hEw₁⟩ hz₁
  have et2 := CarrierOfBirationalCharts.etale_inclusion_of_localizationAway l2 hE₂ ⟨w₂, hw₂, hEw₂⟩ hz₂
  refine ⟨hT, B, ι₁.comp s, ι₂.comp t, ?_, hv1.2.1, hv2.2.1, hv1.2.2, hv2.2.2,
    RingHom.Etale.stableUnderComposition s ι₁ e1 et1, RingHom.Etale.stableUnderComposition t ι₂ e2 et2, ?_⟩
  · have hle : B ≤ CarrierOfBirationalCharts.coeffsIn A := by
      refine Algebra.adjoin_le ?_
      rintro x ((hx | hx) | hx)
      · exact hv1.1 x hx
      · exact hv2.1 x hx
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact cinv _ (hv1.1 _ he₁) ce₁
        · exact cinv _ (hv2.1 _ he₂) ce₂
        · exact cinv _ (hv1.1 _ g₁.2) cg₁
        · exact cinv _ (hv2.1 _ g₂.2) cg₂
    exact fun b hb => hle hb
  · intro q hq hCT b
    have unitB : ∀ (x : MvPowerSeries (Fin p.N) K) (hx : x ∈ B), x⁻¹ ∈ B → x * x⁻¹ = 1 →
        IsUnit (⟨x, hx⟩ : B) := fun x hx hi h =>
      IsUnit.of_mul_eq_one (b := (⟨x⁻¹, hi⟩ : B)) (Subtype.ext h)
    have notin : ∀ (x : MvPowerSeries (Fin p.N) K) (hx : x ∈ B), x⁻¹ ∈ B → x * x⁻¹ = 1 →
        (⟨x, hx⟩ : B) ∉ q := fun x hx hi h hq' =>
      hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hq' (unitB x hx hi h))
    constructor
    · refine CarrierOfBirationalCharts.exists_mul_sub_mem_of_localizationAway s ι₁ ⟨E₁, hE₁⟩ (IsUnit.of_mul_eq_one (b := (⟨w₁, hw₁⟩ : B)) (Subtype.ext hEw₁))
        (fun b => ?_) q ?_ b
      · obtain ⟨m, hm⟩ := hz₁ b b.2
        exact ⟨m, ⟨_, hm⟩, Subtype.ext (by simp [ι₁])⟩
      · have hq1 : (q.comap ι₁).IsPrime := Ideal.comap_isPrime ι₁ q
        refine ha1 (q.comap ι₁) hq1 ?_ (fun b hb => hCT (ι₁ b) hb)
        rw [Ideal.mem_comap]
        exact notin _ (l1 g₁.2) (hinvB _ (by simp)) (inv _ cg₁)
    · refine CarrierOfBirationalCharts.exists_mul_sub_mem_of_localizationAway t ι₂ ⟨E₂, hE₂⟩ (IsUnit.of_mul_eq_one (b := (⟨w₂, hw₂⟩ : B)) (Subtype.ext hEw₂))
        (fun b => ?_) q ?_ b
      · obtain ⟨m, hm⟩ := hz₂ b b.2
        exact ⟨m, ⟨_, hm⟩, Subtype.ext (by simp [ι₂])⟩
      · have hq2 : (q.comap ι₂).IsPrime := Ideal.comap_isPrime ι₂ q
        refine ha2 (q.comap ι₂) hq2 ?_ (fun b hb => hCT (ι₂ b) hb)
        rw [Ideal.mem_comap]
        exact notin _ (l2 g₂.2) (hinvB _ (by simp)) (inv _ cg₂)
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
