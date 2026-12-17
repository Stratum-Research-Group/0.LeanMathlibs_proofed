import Foliation.AllRanks.Local.TowerCharts.InvariantRingRegular
namespace Foliation.AllRanks.Local.TowerCharts end Foliation.AllRanks.Local.TowerCharts
namespace Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure end Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts Algebra

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} {O₁ : Subalgebra k E}
variable [CharZero k] (h : IsLocalizedIntegralClosure n ρ D C O₁)

noncomputable def _root_.Foliation.AllRanks.Local.TowerCharts.galoisLiftIntegralClosureKummer (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) : integralClosureKummerField C O₁ →+* integralClosureKummerField C O₁ where
  toFun b := ⟨galoisLift C g b, IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h g b.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

include h

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.mem_R_of_mem_integralClosureKummerField {z : E} (hz : z ∈ integralClosureKummerField C O₁) : z ∈ C.R := IsLocalizedIntegralClosure.integralClosureKtil_le_R h (IsLocalizedIntegralClosure.integralClosureKummerField_le_integralClosureKtil h hz)

theorem _root_.Foliation.AllRanks.Local.TowerCharts.IsLocalizedIntegralClosure.exists_tau_of_isMaximal (M' : Ideal (integralClosureKummerField C O₁)) (hM' : M'.IsMaximal) :
    ∃ g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension, ∀ b : integralClosureKummerField C O₁, b ∈ M' ↔ galoisLift C g (b : E) ∈ C.maximalIdealSet := by
  classical
  haveI := IsLocalizedIntegralClosure.finiteDimensional_Ktil h; haveI := IsLocalizedIntegralClosure.isGalois_Ktil h
  letI := IsLocalizedIntegralClosure.isLocalRing_R h
  haveI : Fintype (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) := Fintype.ofFinite _
  haveI : Fintype (⊤ : Subgroup (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)) := Fintype.ofFinite _
  let Q : (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) → Ideal (integralClosureKummerField C O₁) := fun g =>
    (@maximalIdeal C.R _ (IsLocalizedIntegralClosure.isLocalRing_R h)).comap ((Subalgebra.inclusion fun _ hz => IsLocalizedIntegralClosure.mem_R_of_mem_integralClosureKummerField h hz).toRingHom.comp
      (galoisLiftIntegralClosureKummer h g))
  have memQ : ∀ g b, b ∈ Q g ↔ galoisLift C g (b : E) ∈ C.maximalIdealSet := fun g b =>
    (IsLocalizedIntegralClosure.mem_maximalIdealSet_iff_mem_maximalIdeal h (IsLocalizedIntegralClosure.mem_R_of_mem_integralClosureKummerField h (IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h g b.2))).symm
  by_contra hne
  have hnle : ∀ g, ¬ M' ≤ Q g := by
    intro g hle
    have hQt : Q g ≠ ⊤ := by
      intro htop
      have h1 : (1 : integralClosureKummerField C O₁) ∈ Q g := htop ▸ Submodule.mem_top
      rw [memQ] at h1
      have : galoisLift C g ((1 : integralClosureKummerField C O₁) : E) = 1 := by rw [OneMemClass.coe_one, map_one]
      rw [this] at h1
      exact h1.2 isUnit_one
    have heq : M' = Q g := hM'.eq_of_le hQt hle
    exact hne ⟨g, fun b => by rw [heq, memQ]⟩
  obtain ⟨b, hbM, hbg⟩ := exists_mem_forall_not_mem_primes (1 : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) Q (fun g => Ideal.comap_isPrime _ _) M' hnle
  have hbK : (b : E) ∈ C.chartGaloisExtension := kummerFieldOverK_le_Ktil (IsLocalizedIntegralClosure.hasValueLatticeBasis h) (mem_integralClosureKummerField.1 b.2).2
  set N := galoisNorm C (⊤ : Subgroup (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)) (b : E) with hNdef
  have hNBn : N ∈ integralClosureKummerField C O₁ := prod_mem fun g _ => IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h _ b.2
  have hNK : N ∈ D.K := mem_K_of_forall_galoisLift_fixed (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) (prod_mem fun g _ => galoisLift_mem_Ktil (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) _ hbK)
    (fun g => galoisLift_galoisNorm (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) hbK (Subgroup.mem_top g))
  have hNO : N ∈ O₁ := IsLocalizedIntegralClosure.mem_of_mem_S_of_mem_K h (IsLocalizedIntegralClosure.integralClosureKtil_le_S h (IsLocalizedIntegralClosure.integralClosureKummerField_le_integralClosureKtil h hNBn)) hNK
  have hNm : N ∉ C.maximalIdealSet := by
    intro hm
    obtain ⟨g, -, hgm⟩ := ((IsLocalizedIntegralClosure.prod_mem_R_and_mem_maximalIdealSet_iff h Finset.univ _ (fun g => IsLocalizedIntegralClosure.mem_R_of_mem_integralClosureKummerField h (IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h _ b.2))).2).1 hm
    exact hbg g ((memQ _ _).2 hgm)
  have hNM : (⟨N, hNBn⟩ : integralClosureKummerField C O₁) ∈ M' := by
    obtain ⟨p, hp⟩ : ∃ p ∈ integralClosureKummerField C O₁, N = (b : E) * p :=
      ⟨_, prod_mem fun g _ => IsLocalizedIntegralClosure.tau_mem_integralClosureKummerField h _ b.2, galoisNorm_eq_mul_prod (IsLocalizedIntegralClosure.isValidWithoutGoodOrDensity h) hbK⟩
    obtain ⟨hp, hpe⟩ := hp
    have : (⟨N, hNBn⟩ : integralClosureKummerField C O₁) = b * ⟨_, hp⟩ := Subtype.ext (by rw [Subalgebra.coe_mul]; exact hpe)
    rw [this]; exact M'.mul_mem_right _ hbM

  have hN0 : N ≠ 0 := IsLocalizedIntegralClosure.ne_zero_of_not_mem_maximalIdealSet h hNm
  have hinvR := IsLocalizedIntegralClosure.inv_mem_R_of_not_mem_maximalIdealSet h (IsLocalizedIntegralClosure.mem_R_of_mem h hNO) hNm
  have hinvO : N⁻¹ ∈ O₁ := IsLocalizedIntegralClosure.mem_of_mem_S_of_mem_K h ⟨hinvR, C.chartGaloisExtension.inv_mem (IsLocalizedIntegralClosure.mem_S_of_mem h hNO).2⟩ (D.K.inv_mem hNK)
  have hu : IsUnit (⟨N, hNBn⟩ : integralClosureKummerField C O₁) :=
    IsUnit.of_mul_eq_one ⟨N⁻¹, IsLocalizedIntegralClosure.le_integralClosureKummerField h hinvO⟩ (Subtype.ext (by
      rw [Subalgebra.coe_mul, OneMemClass.coe_one]; exact mul_inv_cancel₀ hN0))
  exact hM'.ne_top (Ideal.eq_top_of_isUnit_mem _ hNM hu)

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
