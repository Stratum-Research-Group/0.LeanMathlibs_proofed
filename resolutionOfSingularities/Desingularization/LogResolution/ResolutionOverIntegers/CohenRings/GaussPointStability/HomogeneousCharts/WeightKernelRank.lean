import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.ToricPolynomialEval
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)

theorem weight_unitVector_ne_zero (hr : 0 < r) : H.wt (0, 0, 1) ≠ 0 := by
  intro h
  have hq := H.hq
  rw [h, mul_zero] at hq
  exact hr.ne' (by exact_mod_cast hq.symm)

noncomputable def projectToWeightKernel : ExponentLattice H.s H.cc →+ H.wt.ker :=
  AddMonoidHom.mk' (fun y => ⟨H.wt (0, 0, 1) • y - H.wt y • ((0, 0, 1) : ExponentLattice H.s H.cc), by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]; ring⟩)
    (fun a b => by
      apply Subtype.ext
      simp only [AddSubgroup.coe_add, map_add, smul_add, add_smul]
      abel)

theorem rank_add_rank_eq_of_weight_ker_equiv (hr : 0 < r) {r₀ f₀ : ℕ} (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) :
    r₀ + f₀ = H.s + H.cc := by
  have hw := weight_unitVector_ne_zero H hr
  set ν : ExponentLattice H.s H.cc := (0, 0, 1)
  let A : ((Fin r₀ → ℤ) × (Fin f₀ → ℤ)) × ℤ →+ ExponentLattice H.s H.cc :=
    (H.wt.ker.subtype.comp ψ.symm.toAddMonoidHom).coprod (zmultiplesHom _ ν)
  let B : ExponentLattice H.s H.cc →+ ((Fin r₀ → ℤ) × (Fin f₀ → ℤ)) × ℤ :=
    (ψ.toAddMonoidHom.comp (projectToWeightKernel H)).prod H.wt
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, n⟩ h
    have h1 : ((ψ.symm v : H.wt.ker) : ExponentLattice H.s H.cc) + n • ν = 0 := h
    have h2 := congrArg H.wt h1
    rw [map_add, map_zsmul, map_zero, show H.wt (ψ.symm v : H.wt.ker) = 0 from (ψ.symm v).2, zero_add,
      smul_eq_mul] at h2
    have hn : n = 0 := (mul_eq_zero.1 h2).resolve_right hw
    subst hn
    rw [zero_smul, add_zero] at h1
    have hv : ψ.symm v = 0 := Subtype.ext h1
    have hv0 : v = 0 := by rw [← ψ.apply_symm_apply v, hv, map_zero]
    rw [hv0]; rfl
  have hB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro y h
    have h1 : ψ (projectToWeightKernel H y) = 0 := congrArg Prod.fst h
    have h2 : H.wt y = 0 := congrArg Prod.snd h
    have h3 : projectToWeightKernel H y = 0 := by rw [← ψ.symm_apply_apply (projectToWeightKernel H y), h1, map_zero]
    have h4 : H.wt (0, 0, 1) • y - H.wt y • ν = 0 := congrArg Subtype.val h3
    rw [h2, zero_smul, sub_zero] at h4
    exact (smul_eq_zero.1 h4).resolve_left hw
  have e1 := LinearMap.finrank_le_finrank_of_injective (f := A.toIntLinearMap) hA
  have e2 := LinearMap.finrank_le_finrank_of_injective (f := B.toIntLinearMap) hB
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at e1 e2
  omega

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
