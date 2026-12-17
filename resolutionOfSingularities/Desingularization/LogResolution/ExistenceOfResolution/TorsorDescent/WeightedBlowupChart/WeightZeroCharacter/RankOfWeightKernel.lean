import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicIndependence
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.ToricPolynomialEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.WeightInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.RankOfWeightKernel
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weight_unitVector_ne_zero (hr : 0 < r) : H.wt (0, 0, 1) ≠ 0 := by
  intro h
  have := H.hq
  rw [h, mul_zero] at this
  exact hr.ne' (by exact_mod_cast this.symm)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.projectToWeightKernel : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc →+ H.wt.ker :=
  AddMonoidHom.mk' (fun y => ⟨H.wt (0, 0, 1) • y - H.wt y • ((0, 0, 1) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc), by
    rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]; ring⟩)
    (fun a b => by
      apply Subtype.ext
      simp only [AddSubgroup.coe_add, map_add, smul_add, add_smul]
      abel)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.rank_add_rank_eq_of_weight_ker_equiv (hr : 0 < r) {r₀ f₀ : ℕ} (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) :
    r₀ + f₀ = H.s + H.cc := by
  have hw := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weight_unitVector_ne_zero H hr
  set ν : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc := (0, 0, 1)
  let A : ((Fin r₀ → ℤ) × (Fin f₀ → ℤ)) × ℤ →+ _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc :=
    (H.wt.ker.subtype.comp ψ.symm.toAddMonoidHom).coprod (zmultiplesHom _ ν)
  let B : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc →+ ((Fin r₀ → ℤ) × (Fin f₀ → ℤ)) × ℤ :=
    (ψ.toAddMonoidHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.projectToWeightKernel H)).prod H.wt
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, n⟩ h
    have h1 : ((ψ.symm v : H.wt.ker) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) + n • ν = 0 := h
    have h2 := congrArg H.wt h1
    rw [map_add, map_zsmul, map_zero, show H.wt (ψ.symm v : H.wt.ker) = 0 from (ψ.symm v).2, zero_add,
      smul_eq_mul] at h2
    have hn : n = 0 := (mul_eq_zero.1 h2).resolve_right hw
    subst hn
    rw [zero_smul, add_zero] at h1
    have hv : ψ.symm v = 0 := Subtype.ext h1
    have : v = 0 := by rw [← ψ.apply_symm_apply v, hv, map_zero]
    rw [this]; rfl
  have hB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro y h
    have h1 : ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.projectToWeightKernel H y) = 0 := congrArg Prod.fst h
    have h2 : H.wt y = 0 := congrArg Prod.snd h
    have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.projectToWeightKernel H y = 0 := by rw [← ψ.symm_apply_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.projectToWeightKernel H y), h1, map_zero]
    have h4 : H.wt (0, 0, 1) • y - H.wt y • ν = 0 := congrArg Subtype.val h3
    rw [h2, zero_smul, sub_zero] at h4
    exact (smul_eq_zero.1 h4).resolve_left hw
  have e1 := LinearMap.finrank_le_finrank_of_injective (f := A.toIntLinearMap) hA
  have e2 := LinearMap.finrank_le_finrank_of_injective (f := B.toIntLinearMap) hB
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at e1 e2
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.rank_add_rank_eq_trdeg_add_one [IsDomain k] [FaithfulSMul k K'] {c : K'} (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f) {r₀ f₀ : ℕ}
    (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) :
    ((r₀ + f₀ : ℕ) : Cardinal.{u}) = Algebra.trdeg k K' + 1 := by
  have h1 := H.rank
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.trdeg_eq_trdeg_add_one_of_transcendental hT.tr hT.top] at h1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.rank_add_rank_eq_of_weight_ker_equiv H hT.pos ψ]
  obtain ⟨m, hm1, hm2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.exists_nat_of_natCast_eq_add_one h1
  have : H.s + H.cc = m := by omega
  rw [this, hm2]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.RankOfWeightKernel
