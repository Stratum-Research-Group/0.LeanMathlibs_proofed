import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacter
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCoefficient
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.SemistableReduction.SeriesFamilies.TorificationLattice
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacterSupplement
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_nsmul (a : H.wt.ker) (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (n • a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H a ^ n := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacterHom_apply_ofAdd, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacterHom_apply_ofAdd, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_sum {ι : Type} (s : Finset ι) (g : ι → H.wt.ker) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (∑ i ∈ s, g i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (g i) := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.prod_empty, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_add, ih]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent : H.wt.ker := ⟨(H.a₀, 0, H.b₀), H.α_wt⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.coe_nsmul_weightZeroExponent : ((r • _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H : H.wt.ker) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) = (r • H.a₀, 0, -(H.q * H.wt (H.a₀, 0, 0))) := by
  have h1 : H.wt (H.a₀, 0, 0) = -(H.b₀ * H.wt (0, 0, 1)) := by
    have e : ((H.a₀, 0, H.b₀) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) = (H.a₀, 0, 0) + H.b₀ • ((0, 0, 1) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) := by
      ext <;> simp
    have := H.α_wt
    rw [e, map_add, map_zsmul, smul_eq_mul] at this
    linarith
  have h2 : -(H.q * H.wt (H.a₀, 0, 0)) = (r : ℤ) * H.b₀ := by
    rw [h1, ← H.hq]; ring
  rw [h2]
  show r • ((H.a₀, 0, H.b₀) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) = _
  ext <;> simp [nsmul_eq_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isSplitWithOrderUnit_nsmul_weightZeroExponent (hr : 0 < r) (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightGenerators H g) :
    _root_.Desingularization.SemistableReduction.BallFamilies.IsSplitWithOrderUnit {x : H.wt.ker | (x : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g} (r • _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H) :=
  ((_root_.Desingularization.SemistableReduction.BallFamilies.torificationLatticeSplits H.s H.cc r (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.a₀ H.wt H.q H.m₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.positiveOrthant_fg _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.mem_positiveOrthant_of_nsmul_mem _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.closure_positiveOrthant_eq_top _)
    (fun i => le_trans zero_le_one (H.a₀_pos i)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.exists_nsmul_sub_mem_positiveOrthant H.a₀ H.a₀_pos) hr H.hq H.m₁_mem.1
    H.m₁_mem.2.1 H.m₁_mem.2.2).2.2 g hg).2 _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.coe_nsmul_weightZeroExponent H)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.exists_split_weightZeroExponent (hr : 0 < r) (g : Fin r → _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightGenerators H g) :
    ∃ (r₀ f₀ : ℕ) (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) (Q₀ : AddSubmonoid (Fin r₀ → ℤ)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q₀ (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H)).1 ∧ (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H)).2 = 0 ∧
      ∀ x : H.wt.ker, (x : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g ↔ (ψ x).1 ∈ Q₀ ∧ ∀ j, 0 ≤ (ψ x).2 j := by
  obtain ⟨r₀, f₀, ψ, Q₀, hfg, hsat, hgen, hmem, h2, h1, hint⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isSplitWithOrderUnit_nsmul_weightZeroExponent H hr g hg
  have e : ψ (r • _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H) = r • ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H) := map_nsmul ψ _ _
  rw [e] at h2 h1 hint
  simp only [Prod.smul_fst, Prod.smul_snd] at h1 h2 hint
  have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨r₀, f₀, ψ, Q₀, ⟨hfg, hsat, hgen⟩, ⟨hsat _ r hr h1, fun b hb => ?_⟩, ?_, fun x => hmem x⟩
  · obtain ⟨n, hn⟩ := hint b hb
    exact ⟨n * r, by rw [← smul_smul]; exact hn⟩
  · funext j
    have := congrFun h2 j
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left hr0

variable {r₀ f₀ : ℕ} (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis : Fin r₀ → K'ˣ := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacterHom H (Multiplicative.ofAdd (ψ.symm (Pi.single i 1, 0)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroParams : Fin f₀ → K' := fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (ψ.symm (0, Pi.single j 1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.unitMonomial_weightZeroUnitBasis (q : Fin r₀ → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) q = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (ψ.symm (q, 0)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.prodMk_zero_eq_sum_zsmul_single q, map_sum, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacterHom_apply_ofAdd, ofAdd_sum, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, ofAdd_zsmul, map_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_symm_zero_fst (n : Fin f₀ → ℤ) (hn : ∀ j, 0 ≤ n j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (ψ.symm (0, n)) = ∏ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroParams H ψ j ^ (n j).toNat := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.zero_prodMk_eq_sum_nsmul_single n hn, map_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_nsmul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_eq_mul_split (x : H.wt.ker) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H x = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (ψ.symm ((ψ x).1, 0)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (ψ.symm (0, (ψ x).2)) := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_add, ← map_add]
  simp

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacterSupplement
