import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCoefficient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightInvariantSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.CharacterUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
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

theorem exists_algebraMap_eq_character (a : H.wt.ker) : ∃ g : K', H.χ a = algebraMap K' K'' g := by
  obtain ⟨g, hg⟩ := H.χ_wt a
  have ha : H.wt a = 0 := a.2
  exact ⟨g, by rw [hg, ha, zpow_zero, mul_one]⟩

noncomputable def weightZeroCharacter (a : H.wt.ker) : K' := Classical.choose (exists_algebraMap_eq_character H a)

theorem algebraMap_weightZeroCharacter (a : H.wt.ker) : algebraMap K' K'' (weightZeroCharacter H a) = H.χ a :=
  (Classical.choose_spec (exists_algebraMap_eq_character H a)).symm

theorem weightZeroCharacter_add (a b : H.wt.ker) : weightZeroCharacter H (a + b) = weightZeroCharacter H a * weightZeroCharacter H b := by
  apply (algebraMap K' K'').injective
  rw [map_mul, algebraMap_weightZeroCharacter, algebraMap_weightZeroCharacter, algebraMap_weightZeroCharacter]
  exact H.χ_add a b

theorem weightZeroCharacter_zero : weightZeroCharacter H 0 = 1 := by
  apply (algebraMap K' K'').injective
  rw [map_one, algebraMap_weightZeroCharacter]
  exact H.χ_zero

theorem weightZeroCharacter_ne_zero (a : H.wt.ker) : weightZeroCharacter H a ≠ 0 := by
  intro h
  apply H.χ_ne a
  rw [← algebraMap_weightZeroCharacter, h, map_zero]

noncomputable def weightZeroCharacterHom : Multiplicative H.wt.ker →* K'ˣ where
  toFun a := Units.mk0 (weightZeroCharacter H (Multiplicative.toAdd a)) (weightZeroCharacter_ne_zero H _)
  map_one' := by ext; simp [weightZeroCharacter_zero]
  map_mul' a b := by ext; simp [weightZeroCharacter_add]

theorem coe_weightZeroCharacterHom (a : H.wt.ker) : ((weightZeroCharacterHom H (Multiplicative.ofAdd a) : K'ˣ) : K') = weightZeroCharacter H a := rfl

theorem weightZeroCharacter_nsmul (a : H.wt.ker) (n : ℕ) : weightZeroCharacter H (n • a) = weightZeroCharacter H a ^ n := by
  rw [← coe_weightZeroCharacterHom, ← coe_weightZeroCharacterHom, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem weightZeroCharacter_sum {ι : Type} (s : Finset ι) (g : ι → H.wt.ker) : weightZeroCharacter H (∑ i ∈ s, g i) = ∏ i ∈ s, weightZeroCharacter H (g i) := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.prod_empty, weightZeroCharacter_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, weightZeroCharacter_add, ih]

def boundaryExponent : H.wt.ker := ⟨(H.a₀, 0, H.b₀), H.α_wt⟩

theorem coe_nsmul_boundaryExponent : ((r • boundaryExponent H : H.wt.ker) : ExponentLattice H.s H.cc) = (r • H.a₀, 0, -(H.q * H.wt (H.a₀, 0, 0))) := by
  have h1 : H.wt (H.a₀, 0, 0) = -(H.b₀ * H.wt (0, 0, 1)) := by
    have e : ((H.a₀, 0, H.b₀) : ExponentLattice H.s H.cc) = (H.a₀, 0, 0) + H.b₀ • ((0, 0, 1) : ExponentLattice H.s H.cc) := by
      ext <;> simp
    have := H.α_wt
    rw [e, map_add, map_zsmul, smul_eq_mul] at this
    linarith
  have h2 : -(H.q * H.wt (H.a₀, 0, 0)) = (r : ℤ) * H.b₀ := by
    rw [h1, ← H.hq]; ring
  rw [h2]
  show r • ((H.a₀, 0, H.b₀) : ExponentLattice H.s H.cc) = _
  ext <;> simp [nsmul_eq_mul]

theorem isSplitWithOrderUnit_ker (hr : 0 < r) (g : Fin r → ExponentLattice H.s H.cc) (hg : IsMonomialGeneratorFamily H g) :
    IsSplitWithOrderUnit {x : H.wt.ker | (x : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g} (r • boundaryExponent H) :=
  ((torificationLatticeSplitting H.s H.cc r (positiveOrthant H.s) H.a₀ H.wt H.q H.m₁ (PositiveOrthantMonomials.positiveOrthant_fg _) (PositiveOrthantMonomials.mem_positiveOrthant_of_nsmul_mem _) (PositiveOrthantMonomials.closure_positiveOrthant_eq_top _)
    (fun i => le_trans zero_le_one (H.a₀_pos i)) (PositiveOrthantMonomials.exists_nsmul_sub_mem_positiveOrthant H.a₀ H.a₀_pos) hr H.hq H.m₁_mem.1
    H.m₁_mem.2.1 H.m₁_mem.2.2).2.2 g hg).2 _ (coe_nsmul_boundaryExponent H)

theorem exists_kernel_equiv_toric_prod_orthant (hr : 0 < r) (g : Fin r → ExponentLattice H.s H.cc) (hg : IsMonomialGeneratorFamily H g) :
    ∃ (r₀ f₀ : ℕ) (ψ : H.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f₀ → ℤ)) (Q₀ : AddSubmonoid (Fin r₀ → ℤ)),
      IsToric Q₀ ∧ IsInterior Q₀ (ψ (boundaryExponent H)).1 ∧ (ψ (boundaryExponent H)).2 = 0 ∧
      ∀ x : H.wt.ker, (x : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g ↔ (ψ x).1 ∈ Q₀ ∧ ∀ j, 0 ≤ (ψ x).2 j := by
  obtain ⟨r₀, f₀, ψ, Q₀, hfg, hsat, hgen, hmem, h2, h1, hint⟩ := isSplitWithOrderUnit_ker H hr g hg
  have e : ψ (r • boundaryExponent H) = r • ψ (boundaryExponent H) := map_nsmul ψ _ _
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

noncomputable def chartUnit : Fin r₀ → K'ˣ := fun i => weightZeroCharacterHom H (Multiplicative.ofAdd (ψ.symm (Pi.single i 1, 0)))

noncomputable def chartParameter : Fin f₀ → K' := fun j => weightZeroCharacter H (ψ.symm (0, Pi.single j 1))

theorem unitMonomial_chartUnit (q : Fin r₀ → ℤ) : unitMonomial (chartUnit H ψ) q = weightZeroCharacter H (ψ.symm (q, 0)) := by
  unfold unitMonomial chartUnit
  rw [PositiveOrthantMonomials.prodMk_zero_eq_sum_zsmul_single q, map_sum, ← coe_weightZeroCharacterHom, ofAdd_sum, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, ofAdd_zsmul, map_zpow]

theorem weightZeroCharacter_symm_snd_eq_prod (n : Fin f₀ → ℤ) (hn : ∀ j, 0 ≤ n j) :
    weightZeroCharacter H (ψ.symm (0, n)) = ∏ j, chartParameter H ψ j ^ (n j).toNat := by
  rw [PositiveOrthantMonomials.zero_prodMk_eq_sum_nsmul_single n hn, map_sum, weightZeroCharacter_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_nsmul, weightZeroCharacter_nsmul]
  rfl

theorem weightZeroCharacter_eq_fst_mul_snd (x : H.wt.ker) :
    weightZeroCharacter H x = weightZeroCharacter H (ψ.symm ((ψ x).1, 0)) * weightZeroCharacter H (ψ.symm (0, (ψ x).2)) := by
  rw [← weightZeroCharacter_add, ← map_add]
  simp

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
