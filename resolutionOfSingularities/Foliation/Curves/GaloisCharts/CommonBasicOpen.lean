import Foliation.Curves.GaloisCharts.LocalizationAwayEtale
import Foliation.Curves.GaloisCharts.NormalModelChartsValuation
import Foliation.Compat.Algebra.FiniteCoverOfSpectrum

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra AwaySubalgebras

theorem existsCommonBasicOpen : ExistsCommonBasicOpen.{u} := by
  intro k K _ _ _ A B R₀ hAfg hAfr hAic hBfg hBfr hBic hRA hRB u hu hu0 hui
  rw [isLocalRingOfPiece_iff_mem_spec'] at hRA hRB

  let B' : Subalgebra k K := B ⊔ Algebra.adjoin k ({u, u⁻¹} : Set K)
  have hB'fg : B'.FG := by
    classical
    refine Subalgebra.FG.sup hBfg ⟨{u, u⁻¹}, ?_⟩
    simp
  have hB'R : B' ≤ R₀ := sup_le (le_of_mem_spec hRB)
    (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hu, Set.singleton_subset_iff.2 hui⟩))
  obtain ⟨f1, hf1, hu1, hB1'⟩ := exists_le_away_of_fg hRA hB'fg hB'R
  have hB1 : B ≤ away A f1 := le_sup_left.trans hB1'
  have huA : u ∈ away A f1 := hB1' (le_sup_right (a := B) (Algebra.subset_adjoin (by simp)))
  have huiA : u⁻¹ ∈ away A f1 := hB1' (le_sup_right (a := B) (Algebra.subset_adjoin (by simp)))
  obtain ⟨g1, hg1, hv1, hA1⟩ := exists_le_away_of_fg hRB hAfg (le_of_mem_spec hRA)
  have hf0 := hu1.2.1
  have hg0 := hv1.2.1
  obtain ⟨m, hm⟩ := (mem_away_iff hg1 hg0).1 (hA1 hf1)
  obtain ⟨g, hgd⟩ : ∃ g, g = g1 * (g1 ^ m * f1) := ⟨_, rfl⟩
  have hg : g ∈ B := hgd ▸ mul_mem hg1 hm
  obtain ⟨n, hn⟩ := (mem_away_iff hf1 hf0).1 (hB1 hg)
  obtain ⟨f, hfd⟩ : ∃ f, f = f1 * (f1 ^ n * g) := ⟨_, rfl⟩
  have hf : f ∈ A := hfd ▸ mul_mem hf1 hn
  have hgU : IsUnitIn R₀ g := hgd ▸ isUnitIn_mul hv1 (isUnitIn_mul (isUnitIn_pow hv1 m) hu1)
  have hfU : IsUnitIn R₀ f := hfd ▸ isUnitIn_mul hu1 (isUnitIn_mul (isUnitIn_pow hu1 n) hgU)
  have hg0' := hgU.2.1
  have hf1i' : f1⁻¹ ∈ away A f := by
    have : f1⁻¹ = (f1 ^ n * g) * f⁻¹ := by rw [hfd]; field_simp
    rw [this]; exact mul_mem (le_away A f hn) (inv_mem_away A f)
  have hA1f : away A f1 ≤ away A f := away_le_of_inv_mem (le_away A f) hf1i'
  have heq : away A f = away B g := by
    refine le_antisymm ?_ ?_
    · have hf1i : f1⁻¹ ∈ away B g := by
        have : f1⁻¹ = g1 ^ (m + 1) * g⁻¹ := by rw [hgd]; field_simp; ring
        rw [this]; exact mul_mem (le_away B g (pow_mem hg1 _)) (inv_mem_away B g)
      have hg1i : g1⁻¹ ∈ away B g := by
        have : g1⁻¹ = (g1 ^ m * f1) * g⁻¹ := by rw [hgd]; field_simp
        rw [this]; exact mul_mem (le_away B g hm) (inv_mem_away B g)
      have hAg : A ≤ away B g := hA1.trans (away_le_of_inv_mem (le_away B g) hg1i)
      apply away_le_of_inv_mem hAg
      have : f⁻¹ = f1⁻¹ ^ (n + 1) * g⁻¹ := by rw [hfd, mul_inv, mul_inv, ← inv_pow]; ring
      rw [this]; exact mul_mem (pow_mem hf1i _) (inv_mem_away B g)
    · have hBf : B ≤ away A f := hB1.trans hA1f
      apply away_le_of_inv_mem hBf
      have : g⁻¹ = f1 ^ (n + 1) * f⁻¹ := by rw [hfd]; field_simp; ring
      rw [this]; exact mul_mem (le_away A f (pow_mem hf1 _)) (inv_mem_away A f)
  obtain ⟨hfg0, hfr0, -⟩ := localizationAwayIsEtale k K A hAfg hAfr f hf hfU.2.1
  refine ⟨f, g, awaySubalgebra k A f, hf, hg, hfU.2.1, hg0', hfU.2.2, hgU.2.2, rfl, ?_, ?_, ?_, hfg0, hfr0, ?_⟩
  · rw [awaySubalgebra_eq_away, awaySubalgebra_eq_away, heq]
  · rw [awaySubalgebra_eq_away]; exact hA1f huA
  · rw [awaySubalgebra_eq_away]; exact hA1f huiA
  · let f' : A := ⟨f, hf⟩
    letI := algebraAwaySubalgebra k A f
    haveI : IsLocalization.Away f' (awaySubalgebra k A f) := isLocalization_awaySubalgebra_base k A f' hfU.2.1
    have hM : Submonoid.powers f' ≤ nonZeroDivisors A :=
      powers_le_nonZeroDivisors_of_noZeroDivisors (fun h => hfU.2.1 (congrArg Subtype.val h))
    exact isIntegrallyClosed_of_isLocalization (R := A) (S := awaySubalgebra k A f) (Submonoid.powers f') hM
