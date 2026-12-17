import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleModelLevels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.UniformizerFormFactorization
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem etaleCarrierEventuallyDefinedOverForm : EtaleCarrierEventuallyDefinedOverForm.{u} := by
  intro kk _ g K _ _ L₀ A N B s hA hB hX hC hs
  classical
  let τ : K →ₐ[g.Eb] MvPowerSeries (Fin N) K := (Algebra.ofId K (MvPowerSeries (Fin N) K)).restrictScalars g.Eb
  have hτ : ∀ f, τ f = C f := fun f => by
    show algebraMap K (MvPowerSeries (Fin N) K) f = C f
    rw [MvPowerSeries.algebraMap_apply]; rfl
  have hM : IsMoveOverForm L₀ (⇑τ) := fun y d => by
    rw [hτ, coeff_C]
    split_ifs
    · exact ⟨y, rfl⟩
    · exact ⟨0, map_zero _⟩
  have hK : ∀ f ∈ (A : Set K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A : Set K) (τ f) := fun f hf d => by
    rw [hτ, coeff_C]
    split_ifs
    · exact hf
    · exact A.zero_mem
  obtain ⟨L₁, Y, h01, -, hcl, hmod⟩ := EtaleDescent.eventually_exists_etale_model τ A B s L₀ hM hK hB hX (fun a => by rw [hC, hτ]) hs ∅
  obtain ⟨L₂, h12, hch, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₁ A hA 0
  refine ⟨L₂, h01.trans h12, fun L hL => ?_⟩
  have hchL : IsChartDefinedOverForm L A := (hasFormMonotone kk g K L₂ L hL).1 A hch
  obtain ⟨B', _, t', φ, -, -, -, -, hY, -, hφ⟩ := hmod L (h12.trans hL)
  refine le_antisymm ?_ (Algebra.adjoin_le fun b hb => hb.1)
  set D := Algebra.adjoin g.vE.integer {b | b ∈ B ∧ IsSeriesOverForm L b} with hD
  have hle : Subring.closure (Set.range s ∪ Y) ≤ D.toSubring.comap B.val.toRingHom := by
    rw [Subring.closure_le]
    rintro w (⟨p, rfl⟩ | hw)
    · show ((s p : B) : MvPowerSeries (Fin N) K) ∈ D
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [hC]
        obtain ⟨n, c, b, hcb, hrep⟩ := exists_eq_sum_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra A) (a : K) (hchL ▸ a.2)
        rw [hrep, map_sum]
        refine D.sum_mem fun i _ => ?_
        have h1 : (C (algebraMap g.Eb K (c i) * L.incl (b i)) : MvPowerSeries (Fin N) K) =
            (⟨c i, (hcb i).1⟩ : g.vE.integer) • (C (L.incl (b i)) : MvPowerSeries (Fin N) K) := by
          rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, map_mul]; rfl
        rw [h1]
        refine D.smul_mem (Algebra.subset_adjoin ⟨?_, fun d => ?_⟩) _
        · have := (s (MvPolynomial.C ⟨L.incl (b i), (hcb i).2⟩)).2
          rwa [hC] at this
        · rw [coeff_C]
          split_ifs
          · exact ⟨b i, rfl⟩
          · exact ⟨0, map_zero _⟩
      | add p q hp hq => rw [RingHom.map_add]; exact D.add_mem hp hq
      | mul_X p j hp =>
        rw [map_mul]
        refine D.mul_mem hp (Algebra.subset_adjoin ⟨(s _).2, fun d => ?_⟩)
        rw [hX, coeff_X]
        split_ifs
        · exact ⟨1, map_one _⟩
        · exact ⟨0, map_zero _⟩
    · obtain ⟨z, rfl⟩ := hY w hw
      refine Algebra.subset_adjoin ⟨(φ z).2, fun d => ?_⟩
      exact RingHom.mem_fieldRange.mp ((EtaleDescent.mem_range_levelInclusion_iff L A _).mp (hφ z d)).2
  intro b hb
  have : (⟨b, hb⟩ : B) ∈ Subring.closure (Set.range s ∪ Y) := by rw [hcl]; trivial
  exact hle this

end Desingularization.SemistableReduction.LevelIdeals
