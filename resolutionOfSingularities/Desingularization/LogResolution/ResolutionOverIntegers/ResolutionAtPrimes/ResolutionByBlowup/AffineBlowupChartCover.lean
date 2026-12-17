import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.AffineBlowupIso
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralOverIdealPower
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

namespace LocalBlowupCriterion

theorem iSup_opensRange_affineBlowupChart_eq_top (D : LocalBlowupCriterion ρ s g d J O) :
    ⨆ a : {a // a ∈ s}, (Desingularization.Blowup.affineBlowupChart J (D.genPow a.2)).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro p _
  obtain ⟨c, hc⟩ := exists_mem_opensRange_affineBlowupChart J p
  obtain ⟨q, rfl⟩ := hc
  have hJγ : ∀ x ∈ J, ∃ u, Desingularization.Blowup.chartRingHom J c x = Desingularization.Blowup.chartRingHom J c (c : R) * u := by
    intro x hx
    refine ⟨Desingularization.Blowup.chartFraction J c ⟨x, hx⟩, ?_⟩
    have h := Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J c ⟨x, hx⟩
    rw [mul_comm]
    exact h
  have : q.asIdeal.IsPrime := q.isPrime
  classical
  have hsp : Ideal.span ((s.image g : Finset R) : Set R) = Ideal.span (g '' (s : Set ι)) := by
    rw [Finset.coe_image]
  obtain ⟨a', ha', u, hu, he⟩ := exists_pow_eq_mul_not_mem_of_isIntegralOverIdeal (Desingularization.Blowup.chartRingHom J c) q.asIdeal (s.image g) d D.hd J
    (by rw [hsp]; exact D.hKJ) (by rw [hsp]; exact D.hJ)
    (Desingularization.Blowup.chartRingHom J c (c : R)) (Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J c) hJγ c c.2 rfl
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  have hfrac : Desingularization.Blowup.chartFraction J c (D.genPow ha) = u := by
    have h1 := Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J c (D.genPow ha)
    have h2 : Desingularization.Blowup.chartRingHom J c (c : R) * (Desingularization.Blowup.chartFraction J c (D.genPow ha) - u) = 0 := by
      rw [mul_sub, mul_comm, ← h1, ← he]
      simp [genPow]
    exact sub_eq_zero.mp
      ((mem_nonZeroDivisors_iff.mp (Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J c)).1 _ h2)
  have hmem := mem_opensRange_affineBlowupChart_of_chartFraction_not_mem J c (D.genPow ha) q (by rw [hfrac]; exact hu)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hmem⟩

theorem isBlowupAlongIdealSheaf (D : LocalBlowupCriterion ρ s g d J O) : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (Desingularization.Blowup.specIdealSheaf J) :=
  D.isBlowupAlongIdealSheaf_of_iSup_opensRange_eq_top D.iSup_opensRange_affineBlowupChart_eq_top

end LocalBlowupCriterion

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
