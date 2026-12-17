import Foliation.AllRanks.Global.Assembly.TangentFormsPreserveChart

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

set_option maxHeartbeats 1000000 in
theorem localizationAt_eq_localization_offBoundary (R : Hironaka.ResolutionRule.{u}) (P : PrincipalizationRule.{u}) (k E : Type u) [Field k]
    [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (L : IntermediateField k E) (D : Subalgebra k E) (hD : D.FG) (f : D)
    (Bq : Subalgebra k E) (r : ℕ) (x : Fin r → Bq) (H : FreeTangentModuleHypotheses R P k E K F L D hD f Bq r x)
    (p : Ideal Bq) [hp : p.IsMaximal] (hpf : ¬ ∃ a ∈ p, (a : E) = (f : E)) :
    ∃ Pr : Ideal D, Pr.IsPrime ∧ f ∉ Pr ∧ (∀ d : D, d ∈ Pr ↔ ∃ b ∈ p, (b : E) = d) ∧
      localizationAt Bq p = localizationAt D Pr := by
  obtain ⟨hR, hP, hK, -, -, hDi, -, -, hDK, hf0, hσ, hsm, -, -, hDB, -, -, hloc, -, -⟩ := H
  haveI := hp.isPrime
  let ι : D →+* Bq := (Subalgebra.inclusion hDB).toRingHom
  let Pr : Ideal D := p.comap ι
  haveI hPr : Pr.IsPrime := Ideal.comap_isPrime ι p
  have hfPr : f ∉ Pr := fun h => hpf ⟨ι f, h, rfl⟩
  have hiff : ∀ d : D, d ∈ Pr ↔ ∃ b ∈ p, (b : E) = d := by
    intro d
    constructor
    · intro h; exact ⟨ι d, h, rfl⟩
    · rintro ⟨b, hb, he⟩
      have : ι d = b := Subtype.ext he.symm
      show ι d ∈ p
      rw [this]; exact hb
  obtain ⟨-, hdom⟩ := resolvedLocalRingsIsoOffDivisor R hR P hP k E K hK D hD hDi hDK f hf0 hσ Pr hPr hfPr (hsm Pr hPr hfPr)
    (localizationAt D Pr) (Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet D Pr)
  have hmemB := hloc _ ⟨p, hp.isPrime, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq p⟩
  have hsub : ((localizationAt D Pr : Subalgebra k E) : Set E) ⊆ (localizationAt Bq p : Set E) := by
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet]
    rintro z ⟨a, b, hb, rfl⟩
    exact ⟨ι a, ι b, hb, rfl⟩
  refine ⟨Pr, hPr, hfPr, hiff, hdom _ hmemB ⟨hsub, fun z hz => ?_⟩⟩
  constructor
  · rintro (h0 | hinv)
    · exact Or.inl h0
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    right
    have hz' : z ∈ ((localizationAt D Pr : Subalgebra k E) : Set E) := hz
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet] at hz'
    obtain ⟨a, b, hb, rfl⟩ := hz'
    have ha0 : (a : E) ≠ 0 := fun h => hz0 (by rw [h, zero_div])
    have hb0 : (b : E) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact Pr.zero_mem)
    have haP : a ∈ Pr := by
      by_contra ha
      apply hinv
      have : ((a : E) / b)⁻¹ ∈ ((localizationAt D Pr : Subalgebra k E) : Set E) := by
        rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet, inv_div]; exact ⟨b, a, ha, rfl⟩
      exact this
    intro h
    have h' : ((a : E) / b)⁻¹ ∈ ((localizationAt Bq p : Subalgebra k E) : Set E) := h
    rw [Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet, inv_div] at h'
    obtain ⟨c, s, hs, hcs⟩ := h'
    have hs0 : (s : E) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem)
    have hE : (b : E) * s = a * c := by
      field_simp at hcs
      linear_combination hcs
    have hB : ι b * s = ι a * c := Subtype.ext (by push_cast; exact hE)
    have hm : ι b * s ∈ p := by rw [hB]; exact Ideal.mul_mem_right _ _ haP
    rcases hp.isPrime.mem_or_mem hm with h1 | h1
    · exact hb h1
    · exact hs h1
  · rintro (h0 | hinv)
    · exact Or.inl h0
    · exact Or.inr fun h => hinv (hsub h)

end Foliation.AllRanks.Global.Assembly
