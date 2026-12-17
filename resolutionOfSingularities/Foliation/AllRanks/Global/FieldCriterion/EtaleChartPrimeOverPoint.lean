import Foliation.AllRanks.Global.FieldCriterion.EtaleChartPointInputs
import Foliation.AllRanks.Global.Stages.EtaleChartPrimesLieOver

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem etaleChartPrimeLiesOverPoint [Desingularization.PerfectBaseField k] (K : IntermediateField k E) : EtaleChartPrimeLiesOverPoint K := by
  intro Y CS hcov B hB Q hQ
  obtain ⟨-, hKB, hloc⟩ := hB
  obtain ⟨c0, σ, B'', Q'', hQ'', hBB, hσB, -, hcap, hetB, -⟩ := hloc Q hQ
  let Bc : Subalgebra k E := CS.chart c0
  let τ : E →ₐ[k] E := σ.toAlgHom.restrictScalars k
  have hτ : ∀ x : Bc, τ x ∈ B'' := fun x => hσB ⟨x, x.2, rfl⟩
  let ψ : Bc →+* B'' :=
    { toFun := fun x => ⟨τ x, hτ x⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let Qc : Ideal Bc := Q''.comap ψ
  have hQc : Qc.IsPrime := Ideal.comap_isPrime ψ Q''
  obtain ⟨R, hR, hlo⟩ := hcov.1 c0 Qc hQc
  have hσK : ∀ x : K, τ (x : E) = (x : E) := fun x => σ.commutes x
  have hform : ∀ r ∈ R, ∃ a b : Bc, b ∉ Qc ∧ ((r : K) : E) = (a : E) / b ∧ ((r : K) : E) = τ a / τ b := by
    intro r hr
    obtain ⟨a, b, hb, hre⟩ := (mem_localizationAt_iff hQc).1 (hlo.1 ⟨r, hr, rfl⟩)
    refine ⟨a, b, hb, hre, ?_⟩
    rw [← hσK r, show ((r : K) : E) = (a : E) / b from hre, map_div₀]
  have hQQ : ∀ b : B, b ∉ Q → (⟨b, hBB b.2⟩ : B'') ∉ Q'' := by
    intro b hb hb''
    have : (b : E) ∈ idealSet Q := hcap ▸ ⟨⟨⟨b, hBB b.2⟩, hb'', rfl⟩, b.2⟩
    obtain ⟨q, hq, hqb⟩ := this
    exact hb (by rw [show b = q from Subtype.ext hqb.symm]; exact hq)
  have hdom1 : ∀ x ∈ Statement.mapToExtension K R, x ∈ locE B'' Q'' := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨a, b, hb, -, he⟩ := hform r hr
    exact (mem_localizationAt_iff hQ'').2 ⟨ψ a, ψ b, hb, he⟩
  have hdom2 : ∀ x ∈ nonUnits (Statement.mapToExtension K R), ¬ IsUnitIn (locE B'' Q'') x := by
    intro x hx hU
    have hxN := hlo.2 hx
    obtain ⟨⟨r, hr, rfl⟩, -⟩ := hx
    obtain ⟨a, b, hb, he1, he2⟩ := hform r hr
    have ha : a ∈ Qc := by
      by_contra ha
      apply hxN.2
      convert Localizations.isUnitIn_div_localizationAt hQc ha hb using 1
      all_goals first | rfl | exact he1
    exact not_isUnitIn_localizationAt_div_of_mem_prime hQ'' (a := ψ a) (b := ψ b) ha hb he2 hU
  have hsub : Statement.mapToExtension K R ≤ locE B Q := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_locE_of_mem_fracE_of_isEtaleOverAt hQ hQ'' hBB hcap hetB (hKB r) (hdom1 _ ⟨r, hr, rfl⟩)
  refine ⟨R, hR, hsub, fun x hx => ⟨hsub hx.1, fun hU => hdom2 x hx ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := hU
  exact ⟨locE_mono_of_prime_trace hBB hQQ h1, h2, locE_mono_of_prime_trace hBB hQQ h3⟩

theorem etaleChartPrimeLiesOverPoint_of_charZero [CharZero k] (K : IntermediateField k E) : EtaleChartPrimeLiesOverPoint K := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  exact etaleChartPrimeLiesOverPoint K

end Foliation.AllRanks.Global.FieldCriterion

end
