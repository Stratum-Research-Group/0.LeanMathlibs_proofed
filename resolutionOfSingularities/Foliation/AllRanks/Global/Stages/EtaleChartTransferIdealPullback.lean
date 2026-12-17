import Foliation.AllRanks.Global.Stages.EtaleChartTransferOfLocalInputs
import Foliation.AllRanks.Global.Stages.PullbackIdealComparison

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleChartTransfer

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep Stages EtaleChartTransfer

set_option linter.style.haveILetI false

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_liesOver_of_isEtaleChart [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) {Good : CoverGoodness k E}
    {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K} {V Y : Model k K} {CS : ChartSystem k E K}
    (hCP : IsCoveredPair K Good F X π V Y CS) (B : Subalgebra k E) (hB : IsEtaleChart K CS.toChartFamily B) :
    ∀ Q : Ideal B, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K B Q R := by
  intro Q hQ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWm := hCP.2.2.2.1
  have hcp := hCP.2.2.2.2.2.2.2.2.1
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
  obtain ⟨R, hR, hlo⟩ := exists_liesOver_of_toE_le K hWm (hcp c0).2.1 ((hcp c0).2.2.1.1.trans (hcp c0).2.2.2.2.2.1) Qc hQc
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

theorem idealPullbackQuasiCoherent (Good : CoverGoodness k E) : IdealPullbackQuasiCoherent Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov B hB Bi hBBi Q hQ R hR hlo r hr
  haveI := hk
  haveI : CharZero k := hk0
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hXv : IsNormalVariety X := hcov.2.1
  have hπ : IsCoherentIdeal X π := hcov.2.2.1
  have hEt := exists_liesOver_of_isEtaleChart K hcov B hB
  let P : Ideal B := Q.comap (Subalgebra.inclusion hBBi)
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨R', hR', hlo'⟩ := hEt P hP
  have hloQ : LiesOverPoint K Bi Q R' := CentreLocus.dominates_trans (EtaleChartTransfer.dominates_locE_comap hBBi hQ) hlo'
  have e : R' = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ hR' hR hloQ hlo
  rw [e] at hlo'
  have h1 : ((r : K) : E) ∈ spanIn (locE B P) (idealOnChart K X π B) :=
    idealStalkE_subset_spanIn_idealOnChart K hXv hπ hEt P hP R hR hlo' ⟨r, hr, rfl⟩
  exact spanIn_mono (EtaleChartTransfer.dominates_locE_comap hBBi hQ).1 subset_rfl h1

theorem tangentStableOnEtaleCharts_of_tangentGeneratedAlongEtale (Good : CoverGoodness k E) (hLoc : TangentGeneratedAlongEtale Good) : TangentStableOnEtaleCharts Good :=
  tangentStableOnEtaleCharts_of_tangentGenerated_of_idealPullback Good hLoc (idealPullbackQuasiCoherent Good)

end Foliation.AllRanks.Global.Stages.EtaleChartTransfer
