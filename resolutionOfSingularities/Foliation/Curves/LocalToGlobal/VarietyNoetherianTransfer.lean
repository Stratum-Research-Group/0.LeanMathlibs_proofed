import Foliation.Curves.LocalToGlobal.IntersectionAsLocalisedNormalisation
import Foliation.Curves.LocalToGlobal.ChartLocalization
import Foliation.Curves.GlobalStep.ModelIdealBasics
import Foliation.Compat.Algebra.ValuativeBlowupProperties

universe u

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification GlobalStep Local.Derivations Local.ThickTowers Local.BoundedCase

section Var

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isNoetherianRing_of_mem_isVariety {W : Model k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsNoetherianRing R := by
  obtain ⟨A, hA, ⟨p, hp, rfl⟩, -⟩ := (isOpenIn_self_of_isVariety' hW).2 R hR
  have := hp
  exact isNoetherianRing_localizationAt A hA p

variable {E : Type u} [Field E] [Algebra k E]

theorem isNoetherianRing_inf_of_comap (ι : K →ₐ[k] E) (Kf : IntermediateField k E) (hKf : ∀ x : E, x ∈ Kf ↔ ∃ a : K, ι a = x)
    (St : Subalgebra k E) (h : IsNoetherianRing (St.comap ι)) :
    IsNoetherianRing (St ⊓ Kf.toSubalgebra : Subalgebra k E) := by
  have heq : (St.comap ι).map ι = St ⊓ Kf.toSubalgebra := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Algebra.mem_inf.2 ⟨ha, (hKf _).2 ⟨a, rfl⟩⟩
    · intro hx
      obtain ⟨hxS, hxK⟩ := Algebra.mem_inf.1 hx
      obtain ⟨a, rfl⟩ := (hKf x).1 hxK
      exact ⟨a, hxS, rfl⟩
  rw [← heq]
  exact isNoetherianRing_of_ringEquiv _
    (Subalgebra.equivMapOfInjective (St.comap ι) ι ι.toRingHom.injective).toRingEquiv

end Var

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

theorem isNoetherianRing_chartInterKummer_inf_functionField [CharZero k] (hA5 : ExistsGaloisStableBlowupOverChart.{u})
    (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) (w : SeminormPoint k K)
    (hw : w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints)
    {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (ι : K →ₐ[k] E) (A₀ : Subalgebra k K) (b : Fin Ch.numIdealGenerators → K)
    (hS : S.IsStandard) (hK : ∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x)
    (hA₀ : IsAffineChart A₀) (hAW : spec A₀ ⊆ W) (hcen : ∃ R ∈ spec A₀, w.HasCenter R) (hSA : S.affineRing = A₀.map ι)
    (hwv : ∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a)
    (hb : ∀ j, b j ∈ A₀ ∧ (∀ R ∈ spec A₀, b j ∈ β R) ∧ Ch.idealGenerators j = ι (b j))
    (hgen : ∀ f ∈ A₀, (∀ R ∈ spec A₀, f ∈ β R) →
      ∃ a : Fin Ch.numIdealGenerators → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j)
    (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (Co : Finset E) (α s : E → E)
    (hH : GaloisChartHypotheses S.affineRing (fun a => ‖S.residueEval a‖) Ch.idealGenerators (S.kummerExtension c) (S.chartInterKummer c M) Co (S.chartMonomialCoord c) α s) :
    IsNoetherianRing (S.chartInterKummer c M ⊓ S.functionField.toSubalgebra : Subalgebra k E) := by
  have : PerfectField k := PerfectField.ofCharZero
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  rw [hSA] at hH
  obtain ⟨J, hJ, -, hy, -⟩ :=
    blowupLemma_in_extension hA5 W hW β hβ w hw A₀ hA₀ hAW hcen ι S.functionField hK hS.isAlgClosed hS.isAlgebraic b Ch.idealGenerators
      (fun j => ⟨(hb j).1, (hb j).2.2⟩) hgen (fun a => ‖S.residueEval a‖) hwv (S.kummerExtension c) (S.chartInterKummer c M) Co
      (S.chartMonomialCoord c) α s hH
  have hW₁ : IsNormalVariety (normalizedBlowup W J) := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hW hJ).1
  exact isNoetherianRing_inf_of_comap ι S.functionField hK _ (isNoetherianRing_of_mem_isVariety hW₁ hy)

theorem exists_integral_fraction_of_mem_chartInterKummer [CharZero k] (hA5 : ExistsGaloisStableBlowupOverChart.{u})
    (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) (w : SeminormPoint k K)
    (hw : w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints)
    {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (ι : K →ₐ[k] E) (A₀ : Subalgebra k K) (b : Fin Ch.numIdealGenerators → K)
    (hS : S.IsStandard) (hK : ∀ x : E, x ∈ S.functionField ↔ ∃ a : K, ι a = x)
    (hA₀ : IsAffineChart A₀) (hAW : spec A₀ ⊆ W) (hcen : ∃ R ∈ spec A₀, w.HasCenter R) (hSA : S.affineRing = A₀.map ι)
    (hwv : ∀ a ∈ A₀, ‖S.residueEval (ι a)‖ = w.v a)
    (hb : ∀ j, b j ∈ A₀ ∧ (∀ R ∈ spec A₀, b j ∈ β R) ∧ Ch.idealGenerators j = ι (b j))
    (hgen : ∀ f ∈ A₀, (∀ R ∈ spec A₀, f ∈ β R) →
      ∃ a : Fin Ch.numIdealGenerators → K, (∀ j, a j ∈ A₀) ∧ f = ∑ j, a j * b j)
    (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (Co : Finset E) (α s : E → E)
    (hH : GaloisChartHypotheses S.affineRing (fun a => ‖S.residueEval a‖) Ch.idealGenerators (S.kummerExtension c) (S.chartInterKummer c M) Co (S.chartMonomialCoord c) α s) :
    ∀ z ∈ S.chartInterKummer c M, ∃ a b : E, a ∈ S.kummerExtension c ∧ IsIntegral (S.chartInterKummer c M ⊓ S.functionField.toSubalgebra : Subalgebra k E) a ∧
      b ∈ S.kummerExtension c ∧ IsIntegral (S.chartInterKummer c M ⊓ S.functionField.toSubalgebra : Subalgebra k E) b ∧ b ≠ 0 ∧
      b⁻¹ ∈ S.chartInterKummer c M ∧ z = a / b := by
  rw [hSA] at hH
  have hStKt : (S.chartInterKummer c M : Set E) ⊆ S.kummerExtension c := hH.2.2.2.1
  have key := inf_subfield_isLocalisation_in_extension hA5 W hW β hβ w hw A₀ hA₀ hAW hcen ι S.functionField hK hS.isAlgClosed hS.isAlgebraic b Ch.idealGenerators
    (fun j => ⟨(hb j).1, (hb j).2.2⟩) hgen (fun a => ‖S.residueEval a‖) hwv (S.kummerExtension c) (S.chartInterKummer c M) Co
    (S.chartMonomialCoord c) α s hH (S.kummerExtension c) le_rfl
  intro z hz
  have hz' : z ∈ ((S.chartInterKummer c M ⊓ ((S.kummerExtension c).restrictScalars k).toSubalgebra : Subalgebra k E) : Set E) :=
    Algebra.mem_inf.2 ⟨hz, hStKt hz⟩
  rw [key] at hz'
  obtain ⟨a, ⟨haK, p, hpm, hpc, hp0⟩, b', ⟨hbK, q, hqm, hqc, hq0⟩, hnu, rfl⟩ := hz'
  have hnu' : b' ≠ 0 ∧ b'⁻¹ ∈ S.chartInterKummer c M := by
    simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not] at hnu
    exact ⟨hnu.1, (Algebra.mem_inf.1 hnu.2).1⟩
  refine ⟨a, b', haK, ?_, hbK, ?_, hnu'.1, hnu'.2, rfl⟩
  · exact (isIntegral_subalgebra_iff_exists_monic _ a).2
      ⟨p, hpm, fun j => Algebra.mem_inf.2 ⟨(hpc j).1, (hpc j).2⟩, hp0⟩
  · exact (isIntegral_subalgebra_iff_exists_monic _ b').2
      ⟨q, hqm, fun j => Algebra.mem_inf.2 ⟨(hqc j).1, (hqc j).2⟩, hq0⟩

end Foliation.Curves.LocalToGlobal
