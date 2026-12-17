import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UniversalPolynomialTransport
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.EssFiniteTypeSubalgebra
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HullAutomorphism
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SeparableExtension
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics
open Desingularization.SemistableReduction.RegularModels.HullDynamics.HullAlgebraicity

theorem bounded_substitution_invertible {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hH : ExistsHull.{u} k) (hPts : hullPoints.{u} k) (hFV : fiberVolume.{u} k p) (hBig : largeExtension.{u} k) :
    AffineSemistableModels.ConvexHullProperty.{u} k p := by
  intro K P _ _ _ _ _ v η hValuedFieldFinite hThick hnorm hPbig M B₀ a m Ψ hpow hPoly hJP hChartCompatibility
  obtain ⟨y, hyC, hysep⟩ := hPoly.et
  set η' : M →ₐ[k] P := η.comp M.val with hη'
  set B : IntermediateField k M := IntermediateField.comap M.val B₀ with hB
  have hlin : Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => Ψ (y a)) ≠ 0 := by
    rw [linearPart_eq_jacobian]; exact hyC.1
  have hRel : IsRelativelySeparating B y := isRelativelySeparable_of η M B₀ hPoly.le Ψ hPoly.const hPoly.base y hlin hysep
  have hFib : IsFibration B y η' Ψ := by
    refine ⟨⟨hPoly.const, hPoly.contr, fun b hb => hPoly.base b hb⟩, hlin, ?_⟩
    intro Q _ _ _ i hi σ' _ Ψ₁ hctr
    exact exists_universal_polynomial hBig η hPoly y hlin Q i hi σ' Ψ₁ hctr.const hctr.contr
      (fun h hh => hctr.cst h hh)
  have hEss : Algebra.EssFiniteType B M := essFiniteType_subalgebra (p := p) hValuedFieldFinite.1 M a hpow B
  have hJ : JacobianCondition Ψ := by
    obtain ⟨x, hx, hind⟩ := hJP
    exact ⟨x, fun a => (hx a).1, fun a => (hx a).2, hind⟩
  have hCC : ConnectedComponents η' Ψ := hChartCompatibility
  obtain ⟨Q, _, _, _, i, hQbig, hi, hcard⟩ := hBig P (Cardinal.mk (MvPowerSeries (Fin m) P))
  set Ψ' : M →ₐ[k] GlobalFrames.series m Q := mapAlgebra i Ψ with hΨ'
  obtain ⟨H⟩ := hH M P m B y η' Ψ hPbig hRel hFib hEss hJ hCC Q i hQbig hi hcard Ψ' (fun h => rfl)
  obtain ⟨hFVbc, -, -, -⟩ := hFV M P m B y η' Ψ hPbig hRel hFib
  obtain ⟨Ψ'', hΨ''eq, hFibQ''⟩ := hFVbc Q i hi
  have hΨ''Ψ' : Ψ'' = Ψ' := AlgHom.ext fun h => hΨ''eq h
  have hFibQ : IsFibration B y (i.comp η') Ψ' := hΨ''Ψ' ▸ hFibQ''
  obtain ⟨hexFib, -, -, -, hbc⟩ := hPts M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ H
  have hExistsHull : ∀ (E' : AffineSemistableModels.FieldExtensionData k Q), ∃ H' : Hull (E'.i.comp (i.comp η')) (mapAlgebra E'.i Ψ'),
      (∀ h, H'.ex h = map (E'.i : Q →+* E'.Q) (H.ex h)) ∧
      IsFibration B y (E'.i.comp (i.comp η')) (mapAlgebra E'.i Ψ') ∧
      (∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → M),
        supNorm (∑ s, c s • mapAlgebra E'.i Ψ' (h s)) = supNorm (∑ s, c s • H'.ex (h s))) ∧
      (∀ b : Fin m → E'.Q, (∀ l, ‖b l‖ ≤ 1) → ∃ g : E'.Q ≃ₐ[k] E'.Q,
        MemValueGroupHull B (E'.i.comp (i.comp η')) (mapAlgebra E'.i Ψ') g ∧
        ∀ h, g ((E'.i.comp (i.comp η')) h) = evalAt b (H'.ex h)) ∧
      (∀ Ψ₃ : M →ₐ[k] GlobalFrames.series m E'.Q, IsContraction B (E'.i.comp (i.comp η')) Ψ₃ →
        ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ₃ (y a)‖ ≤ ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => mapAlgebra E'.i Ψ' (y a)‖ ∧
        (‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => mapAlgebra E'.i Ψ' (y a)‖ ≤ ‖Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart fun a => Ψ₃ (y a)‖ →
          IsFibration B y (E'.i.comp (i.comp η')) Ψ₃)) := by
    intro E'
    obtain ⟨H', -, hH'ex⟩ := hbc E'.Q E'.i E'.iso (mapAlgebra E'.i Ψ') (fun h => rfl)
    obtain ⟨hbc2, -, -, -⟩ := hFV M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ
    obtain ⟨Ψ₂, hΨ₂eq, hFib2⟩ := hbc2 E'.Q E'.i E'.iso
    have hΨ₂ : Ψ₂ = mapAlgebra E'.i Ψ' := AlgHom.ext fun h => hΨ₂eq h
    rw [hΨ₂] at hFib2
    obtain ⟨-, hsupE, hptsE, -, -⟩ := hPts M E'.Q m B y _ _ E'.big hRel hFib2 H'
    obtain ⟨-, -, hfv3, -⟩ := hFV M E'.Q m B y _ _ E'.big hRel hFib2
    refine ⟨H', hH'ex, hFib2, hsupE, fun b hb => ?_, hfv3⟩
    obtain ⟨g, -, hg, hgη, -, -⟩ := hptsE b hb
    exact ⟨g, hg, hgη⟩
  let E : AffineSemistableModels.FieldExtensionData k P := { Q := Q, big := hQbig, i := i, iso := hi }
  let HD : AffineSemistableModels.NormalHull (E.i.comp η) M B₀ m :=
    { ex := H.ex
      restr := H.restr
      const := fun h => hexFib.ctr.const h
      cls := fun h hh I hI => H.cls h hh I hI
      base := fun h hh => hexFib.ctr.cst h hh
      coord := coordinate_of_mem_hull H
      trans := fun E' z hz => by
        obtain ⟨H', hH'ex, -, hsupE, hpts, -⟩ := hExistsHull E'
        obtain ⟨g, hg, hgη⟩ := hpts z hz
        refine ⟨g, hg.1, fun h => by rw [← hH'ex]; exact hgη h, fun r c h => ?_⟩
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact hg.2.2 r c h
      inv := fun E' g hg r c h => by
        obtain ⟨H', hH'ex, hFib2, hsupE, -, hfv3⟩ := hExistsHull E'
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact supNorm_inv B y _ _ hFib2 hfv3 g hg.1 (fun h => hg.2 _ ⟨h, rfl⟩) r c h }
  exact ⟨E, HD, Ψ', fun h => rfl, ⟨H.hv, isAutomorphism_of_hull H, H.zero, fun h => H.eq h⟩⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics
