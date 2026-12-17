import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydisc
import Desingularization.SemistableReduction.TaylorPolydiscs.EssentiallyFiniteType
import Desingularization.SemistableReduction.TaylorPolydiscs.CoordinateAutomorphism
import Desingularization.SemistableReduction.TaylorPolydiscs.SeparatingTranscendenceBasis
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs
open Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

theorem existsHullOver_of_existsTateExpansionHull {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hH : ExistsTateExpansionHull.{u} k) (hPts : TateExpansionHullPoints.{u} k) (hFV : UniversalPolydiscFiberBaseChangeAndVolume.{u} k p) (hBig : ExistsBigExtension.{u} k) :
    AffinoidFrames.ExistsHullOver.{u} k p := by
  intro K P _ _ _ _ _ v η hValuedFunctionField hThick hnorm hPbig M B₀ a m Ψ hpow hPoly hJP hΨ
  obtain ⟨y, hyC, hysep⟩ := hPoly.et
  set η' : M →ₐ[k] P := η.comp M.val with hη'
  set B : IntermediateField k M := IntermediateField.comap M.val B₀ with hB
  have hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0 := by
    rw [jacobianAtOrigin_eq_constantCoeff_jacobian]; exact hyC.1
  have hPtriv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1 := hPbig.triv
  have hRel : IsSeparatingTranscendenceBasisOver B y := isSeparatingTranscendenceBasisOver_of_jacobian_ne_zero η M B₀ hPoly.le Ψ hPoly.const hPoly.base y hlin hysep
  have hFib : IsUniversalPolydiscFiber B y η' Ψ := by
    refine ⟨⟨hPoly.const, hPoly.contr, fun b hb => hPoly.base b hb⟩, hlin, ?_⟩
    intro Q _ _ _ i hi σ' _ Ψ₁ hctr
    exact exists_subst_eq_of_isUniversalPolydisc hBig η hPtriv hPoly y hlin Q i hi σ' Ψ₁ hctr.const hctr.contr
      (fun h hh => hctr.cst h hh)
  have hEss : Algebra.EssFiniteType B M := essFiniteType_of_pow_mem (p := p) hValuedFunctionField.1 M a hpow B
  have hJ : HasIndependentSpanCoords Ψ := by
    obtain ⟨x, hx, hind⟩ := hJP
    exact ⟨x, fun a => (hx a).1, fun a => (hx a).2, hind⟩
  have hCC : NormCoeffLtNormBase η' Ψ := hΨ
  obtain ⟨Q, _, _, _, i, hQbig, hi, hcard⟩ := hBig P hPtriv (Cardinal.mk (MvPowerSeries (Fin m) P))
  set Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := mapCoeffs i Ψ with hΨ'
  obtain ⟨H⟩ := hH M P m B y η' Ψ hPbig hRel hFib hEss hJ hCC Q i hQbig hi hcard Ψ' (fun h => rfl)
  obtain ⟨hFVbc, -, -, -⟩ := hFV M P m B y η' Ψ hPbig hRel hFib
  obtain ⟨Ψ'', hΨ''eq, hFibQ''⟩ := hFVbc Q i hi
  have hΨ''Ψ' : Ψ'' = Ψ' := AlgHom.ext fun h => hΨ''eq h
  have hFibQ : IsUniversalPolydiscFiber B y (i.comp η') Ψ' := hΨ''Ψ' ▸ hFibQ''
  obtain ⟨hexFib, -, -, -, hbc⟩ := hPts M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ H
  have hExistsHullExt : ∀ (E' : AffinoidFrames.BigIsometricExtension k Q), ∃ H' : TateExpansionHull (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ'),
      (∀ h, H'.ex h = map (E'.i : Q →+* E'.Q) (H.ex h)) ∧
      IsUniversalPolydiscFiber B y (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ') ∧
      (∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → M),
        Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • mapCoeffs E'.i Ψ' (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H'.ex (h s))) ∧
      (∀ b : Fin m → E'.Q, (∀ l, ‖b l‖ ≤ 1) → ∃ g : E'.Q ≃ₐ[k] E'.Q,
        IsSupNormStabilizing B (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ') g ∧
        ∀ h, g ((E'.i.comp (i.comp η')) h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H'.ex h)) ∧
      (∀ Ψ₃ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E'.Q, IsContractivePolydiscMap B (E'.i.comp (i.comp η')) Ψ₃ →
        ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ₃ (y a)‖ ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => mapCoeffs E'.i Ψ' (y a)‖ ∧
        (‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => mapCoeffs E'.i Ψ' (y a)‖ ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin fun a => Ψ₃ (y a)‖ →
          IsUniversalPolydiscFiber B y (E'.i.comp (i.comp η')) Ψ₃)) := by
    intro E'
    obtain ⟨H', -, hH'ex⟩ := hbc E'.Q E'.i E'.iso (mapCoeffs E'.i Ψ') (fun h => rfl)
    obtain ⟨hbc2, -, -, -⟩ := hFV M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ
    obtain ⟨Ψ₂, hΨ₂eq, hFib2⟩ := hbc2 E'.Q E'.i E'.iso
    have hΨ₂ : Ψ₂ = mapCoeffs E'.i Ψ' := AlgHom.ext fun h => hΨ₂eq h
    rw [hΨ₂] at hFib2
    obtain ⟨-, hsupE, hptsE, -, -⟩ := hPts M E'.Q m B y _ _ E'.big hRel hFib2 H'
    obtain ⟨-, -, hfv3, -⟩ := hFV M E'.Q m B y _ _ E'.big hRel hFib2
    refine ⟨H', hH'ex, hFib2, hsupE, fun b hb => ?_, hfv3⟩
    obtain ⟨g, -, hg, hgη, -, -⟩ := hptsE b hb
    exact ⟨g, hg, hgη⟩
  let E : AffinoidFrames.BigIsometricExtension k P := { Q := Q, big := hQbig, i := i, iso := hi }
  let HD : AffinoidFrames.PolydiscHull (E.i.comp η) M B₀ m :=
    { ex := H.ex
      restr := H.restr
      const := fun h => hexFib.ctr.const h
      cls := fun h hh I hI => H.cls h hh I hI
      base := fun h hh => hexFib.ctr.cst h hh
      coord := X_mem_span_range_expansion H
      trans := fun E' z hz => by
        obtain ⟨H', hH'ex, -, hsupE, hpts, -⟩ := hExistsHullExt E'
        obtain ⟨g, hg, hgη⟩ := hpts z hz
        refine ⟨g, hg.1, fun h => by rw [← hH'ex]; exact hgη h, fun r c h => ?_⟩
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact hg.2.2 r c h
      inv := fun E' g hg r c h => by
        obtain ⟨H', hH'ex, hFib2, hsupE, -, hfv3⟩ := hExistsHullExt E'
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact supNorm_sum_algEquiv_smul_eq B y _ _ hFib2 hfv3 g hg.1 (fun h => hg.2 _ ⟨h, rfl⟩) r c h }
  exact ⟨E, HD, Ψ', fun h => rfl, ⟨H.hv, isAutomorphism_coords H, H.zero, fun h => H.eq h⟩⟩

end Desingularization.SemistableReduction.UniversalPolydiscs
