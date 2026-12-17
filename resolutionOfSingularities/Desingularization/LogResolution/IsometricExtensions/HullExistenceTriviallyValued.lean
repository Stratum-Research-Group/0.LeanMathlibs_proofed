import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.UniversalPolydiscSubstitution
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.IsometricExtensions.PolydiscAutomorphismCoordinates
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.HullFromTriviallyValuedPBasis
open Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.FiberSystems.LinearPartJacobian

theorem comap_eq_adjoin_and_isPBasis {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (M B₀ : IntermediateField k K) {m l : ℕ} (y : Fin m → M) (tb : Fin l → M)
    (hB : (B₀ : Set K) = (IntermediateField.adjoin k (Set.range fun i => (tb i : K)) : Set K))
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (Sum.elim tb y)) :
    IntermediateField.comap M.val B₀ = IntermediateField.adjoin k (Set.range tb) ∧
      Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y) := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hK : ringExpChar K = p := ringExpChar.eq K p
  refine ⟨?_, by rw [hK] at hpb; exact hpb⟩
  have hmap : (IntermediateField.adjoin k (Set.range tb)).map M.val =
      IntermediateField.adjoin k (Set.range fun i => (tb i : K)) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  ext x
  change (x : K) ∈ (B₀ : Set K) ↔ _
  rw [hB, SetLike.mem_coe, ← hmap, IntermediateField.mem_map]
  constructor
  · rintro ⟨z, hz, hzx⟩
    rwa [show z = x from Subtype.val_injective hzx] at hz
  · intro hx; exact ⟨x, hx, rfl⟩

theorem isRelativePBasis_comap {k K : Type u} [Field k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] [CharP k p]
    (M B₀ : IntermediateField k K) {m l : ℕ} (y : Fin m → M) (tb : Fin l → M)
    (hB : (B₀ : Set K) = (IntermediateField.adjoin k (Set.range fun i => (tb i : K)) : Set K))
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (Sum.elim tb y)) :
    Desingularization.LogResolution.FiberSystems.IsRelativePBasis (k := k) (IntermediateField.comap M.val B₀) y := by
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hM : ringExpChar M = p := ringExpChar.eq M p
  obtain ⟨h1, h2⟩ := comap_eq_adjoin_and_isPBasis p M B₀ y tb hB hpb
  refine ⟨l, tb, h1, ?_⟩
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
  rw [hM]
  exact h2

theorem existsHull_of_hullExistsOfTriviallyValuedPBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hH : HullExistsOfTriviallyValuedPBasis.{u} k p) (hPts : HullFiberProperties.{u} k) (hFV : FiberSystemBaseChangeAndVolume.{u} k p) (hBig : ExistsBigIsometricExtension.{u} k) :
    DeckTransformations.ExistsHull.{u} k p := by
  intro K P _ _ _ _ _ v G η hvff hThick hnorm hSm hPbig M B₀ a m Ψ hpow hPoly hJP hNormCoeffLt κM e0 e'' s0 ss ρ hρ hpb
    hs0 hEssκ hκ hH3
  obtain ⟨y, hyC, l, tb, hB₀, hpbM⟩ := hPoly.et
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  set η' : M →ₐ[k] P := η.comp M.val with hη'
  set B : IntermediateField k M := IntermediateField.comap M.val B₀ with hB
  have hlin : Desingularization.LogResolution.FiberSystems.jacobianAtOrigin (fun a => Ψ (y a)) ≠ 0 := by
    rw [jacobianAtOrigin_eq_constantCoeff_jacobian]; exact hyC.1
  have hPtriv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1 := hPbig.triv
  have hRel : IsRelativePBasis B y := isRelativePBasis_comap p M B₀ y tb hB₀ hpbM
  obtain ⟨hBeq, hPBL⟩ := comap_eq_adjoin_and_isPBasis p M B₀ y tb hB₀ hpbM
  have hFib : IsFiberSystem B y η' Ψ := by
    refine ⟨⟨hPoly.const, hPoly.contr, fun b hb => hPoly.base b hb⟩, hlin, ?_⟩
    intro Q _ _ _ i hi σ' _ Ψ₁ hctr
    exact exists_subst_eq_of_isUniversalPolydisc hBig η hPtriv hPoly y hlin Q i hi σ' Ψ₁ hctr.const hctr.contr
      (fun h hh => hctr.cst h hh)
  have hFibA : IsFiberSystem (IntermediateField.adjoin k (Set.range tb)) y η' Ψ := hBeq ▸ hFib
  have hsub : Set.range η' ⊆ Set.range η := by rintro _ ⟨h, rfl⟩; exact ⟨_, rfl⟩
  have hSmη' : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η') :=
    ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt hSm.1, hSm.2⟩
  have hSmF : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.mk (Set.range η') < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    ⟨hSmη'.2, hSmη'.1⟩
  have hs0' : ∀ i, ((s0 i : M)) ∈ IntermediateField.adjoin k (Set.range tb) := by
    intro i; rw [← hBeq]; exact hs0 i
  have hκ' : ∀ c : κM, c ≠ 0 → ‖η' (c : M)‖ = 1 := fun c hc => hκ c hc
  have hJ : ExistsIndependentCoordsInSpan Ψ := by
    obtain ⟨x, hx, hind⟩ := hJP
    exact ⟨x, fun a => (hx a).1, fun a => (hx a).2, hind⟩
  have hCC : NormCoeffLt η' Ψ := hNormCoeffLt
  obtain ⟨Q, _, _, _, i, hQbig, hi, hcard⟩ := hBig P hPtriv (Cardinal.mk (MvPowerSeries (Fin m) P))
  set Ψ' : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q := mapCoeffs i Ψ with hΨ'
  have hSmQ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (i.comp η')) := Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry η' i hi hSmη'
  obtain ⟨H⟩ := hH M P m l tb y η' Ψ hPbig hPBL hFibA hSmF κM e0 e'' s0 ss ρ hρ hpb hs0' hEssκ hκ' hH3
    hJ hCC Q i hQbig hi hcard Ψ' (fun h => rfl)
  obtain ⟨hFVbc, -, -, -⟩ := hFV M P m B y η' Ψ hPbig hRel hFib hSmη'
  obtain ⟨Ψ'', hΨ''eq, hFibQ''⟩ := hFVbc Q i hi
  have hΨ''Ψ' : Ψ'' = Ψ' := AlgHom.ext fun h => hΨ''eq h
  have hFibQ : IsFiberSystem B y (i.comp η') Ψ' := hΨ''Ψ' ▸ hFibQ''
  obtain ⟨hexFib, -, -, -, hbc⟩ := hPts M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ hSmQ H
  have hHullExists : ∀ (E' : DeckTransformations.BigIsometricExtension k Q), ∃ H' : Hull (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ'),
      (∀ h, H'.ex h = map (E'.i : Q →+* E'.Q) (H.ex h)) ∧
      IsFiberSystem B y (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ') ∧
      (∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → M),
        Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • mapCoeffs E'.i Ψ' (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H'.ex (h s))) ∧
      (∀ b : Fin m → E'.Q, (∀ l, ‖b l‖ ≤ 1) → ∃ g : E'.Q ≃ₐ[k] E'.Q,
        FixesAndPreservesSupNorm B (E'.i.comp (i.comp η')) (mapCoeffs E'.i Ψ') g ∧
        ∀ h, g ((E'.i.comp (i.comp η')) h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H'.ex h)) ∧
      (∀ Ψ₃ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E'.Q, IsContractingPolydisc B (E'.i.comp (i.comp η')) Ψ₃ →
        ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ₃ (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => mapCoeffs E'.i Ψ' (y a)‖ ∧
        (‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => mapCoeffs E'.i Ψ' (y a)‖ ≤ ‖Desingularization.LogResolution.FiberSystems.jacobianAtOrigin fun a => Ψ₃ (y a)‖ →
          IsFiberSystem B y (E'.i.comp (i.comp η')) Ψ₃)) := by
    intro E'
    obtain ⟨H', -, hH'ex⟩ := hbc E'.Q E'.i E'.iso (mapCoeffs E'.i Ψ') (fun h => rfl)
    obtain ⟨hbc2, -, -, -⟩ := hFV M Q m B y (i.comp η') Ψ' hQbig hRel hFibQ hSmQ
    obtain ⟨Ψ₂, hΨ₂eq, hFib2⟩ := hbc2 E'.Q E'.i E'.iso
    have hΨ₂ : Ψ₂ = mapCoeffs E'.i Ψ' := AlgHom.ext fun h => hΨ₂eq h
    rw [hΨ₂] at hFib2
    obtain ⟨-, hsupE, hptsE, -, -⟩ := hPts M E'.Q m B y _ _ E'.big hRel hFib2
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry (i.comp η') E'.i E'.iso hSmQ) H'
    obtain ⟨-, -, hfv3, -⟩ := hFV M E'.Q m B y _ _ E'.big hRel hFib2
      (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry (i.comp η') E'.i E'.iso hSmQ)
    refine ⟨H', hH'ex, hFib2, hsupE, fun b hb => ?_, hfv3⟩
    obtain ⟨g, -, hg, hgη, -, -⟩ := hptsE b hb
    exact ⟨g, hg, hgη⟩
  let E : DeckTransformations.BigIsometricExtension k P := { Q := Q, big := hQbig, i := i, iso := hi }
  let HD : DeckTransformations.PolydiscHull (E.i.comp η) M B₀ m :=
    { ex := H.ex
      restr := H.restr
      const := fun h => hexFib.ctr.const h
      cls := fun h hh I hI => H.cls h hh I hI
      base := fun h hh => hexFib.ctr.cst h hh
      coord := X_mem_span_range_expansion H
      trans := fun E' z hz => by
        obtain ⟨H', hH'ex, -, hsupE, hpts, -⟩ := hHullExists E'
        obtain ⟨g, hg, hgη⟩ := hpts z hz
        refine ⟨g, hg.1, fun h => by rw [← hH'ex]; exact hgη h, fun r c h => ?_⟩
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact hg.2.2 r c h
      inv := fun E' g hg r c h => by
        obtain ⟨H', hH'ex, hFib2, hsupE, -, hfv3⟩ := hHullExists E'
        simp only [← hH'ex]
        rw [← hsupE, ← hsupE]
        exact supNorm_sum_map_smul_eq_of_isFiberSystem B y _ _ hFib2 hfv3 g hg.1 (fun h => hg.2 _ ⟨h, rfl⟩) r c h }
  exact ⟨E, HD, Ψ', fun h => rfl, ⟨H.hv, isPolydiscAutomorphism_coords H, H.zero, fun h => H.eq h⟩⟩

end Desingularization.LogResolution.FiberSystems.HullFromTriviallyValuedPBasis
