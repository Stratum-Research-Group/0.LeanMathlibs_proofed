import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.MonomialEvalNormBound
import Desingularization.LogResolution.OrthonormalFrames.NoBaseVariables
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

lemma hasBoundedCoeffs_and_supNorm_eq_of_isVirtualCoordinates {k F P : Type u} [Field k] [Field F] [Algebra k F] [NormedField P] [Algebra k P] {p n : ℕ}
    {η : F →ₐ[k] P} {Φ : F →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (h : F) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Φ h) = ‖η h‖ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) := ⟨_, hΦ.contr h⟩
  refine ⟨hb, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΦ.contr h)) ?_⟩
  have h0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rwa [coeff_zero_eq_constantCoeff_apply, hΦ.const] at h0

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage

theorem layerCenterDataExists_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration k p) (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc k p) : TaylorCenterDataExists k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β hv hfr hsj hP hJ hsm _ hst E L
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : IsAlgClosed P := hP.ac
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : IsAlgClosed E.Q := E.big.ac
  obtain ⟨ΦL, c₀, hvc, hrad, hc₀, hlast⟩ := exists_isVirtualCoordinates_extending_seriesMap hSep hVC hFiberExtendsInsep hFV hD0 v ι t G hv hfr hP hsm S
  obtain ⟨e₀, he⟩ := exists_pow_eq_subst_of_isRadicialSubst hrad hP.onto
  set e := max e₀ S.a with he_def
  have hroot := he e (le_max_left _ _)
  have hO := L.O_eq
  have hc := hrad.1
  set ξL := frobeniusRootHom hO hc e hroot L.ξ with hξL
  obtain ⟨d, bas, hbasI, hdec, hort⟩ := hrad.2.2
  let basO : Fin d → L.O := fun i => ⟨bas i, (hO _).2 (hbasI i).hasBoundedCoeffs⟩
  have hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (basO i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1 := fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbasI i)
  have hzX : ∀ m, (L.εj m : E.Q) = L.ξ (boundedCoeffsX hO m) := fun m => L.εj_eq m (boundedCoeffsX hO m) rfl
  have hT2 := norm_coeff_le_norm_sum_mul_frobeniusRootHom hO hc e hroot L.ξ L.ξ_iso L.KKj L.O_le L.εj L.opbKj hzX basO hint hort
  have hΦO : ∀ h : K, ΦL h ∈ L.O := fun h => (hO _).2 (hasBoundedCoeffs_and_supNorm_eq_of_isVirtualCoordinates hvc h).1
  have hξLL : ∀ h : K, ξL ⟨ΦL h, hΦO h⟩ = L.η h := by
    intro h
    have hq : h ^ p ^ e ∈ S.M := by
      have hpe : p ^ e = p ^ S.a * p ^ (e - S.a) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
      rw [hpe, pow_mul]
      exact _root_.pow_mem (S.pow_mem h) (p ^ (e - S.a))
    let hM : S.M := ⟨h ^ p ^ e, hq⟩
    have hgO : S.Φ hM ∈ L.O := (hO _).2 ⟨_, S.vc.contr hM⟩
    apply eq_of_pow_char_pow_eq (Q := E.Q) e
    rw [frobeniusRootHom_pow_eq_of_pow_eq_subst hO hc e hroot L.ξ ⟨ΦL h, hΦO h⟩ ⟨S.Φ hM, hgO⟩ (by
      rw [← map_pow]; exact hc₀ hM), L.ξ_L hM ⟨S.Φ hM, hgO⟩ rfl, ← map_pow]
  have hKKj : L.KKj ≤ L.KK := by rw [L.KK_eq]; exact le_sup_left
  have hηKK : ∀ h : K, L.η h ∈ L.KK := fun h => by
    rw [L.KK_eq]; exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩
  have hmem : ∀ f : L.O, ξL f ∈ L.KK := by
    intro f
    obtain ⟨r, a, h, ha, hf⟩ := hlast f ((hO f).1 f.2)
    let aO : Fin r → L.O := fun s => ⟨a s, (hO _).2 (ha s)⟩
    have hfe : f = ∑ s, substCoord hO hc (aO s) * ⟨ΦL (h s), hΦO (h s)⟩ := by
      apply Subtype.ext; rw [hf, AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hfe, map_sum]
    refine L.KK.sum_mem fun s _ => ?_
    rw [map_mul, frobeniusRootHom_eq_of_eq_subst hO hc e hroot L.ξ (aO s) (substCoord hO hc (aO s)) rfl, hξLL]
    exact L.KK.mul_mem (hKKj (L.O_le _)) (hηKK _)
  set bL : Fin d → E.Q := fun i => ξL (basO i) with hbL
  have hSp : ∀ f : L.O, ξL f ∈ spanSet L.KKj bL := frobeniusRootHom_mem_spanSet hO hc e hroot L.ξ L.KKj L.O_le basO hdec
  have h1 : (1 : E.Q) ∈ spanSet L.KKj bL := by have h1' := hSp 1; rwa [map_one] at h1'
  have hmul : ∀ i i', bL i * bL i' ∈ spanSet L.KKj bL := fun i i' => by
    have hm := hSp (basO i * basO i'); rwa [map_mul] at hm
  have hq : ∀ i, bL i ^ p ^ e ∈ L.KKj := fun i => by
    simp only [hbL, hξL, frobeniusRootHom_apply, frobeniusRoot_pow]; exact L.O_le _
  have hKKeq : (L.KK : Set E.Q) = spanSet L.KKj bL := by
    apply Set.Subset.antisymm
    · have hle : L.KK ≤ spanSubfield e h1 hmul hq := by
        rw [L.KK_eq]
        refine sup_le (fun x hx => mem_spanSet_of_mem h1 hx) ?_
        rintro _ ⟨h, rfl⟩
        show L.η h ∈ spanSet L.KKj bL
        rw [← hξLL]; exact hSp _
      exact hle
    · rintro x ⟨cc, hcc, rfl⟩
      exact L.KK.sum_mem fun i _ => L.KK.mul_mem (hKKj (hcc i)) (hmem _)
  haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hKKmem : ∀ x, x ∈ L.KK ↔ x ∈ spanSet L.KKj bL := fun x => by
    rw [← hKKeq]; rfl
  let ε : Fin n → L.KK := fun m => ⟨ξL (boundedCoeffsX hO m), hmem _⟩
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := by
    refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
    · obtain ⟨a, haSp, hx⟩ := exists_spanSet_eq_sum_monomialEval_mul_pow hO hc e hroot L.ξ L.KKj L.O_le L.εj L.opbKj hzX basO hdec x
        ((hKKmem x).1 x.2)
      refine ⟨fun I => ⟨a I, (hKKmem _).2 (haSp I)⟩, ?_⟩
      apply Subtype.ext
      rw [hx]
      simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, ε]
      rfl
    · have h := norm_pow_le_norm_sum_monomialEval_mul_pow hO hc e hroot L.ξ L.ξ_iso L.KKj L.O_le L.εj L.opbKj hzX basO hint hdec hort hT2
        (fun I => (a I : E.Q)) (fun I => (hKKmem _).1 (a I).2) J
      have e1 : ((∑ I, (∏ m, ε m ^ (I m : ℕ)) * a I ^ p : L.KK) : E.Q) =
          ∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξL (boundedCoeffsX hO m)) I * (a I : E.Q) ^ p := by
        simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, ε]
      calc ‖a J‖ ^ p = ‖(a J : E.Q)‖ ^ p := rfl
        _ ≤ _ := h
        _ = ‖((∑ I, (∏ m, ε m ^ (I m : ℕ)) * a I ^ p : L.KK) : E.Q)‖ := by rw [e1]
    · show ‖ξL (boundedCoeffsX hO m)‖ ≤ 1
      rw [norm_frobeniusRootHom_X hO hc e hroot L.ξ L.ξ_iso m]
  exact ⟨{
    iso := fun h => by
      rw [← hξLL, norm_frobeniusRootHom hO hc e hroot L.ξ L.ξ_iso]; exact (hasBoundedCoeffs_and_supNorm_eq_of_isVirtualCoordinates hvc h).2
    closed := by rw [hKKeq]; exact isClosed_spanSet L.KKj_closed hT2
    ΦL := ΦL
    vc := hvc
    c₀ := c₀
    rad := hrad
    c₀_eq := hc₀
    ξL := ξL
    ξL_iso := norm_frobeniusRootHom hO hc e hroot L.ξ L.ξ_iso
    ξL_mem := hmem
    ξL_c := fun f f' hf => frobeniusRootHom_eq_of_eq_subst hO hc e hroot L.ξ f f' hf
    ξL_L := fun h f hf => by
      have hfe : f = ⟨ΦL h, hΦO h⟩ := Subtype.ext hf
      rw [hfe]; exact hξLL h
    ε := ε
    ε_eq := fun m f hf => by
      have hfe : f = boundedCoeffsX hO m := Subtype.ext hf
      rw [hfe]
    opb := hopb }⟩

end Desingularization.LogResolution.DeckTransformations
