import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.SpanSetPowerNorms
import Desingularization.SemistableReduction.InitialFrames.RadicialSubstitution
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

lemma isBdd_and_supNorm_eq_norm_of_isVC {k F P : Type u} [Field k] [Field F] [Algebra k F] [NormedField P] [Algebra k P] {p n : ℕ}
    {η : F →ₐ[k] P} {Φ : F →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (h : F) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Φ h) = ‖η h‖ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Φ h) := ⟨_, hΦ.contr h⟩
  refine ⟨hb, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hΦ.contr h)) ?_⟩
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rwa [coeff_zero_eq_constantCoeff_apply, hΦ.const] at this

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution

namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution

theorem existsLayerFieldData {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hVC : UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers k p) (hFV : UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume k p) (hFiberExtendsInsep : ArtinSchreierDiscs.FiberSystemExtendsAlongPurelyInseparable k p) (hSep : ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate k p)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinates k p) : ExistsLayerFieldData k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β hv hfr hsj hP hJ hst E L
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : IsAlgClosed P := hP.ac
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : IsAlgClosed E.Q := E.big.ac
  obtain ⟨ΦL, c₀, hvc, hrad, hc₀, hlast⟩ := exists_radicialSubst_extending_powerSeriesModel hSep hVC hFiberExtendsInsep hFV hD0 v ι t hv hfr hP S
  obtain ⟨e₀, he⟩ := exists_pow_prime_pow_eq_subst hrad hP.onto
  set e := max e₀ S.a with he_def
  have hroot := he e (le_max_left _ _)
  have hO := L.O_eq
  have hc := hrad.1
  set ξL := frobeniusRootRingHom hO hc e hroot L.ξ with hξL
  obtain ⟨d, bas, hbasI, hdec, hort⟩ := hrad.2.2
  let basO : Fin d → L.O := fun i => ⟨bas i, (hO _).2 (hbasI i).hasBoundedCoeffs⟩
  have hint : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (basO i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ≤ 1 := fun i => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbasI i)
  have hzX : ∀ m, (L.εj m : E.Q) = L.ξ (boundedX hO m) := fun m => L.εj_eq m (boundedX hO m) rfl
  have hT2 := norm_coeff_le_norm_sum_mul_frobeniusRootRingHom hO hc e hroot L.ξ L.ξ_iso L.KKj L.O_le L.εj L.opbKj hzX basO hint hort
  have hΦO : ∀ h : K, ΦL h ∈ L.O := fun h => (hO _).2 (isBdd_and_supNorm_eq_norm_of_isVC hvc h).1
  have hξLL : ∀ h : K, ξL ⟨ΦL h, hΦO h⟩ = L.η h := by
    intro h
    have hq : h ^ p ^ e ∈ S.M := by
      have : p ^ e = p ^ S.a * p ^ (e - S.a) := by rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
      rw [this, pow_mul]
      exact _root_.pow_mem (S.pow_mem h) (p ^ (e - S.a))
    let hM : S.M := ⟨h ^ p ^ e, hq⟩
    have hgO : S.Φ hM ∈ L.O := (hO _).2 ⟨_, S.vc.contr hM⟩
    apply eq_of_pow_prime_pow_eq (Q := E.Q) e
    rw [frobeniusRootRingHom_pow_prime_pow_of_eq_subst hO hc e hroot L.ξ ⟨ΦL h, hΦO h⟩ ⟨S.Φ hM, hgO⟩ (by
      rw [← map_pow]; exact hc₀ hM), L.ξ_L hM ⟨S.Φ hM, hgO⟩ rfl, ← map_pow]
  have hKKj : L.KKj ≤ L.KK := by rw [L.KK_eq]; exact le_sup_left
  have hηKK : ∀ h : K, L.η h ∈ L.KK := fun h => by
    rw [L.KK_eq]; exact (le_sup_right : L.η.fieldRange.toSubfield ≤ _) ⟨h, rfl⟩
  have hmem : ∀ f : L.O, ξL f ∈ L.KK := by
    intro f
    obtain ⟨r, a, h, ha, hf⟩ := hlast f ((hO f).1 f.2)
    let aO : Fin r → L.O := fun s => ⟨a s, (hO _).2 (ha s)⟩
    have : f = ∑ s, boundedSubst hO hc (aO s) * ⟨ΦL (h s), hΦO (h s)⟩ := by
      apply Subtype.ext; rw [hf, AddSubmonoidClass.coe_finsetSum]; rfl
    rw [this, map_sum]
    refine L.KK.sum_mem fun s _ => ?_
    rw [map_mul, frobeniusRootRingHom_of_eq_subst hO hc e hroot L.ξ (aO s) (boundedSubst hO hc (aO s)) rfl, hξLL]
    exact L.KK.mul_mem (hKKj (L.O_le _)) (hηKK _)
  set bL : Fin d → E.Q := fun i => ξL (basO i) with hbL
  have hSp : ∀ f : L.O, ξL f ∈ spanSet L.KKj bL := frobeniusRootRingHom_mem_spanSet hO hc e hroot L.ξ L.KKj L.O_le basO hdec
  have h1 : (1 : E.Q) ∈ spanSet L.KKj bL := by have := hSp 1; rwa [map_one] at this
  have hmul : ∀ i i', bL i * bL i' ∈ spanSet L.KKj bL := fun i i' => by
    have := hSp (basO i * basO i'); rwa [map_mul] at this
  have hq : ∀ i, bL i ^ p ^ e ∈ L.KKj := fun i => by
    simp only [hbL, hξL, frobeniusRootRingHom_apply, frobeniusRootFun_pow_prime_pow]; exact L.O_le _
  have hKKeq : (L.KK : Set E.Q) = spanSet L.KKj bL := by
    apply Set.Subset.antisymm
    · have : L.KK ≤ spanSubfield e h1 hmul hq := by
        rw [L.KK_eq]
        refine sup_le (fun x hx => mem_spanSet_of_mem h1 hx) ?_
        rintro _ ⟨h, rfl⟩
        show L.η h ∈ spanSet L.KKj bL
        rw [← hξLL]; exact hSp _
      exact this
    · rintro x ⟨cc, hcc, rfl⟩
      exact L.KK.sum_mem fun i _ => L.KK.mul_mem (hKKj (hcc i)) (hmem _)
  haveI : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hKKmem : ∀ x, x ∈ L.KK ↔ x ∈ spanSet L.KKj bL := fun x => by
    rw [← hKKeq]; rfl
  let ε : Fin n → L.KK := fun m => ⟨ξL (boundedX hO m), hmem _⟩
  have hopb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p ε := by
    refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
    · obtain ⟨a, haSp, hx⟩ := exists_eq_sum_monomial_mul_pow_of_mem_spanSet hO hc e hroot L.ξ L.KKj L.O_le L.εj L.opbKj hzX basO hdec x
        ((hKKmem x).1 x.2)
      refine ⟨fun I => ⟨a I, (hKKmem _).2 (haSp I)⟩, ?_⟩
      apply Subtype.ext
      rw [hx]
      simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, ε]
      rfl
    · have h := norm_pow_le_norm_sum_monomial_mul_pow_of_mem_spanSet hO hc e hroot L.ξ L.ξ_iso L.KKj L.O_le L.εj L.opbKj hzX basO hint hdec hort hT2
        (fun I => (a I : E.Q)) (fun I => (hKKmem _).1 (a I).2) J
      have e1 : ((∑ I, (∏ m, ε m ^ (I m : ℕ)) * a I ^ p : L.KK) : E.Q) =
          ∑ I, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval (fun m => ξL (boundedX hO m)) I * (a I : E.Q) ^ p := by
        simp [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, ε]
      calc ‖a J‖ ^ p = ‖(a J : E.Q)‖ ^ p := rfl
        _ ≤ _ := h
        _ = ‖((∑ I, (∏ m, ε m ^ (I m : ℕ)) * a I ^ p : L.KK) : E.Q)‖ := by rw [e1]
    · show ‖ξL (boundedX hO m)‖ ≤ 1
      rw [norm_frobeniusRootRingHom_boundedX hO hc e hroot L.ξ L.ξ_iso m]
  exact ⟨{
    iso := fun h => by
      rw [← hξLL, norm_frobeniusRootRingHom hO hc e hroot L.ξ L.ξ_iso]; exact (isBdd_and_supNorm_eq_norm_of_isVC hvc h).2
    closed := by rw [hKKeq]; exact isClosed_spanSet L.KKj_closed hT2
    ΦL := ΦL
    vc := hvc
    c₀ := c₀
    rad := hrad
    c₀_eq := hc₀
    ξL := ξL
    ξL_iso := norm_frobeniusRootRingHom hO hc e hroot L.ξ L.ξ_iso
    ξL_mem := hmem
    ξL_c := fun f f' hf => frobeniusRootRingHom_of_eq_subst hO hc e hroot L.ξ f f' hf
    ξL_L := fun h f hf => by
      have : f = ⟨ΦL h, hΦO h⟩ := Subtype.ext hf
      rw [this]; exact hξLL h
    ε := ε
    ε_eq := fun m f hf => by
      have : f = boundedX hO m := Subtype.ext hf
      rw [this]
    opb := hopb }⟩

end Desingularization.SemistableReduction.AffinoidFrames
