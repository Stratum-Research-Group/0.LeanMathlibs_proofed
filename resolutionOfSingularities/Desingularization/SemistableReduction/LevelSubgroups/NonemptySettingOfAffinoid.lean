import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.IsometricAlgEquivExtension
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal

theorem nonemptySetting_of_approxSubringIsAffinoid {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hGA : ApproxSubringIsAffinoid k p) (hUA : ActsOnGoodPoints k p) (hUT : ExistsResidueTransitionMatrix k p) (hCF : ExistsEchelonBasis.{u}) (hCan : HasCanonicalOfIsPBasis.{u} p)
    (hRep : TriangularSubstActsOnEchelonBasis.{u}) (hUE : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) : NonemptySettingOfApproxSubringWithCurve k p := by
  intro K P _ _ _ _ _ _ v η j U hv hG
  obtain ⟨G⟩ := hG
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete U.big.sph
  have hI : DescribesIdeal U.K' U.x U.I := ⟨fun a => (U.aff.1 a).2, U.I_eq⟩
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') p := charP_residueField_subfield U.big.triv U.K'
  obtain ⟨hcl1, hopb, hP0, hint, ⟨r, gen, haff⟩, hext, hres⟩ := hGA K P v η j U hv G.toApproxSubring
  obtain ⟨E, hE, red, φ₁, hred, hφ₁, ⟨ub, hub, hub₁, hper⟩, hL⟩ := hUT K P v η j U hv
  have hCbI : ∀ Gb ∈ U.I, Gb ∈ G.Cb := fun Gb hGb => by
    obtain ⟨G', hR, hlt⟩ := (hI.2 Gb).1 hGb
    exact (G.Cb_eq Gb).2 ⟨G', hR, 0, G.subring.zero_mem, by rwa [sub_zero]⟩
  obtain ⟨N₀, hN₀⟩ := G.curve
  obtain ⟨F, hF⟩ := hCF (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M U.I G.Cb hCbI hint N₀
  obtain ⟨γ, a₀, l₀, hγS, hγO, hγ1, hγC⟩ :=
    hCan (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') j F.m ub F.boundedRelations hub ⟨F.N₂, fun Q hQ => hQ.1⟩ (hN₀ F hF)
  obtain ⟨l, hl⟩ := hRep (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') U.M U.I G.Cb F hCbI
  let H : ActionLiftHypotheses U.K' U.x U.I G.subring G.Cb F γ := ⟨hI, G.Cb_eq, exists_reduction_isLiftModIdeal_of_norm_le_one G hI, hγS, hγO, hγ1⟩
  choose yt hyt using fun i => H.exists_lift_aeval (X i)
  simp only [aeval_X] at hyt
  choose Yx hYx using fun i => MvPolynomial.map_surjective
    (f := IsLocalRing.residue (valuationSubring U.K')) IsLocalRing.residue_surjective (F.y i)
  obtain ⟨c₀, hc₀, hι⟩ := G.ι_near
  have hAd : ∀ a, U.A a a ≠ 0 := fun a => (U.diag a).2
  let cpr : Fin F.m → P := fun i => ∏ a, U.A a a ^ F.α i a
  have hcpr : ∀ i, cpr i ∈ U.P₀ ∧ cpr i ≠ 0 := fun i =>
    ⟨U.P₀.prod_mem fun a _ => U.P₀.pow_mem (U.diag a).1 _,
      Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hAd a)⟩
  refine ⟨{
    P := P
    big := U.big
    η := η
    iso := hv
    P₀ := U.P₀
    K' := G.ι.fieldRange
    N := U.N
    coordRing := G.subring
    scal := U.scal
    P₀_k := U.P₀_k
    le₁ := hP0
    le₂ := G.le.trans U.le₂
    hL := G.hL
    closedN := U.closedN
    closedK := hcl1
    tens := U.tens
    j := j
    u := fun i => ⟨G.ι (U.u i), ⟨_, rfl⟩⟩
    opb := hopb
    bigN := U.bigN
    small := U.small
    univ := exists_isometric_algEquiv_extending hUE U.big U.N U.small
    r := r
    gen := gen
    aff := haff
    const := fun g hg => ?_
    D := H.liftedCoeff
    ga := H.isLiftOfGaAction _ (exists_isLiftModIdeal_C_of_mem_fieldRange G hI)
    lam := cpr l₀ / cpr a₀
    lam_mem := ⟨U.P₀.div_mem (hcpr l₀).1 (hcpr a₀).1, div_ne_zero (hcpr l₀).2 (hcpr a₀).2⟩
    act := ?_
    nn := G.nn }⟩
  · obtain ⟨e, c, hc, hlt⟩ := U.const g hg
    have ha : η g ≠ 0 := by
      intro h0; apply hg
      exact (η : K →+* P).injective (a₁ := g) (a₂ := 0) (by simp [h0])
    exact ⟨e, exists_mem_fieldRange_norm_pow_sub_lt G.ι hc₀ hι ha hc hlt⟩
  · intro h hiso t ht x hxG hxR
    obtain ⟨Hh, σ, hAct, hStabC⟩ := G.act h hiso
    obtain ⟨φ₂, Θ, hub₂, hφ₂, hex, htriΘ, hintΘ, hdiag, hΘx⟩ := hper h Hh σ hiso hAct
    obtain ⟨hU1, hU2⟩ := hUA K P v η j U hv h Hh σ hiso hAct
    obtain ⟨xt, hxtG, hxt_ext⟩ := hext x hxG
    obtain ⟨xt', hxt'G, hxt'η, hxt'U⟩ := hU2 xt hxtG
    choose ccv hccv using hex
    have hccI : ∀ a : valuationSubring U.K', Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((ccv a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun a I =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ((U.O_eq (ccv a)).1 (ccv a).2) I).trans ((hccv a).2.le.trans (norm_valuationSubring_le_one U.K' a))
    let Dh : AutomorphismLiftData U E red φ₂ :=
      { H := Hh
        iso := hAct.1
        Θ := fun a l => ⟨Θ a l, hintΘ a l⟩
        hΘ := fun a => hΘx a
        cc := fun a => ⟨ccv a, hccI a⟩
        hcc := fun a => (hccv a).1
        hcc_red := fun a => (hφ₂ a (ccv a) (hccv a).1).symm }
    have htri' : ∀ a l, a < l → Dh.Θ a l = 0 := fun a l hal => Subtype.ext (htriΘ a l hal)
    let w : Fin U.M → P := fun a => h (U.A a a) / U.A a a
    have hw : ∀ a, ‖w a‖ = 1 := fun a => by
      simp only [w, norm_div, hiso.1]; exact div_self (norm_ne_zero_iff.2 (hAd a))
    have core := residue_lift_eq_sum_eval₂_scaled G F γ a₀ l₀ H hred φ₁ hφ₁ hL ub hub₁ hub₂
      (fun T₁ T₂ A h1 h2 h3 h4 h5 => hγC E T₁ T₂ A h1 h2 h3 h4 h5) l
      (fun φ₁ φ₂ g hg h1 h2 => hl E φ₁ φ₂ g hg h1 h2) Dh htri' h hiso.1 hU1 hStabC w hw hdiag
      yt hyt Yx hYx x hxG.1 ht hxR xt xt' hxt_ext hxt'G.1 hxt'U
    obtain ⟨hs1, hs2⟩ := residueFieldAut_residue_prod_pow_div h hiso.1 (fun a => U.A a a) hAd (F.α l₀) (F.α a₀) ht
    refine ⟨xt'.comp (Subring.inclusion G.le), hres xt' hxt'G, fun g => ?_, ?_⟩
    · have e1 := hxt'η g
      have e2 := hxt_ext ⟨η g, G.hL g⟩
      exact e1.trans (congrArg h e2)
    · refine H.hasResidueFlowAt_of_residue_apply_basis yt hyt _ (hres xt' hxt'G).1 (exists_isLiftModIdeal_C_residue_eq G hI _ (hres xt' hxt'G)) hs1 fun i => ?_
      rw [hs2]
      exact core i

end Desingularization.SemistableReduction.AnalyticFrames
