import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalFrames.BallResidueExpansion
import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictTaylor
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralityConductor
import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.CompletedCompositum
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.BallResidues Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis Desingularization.LogResolution.ThickLocalUniformization

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

noncomputable def pBasisDatum (T : SettingWithHull p η n n' j m) (y : Fin m → K) (hy : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb y)) :
    DenseModelData p (T.K'.comap T.KK.subtype) K where
  kst := T.an.kst
  e0 := T.an.e0
  e'' := T.an.e''
  s0 := T.an.s0
  ss := T.an.ss
  pbst := T.an.pbst
  fg := T.an.fin
  l := T.l
  m := m
  tb := T.tb
  y := y
  pb := hy
  s0_tb := T.s0_mem
  x := (η : K →+* P).codRestrict T.KK T.L_le
  x_tb := fun i => T.B₀_le _ (by rw [T.B0_eq]; exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  al := (Subfield.inclusion T.le₂).comp T.an.al
  al_mem := fun c => (T.an.al c).2
  al_le := fun c => T.an.al_le c
  al_s0 := fun i => Subtype.ext (T.an.al_s0 i)
  ρ0 := T.an.ρ0
  ρ0_lt := T.an.ρ0_lt
  al_lnk := fun c => T.an.al_lnk c

theorem mem_completedCompositum_pBasisDatum (T : SettingWithHull p η n n' j m) (y : Fin m → K) (hy : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim T.tb y))
    (w : T.KK) (hw : (w : P) ∈ T.K' ⊔ η.fieldRange.toSubfield) : w ∈ (pBasisDatum T y hy).completedCompositum := by
  show w ∈ closure (_ : Set T.KK)
  apply subset_closure
  have hle : T.K' ⊔ η.fieldRange.toSubfield ≤ (Subfield.closure
      (((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) ∪ Set.range (pBasisDatum T y hy).x)).map T.KK.subtype := by
    refine sup_le (fun a ha => ⟨⟨a, T.le₂ ha⟩, Subfield.subset_closure (Or.inl ha), rfl⟩) ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨⟨η h, T.L_le h⟩, Subfield.subset_closure (Or.inr ⟨h, rfl⟩), rfl⟩
  obtain ⟨w', hw', hww⟩ := hle hw
  have : w' = w := Subtype.ext hww
  rw [← this]; exact hw'

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma coeff_rename_equiv {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ) (φ : MvPolynomial σ R)
    (J : τ →₀ ℕ) : (MvPolynomial.rename e φ).coeff J = φ.coeff (J.equivMapDomain e.symm) := by
  have hJ : (J.equivMapDomain e.symm).mapDomain e = J := by
    ext a; simp [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply]
  have := MvPolynomial.coeff_rename_mapDomain e e.injective φ (J.equivMapDomain e.symm)
  rwa [hJ] at this

theorem false_of_forall_norm_coeff_eval₂_lt_one (K' : Subfield P) (y : Fin m → MvPowerSeries (Fin m) P)
    (hyR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l)) (hyI : ∀ l, CoeffNormLeOne (y l))
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (ρx : MvPowerSeries (Fin m) P) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (h0 : constantCoeff ρx = x)
    (hI : ∀ I, I ≠ 0 → ‖coeff I ρx‖ < 1) (htr : Transcendental (residueSubfield K') (ballResidue x))
    (Gr : MvPolynomial (Option (Fin m)) P) (hGr : ∀ J, Gr.coeff J ∈ K' ∧ ‖Gr.coeff J‖ ≤ 1)
    (J₁ : Option (Fin m) →₀ ℕ) (hF1 : ‖Gr.coeff J₁‖ = 1)
    (hsmall : ∀ I, ‖coeff I (MvPolynomial.eval₂ C (fun o => Option.elim o ρx y) Gr)‖ < 1) : False := by
  classical
  let F : MvPolynomial (Option (Fin m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
    ∑ J ∈ Gr.support, MvPolynomial.monomial J ⟨Gr.coeff J, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hGr J).2⟩
  have hFoc : ∀ J, ((F.coeff J : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = Gr.coeff J := by
    intro J
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h]; rfl
  have hmapF : F.map unitBallInclusion = Gr := by
    ext J; rw [MvPolynomial.coeff_map, unitBallInclusion_apply, hFoc]
  have hFK : ∀ J, ((F.coeff J : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) ∈ K' := fun J => by rw [hFoc]; exact (hGr J).1
  have hF1' : ‖((F.coeff J₁ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)‖ = 1 := by rw [hFoc]; exact hF1
  set r := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) with hr
  set V : Option (Fin m) → MvPowerSeries (Fin m) P := fun o => Option.elim o ρx y with hVdef
  have hρI : CoeffNormLeOne ρx := by
    intro I
    by_cases h : I = 0
    · subst h; rw [coeff_zero_eq_constantCoeff_apply, h0]; exact norm_coe_le_one x
    · exact (hI I h).le
  have hVI : ∀ o, CoeffNormLeOne (V o) := by
    intro o; cases o
    · exact hρI
    · exact hyI _
  have hred : map (σ := Fin m) r (MvPolynomial.eval₂ C (fun o => liftToUnitBall (V o)) F) = 0 := by
    ext I
    rw [coeff_map, map_zero]
    apply (ballResidue_eq_zero_iff _).2
    have e1 := congrArg (coeff I) (map_unitBallInclusion_eval₂_liftToUnitBall V hVI F)
    rw [coeff_map, unitBallInclusion_apply, hmapF] at e1
    rw [e1]; exact hsmall I
  rw [map_residue_eval₂] at hred
  set yb : Fin m → MvPowerSeries (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
    fun l => map r (liftToUnitBall (y l)) with hyb
  have hVb : (fun o => map r (liftToUnitBall (V o))) = fun o => Option.elim o (C (ballResidue x)) yb := by
    funext o; cases o
    · exact map_residue_liftToUnitBall_eq_C x h0 hI
    · rfl
  rw [hVb] at hred
  obtain ⟨Gb, hGbdef⟩ : ∃ Gb : MvPolynomial (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)),
      Gb = MvPolynomial.eval₂ MvPolynomial.C
        (fun o => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) (F.map r) := ⟨_, rfl⟩
  have hGb : MvPolynomial.eval₂Hom C yb Gb = 0 := by
    have e := MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom C yb) MvPolynomial.C
      (fun o => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) (F.map r)
    have hc : (MvPolynomial.eval₂Hom C yb).comp MvPolynomial.C = C := by
      ext a : 1; simp
    have hg : (MvPolynomial.eval₂Hom C yb) ∘
        (fun o => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) =
        fun o => Option.elim o (C (ballResidue x)) yb := by
      funext o; cases o <;> simp
    rw [hGbdef, e, hc, hg]; exact hred
  have hmem : ∀ J, r (F.coeff J) ∈ residueSubfield K' := fun J => ballResidue_mem_residueSubfield _ (hFK J)
  let Ft : MvPolynomial (Option (Fin m)) (residueSubfield K') :=
    ∑ J ∈ F.support, MvPolynomial.monomial J ⟨r (F.coeff J), hmem J⟩
  have hFt : ∀ J, ((Ft.coeff J : residueSubfield K') : IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) = r (F.coeff J) := by
    intro J
    simp only [Ft, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]; rfl
  have hmapFt : Ft.map (algebraMap (residueSubfield K') _) = F.map r := by
    ext J; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]; exact hFt J
  have hGbFt : Gb = MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (algebraMap (residueSubfield K') _))
      (fun o : Option (Fin m) => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) Ft := by
    rw [hGbdef, ← hmapFt, MvPolynomial.eval₂_map]; rfl
  have hFt0 : Ft ≠ 0 := by
    intro h
    have := hFt J₁
    rw [h, MvPolynomial.coeff_zero_apply, ZeroMemClass.coe_zero] at this
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).2 hF1' this.symm
  have hGb0 : Gb ≠ 0 := by
    rw [hGbFt]
    exact fun h => hFt0 (injective_eval₂Hom_option_of_transcendental _ htr (h.trans (map_zero _).symm))
  obtain ⟨J₂, hJ₂⟩ := MvPolynomial.ne_zero_iff.1 hGb0
  let sec := Function.surjInv (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
  let G0 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) := ∑ J ∈ Gb.support, MvPolynomial.monomial J (sec (Gb.coeff J))
  have hG0 : G0.map r = Gb := by
    ext J
    rw [MvPolynomial.coeff_map]
    simp only [G0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · exact Function.surjInv_eq _ _
    · rw [map_zero, MvPolynomial.notMem_support_iff.1 h]
  set G := G0.map unitBallInclusion with hGdef
  have hGJ : ‖G.coeff J₂‖ = 1 := by
    rw [hGdef, MvPolynomial.coeff_map]
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1
    rw [← MvPolynomial.coeff_map, hG0]; exact hJ₂
  have halgP : algebraMap P (MvPowerSeries (Fin m) P) = C := RingHom.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C _ _)
  have hyG : MvPolynomial.aeval y G = map unitBallInclusion (MvPolynomial.eval₂ C (fun l => liftToUnitBall (y l)) G0) := by
    rw [map_unitBallInclusion_eval₂_liftToUnitBall y hyI, MvPolynomial.aeval_def, halgP]
  have hred2 : map r (MvPolynomial.eval₂ C (fun l => liftToUnitBall (y l)) G0) = 0 := by
    rw [map_residue_eval₂, hG0]; exact hGb
  have hlt : ∀ I, ‖coeff I (MvPolynomial.aeval y G)‖ < 1 := by
    intro I
    rw [hyG, coeff_map]
    apply (ballResidue_eq_zero_iff _).1
    have := congrArg (coeff I) hred2
    rw [coeff_map, map_zero] at this
    exact this
  have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval y G) := Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_aeval hyR G
  have := hG G J₂
  rw [hGJ] at this
  exact absurd (supNorm_lt_one hR hlt) (not_lt.2 this)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j m : ℕ} [Fact p.Prime] {η : K →ₐ[k] P}

set_option maxHeartbeats 1600000 in
theorem isAlgebraic_ballResidue_of_existsReductionRelation [CharP k p] (hExistsReductionRelation : ExistsReductionRelation.{u} p) (T : SettingWithHull p η n n' j m)
    (g : K) (c0 : P) (hc0K : c0 ∈ T.K') (hx1 : ‖c0 * η g‖ = 1) :
    IsAlgebraic (residueSubfield T.K') (ballResidue (⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1.le⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) := by
  classical
  by_contra htr
  haveI hPp : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨hadd, hbdd, hK', -, hrestr⟩ := Desingularization.LogResolution.DeckTransformations.RestrictTaylor.restrictTaylor_spec Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap T
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero, mul_zero, norm_zero] at hx1; exact zero_ne_one hx1
  have hc0 : c0 ≠ 0 := by rintro rfl; rw [zero_mul, norm_zero] at hx1; exact zero_ne_one hx1
  let resH : T.KK →+* MvPowerSeries (Fin m) P :=
    { toFun := T.restrictTaylor
      map_one' := by rw [hK' 1 T.K'.one_mem]; exact map_one C
      map_mul' := fun x y => (hadd x y).2
      map_zero' := by rw [hK' 0 T.K'.zero_mem]; exact map_zero C
      map_add' := fun x y => (hadd x y).1 }
  have hresH : ∀ x, resH x = T.restrictTaylor x := fun _ => rfl
  have hres_eta : ∀ h : K, T.restrictTaylor ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := fun h => T.lift_L h
  obtain ⟨y, hy, hGauss⟩ := T.indep
  have hrep : ∀ l, ∃ (nl : ℕ) (f : Fin nl → T.K') (hh : Fin nl → K),
      y l = ∑ i, (f i : P) • T.H.ex ⟨hh i, trivial⟩ := by
    intro l
    obtain ⟨nl, f, gg, hsum⟩ := Submodule.mem_span_set'.1 (hy l).1
    choose hh' hhh using fun i => (gg i).2
    refine ⟨nl, f, fun i => (hh' i : K), ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hhh i]; rfl
  choose nl f hh hyrep using hrep
  let YK : Fin m → T.KK := fun l =>
    ∑ i, (⟨(f l i : P), T.le₂ (f l i).2⟩ : T.KK) * ⟨η (hh l i), T.L_le _⟩
  have hresY : ∀ l, T.restrictTaylor (YK l) = y l := by
    intro l
    rw [← hresH, map_sum, hyrep l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hresH, hresH, hK' _ (f l i).2, hres_eta, MvPowerSeries.smul_eq_C_mul]
  have hcoe : ∀ l, ((YK l : T.KK) : P) = ∑ i, (f l i : P) * η (hh l i) := by
    intro l; simp only [YK]; push_cast; rfl
  have hYAA : ∀ l, ((YK l : T.KK) : P) ∈ T.toUltrametricSetting.adjoinRangeClosure := by
    intro l
    let R := Subring.closure ((T.K' : Set P) ∪ Set.range η)
    have : ((YK l : T.KK) : P) ∈ R := by
      rw [hcoe]
      exact R.sum_mem fun i _ => R.mul_mem (Subring.subset_closure (Or.inl (f l i).2))
        (Subring.subset_closure (Or.inr ⟨_, rfl⟩))
    exact subset_closure this
  have hyR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l) := fun l => hresY l ▸ hrestr (YK l) (hYAA l)
  let xK : T.KK := ⟨c0, T.le₂ hc0K⟩ * ⟨η g, T.L_le g⟩
  have hρ : T.restrictTaylor xK = C c0 * T.H.ex ⟨g, trivial⟩ := by
    rw [← hresH, map_mul, hresH, hresH, hK' _ hc0K, hres_eta]
  have h0 : constantCoeff (T.restrictTaylor xK) = ((⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1.le⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) := (hbdd xK).2.1
  have hI : ∀ I, I ≠ 0 → ‖coeff I (T.restrictTaylor xK)‖ < 1 := by
    intro I hI
    rw [hρ, coeff_C_mul, norm_mul]
    have hne : (⟨g, trivial⟩ : (⊤ : IntermediateField k K)) ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
    have := T.H.cls ⟨g, trivial⟩ hne I hI
    rw [← hx1, norm_mul]
    exact mul_lt_mul_of_pos_left this (norm_pos_iff.2 hc0)
  set WK : Option (Fin m) → T.KK := fun o => Option.elim o xK YK with hWK
  have hYn : ∀ l, ‖((YK l : T.KK) : P)‖ ≤ 1 := by
    intro l
    have h2 := (hbdd (YK l)).2.2
    rw [hresY l] at h2
    rw [show ‖((YK l : T.KK) : P)‖ = ‖YK l‖ from rfl, ← h2]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hy l).2
  have hWn : ∀ o, ‖(WK o : P)‖ ≤ 1 := by
    rintro (_ | l)
    · exact hx1.le
    · exact hYn l
  have hWL : ∀ o, (WK o : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := by
    rintro (_ | l)
    · exact mul_mem (le_sup_left (a := T.K') hc0K)
        (le_sup_right (a := T.K') (b := η.fieldRange.toSubfield) ⟨g, rfl⟩)
    · show ((YK l : T.KK) : P) ∈ _
      rw [hcoe]
      exact sum_mem fun i _ => mul_mem (le_sup_left (a := T.K') (f l i).2)
        (le_sup_right (a := T.K') (b := η.fieldRange.toSubfield) ⟨_, rfl⟩)
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  haveI : CompleteSpace T.KK := T.closed.completeSpace_coe
  haveI : CharP T.KK p := (RingHom.charP_iff_charP T.KK.subtype p).2 inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  have hK'c : IsClosed ((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) := by
    haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
    exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed.preimage continuous_subtype_val
  obtain ⟨z, hz⟩ := T.ysep
  set e := finSuccEquiv m with he
  set a : Fin (m + 1) → T.KK := fun i => WK (e i) with ha
  have hCT' : ∃ Gp : MvPolynomial (Fin (m + 1)) T.KK,
      (∀ I, Gp.coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖Gp.coeff I‖ ≤ 1) ∧ (∃ I, ‖Gp.coeff I‖ = 1) ∧
        ‖MvPolynomial.eval a Gp‖ < 1 :=
    hExistsReductionRelation T.KK (T.K'.comap T.KK.subtype) hK'c K (pBasisDatum T z hz) a (fun i => ⟨mem_completedCompositum_pBasisDatum T z hz _ (hWL _), hWn _⟩)
  obtain ⟨Gp, hGc, ⟨I₁, hI₁⟩, hGlt⟩ := hCT'
  have hS : ∀ I, ‖coeff I (resH (MvPolynomial.eval a Gp))‖ < 1 := fun I =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hbdd _).1 I).trans_lt (by rw [(hbdd _).2.2]; exact hGlt)
  set V : Option (Fin m) → MvPowerSeries (Fin m) P := fun o => Option.elim o (T.restrictTaylor xK) y with hV
  have hWV : ∀ o, resH (WK o) = V o := by
    rintro (_ | l)
    · rfl
    · exact hresY l
  have hS2 : resH (MvPolynomial.eval a Gp) = MvPolynomial.eval₂ C (V ∘ e) (Gp.map T.KK.subtype) := by
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
      MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    · exact hK' _ (hGc I).1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, ha, hWV]
  set Gr := MvPolynomial.rename e (Gp.map T.KK.subtype) with hGr
  have hGrc : ∀ J, Gr.coeff J = ((Gp.coeff (J.equivMapDomain e.symm) : T.KK) : P) := fun J => by
    rw [hGr, coeff_rename_equiv, MvPolynomial.coeff_map]; rfl
  have hsmall : ∀ I, ‖coeff I (MvPolynomial.eval₂ C (fun o => Option.elim o (T.restrictTaylor xK) y) Gr)‖ < 1 := by
    intro I
    rw [hGr, MvPolynomial.eval₂_rename, ← hS2]; exact hS I
  refine false_of_forall_norm_coeff_eval₂_lt_one T.K' y hyR (fun l => (hy l).2) hGauss (T.restrictTaylor xK) _ h0 hI htr Gr
    (fun J => by rw [hGrc]; exact hGc _) (I₁.equivMapDomain e) ?_ hsmall
  rw [hGrc]
  have : (I₁.equivMapDomain e).equivMapDomain e.symm = I₁ := by
    ext i; simp [Finsupp.equivMapDomain_apply]
  rw [this]; exact hI₁

end

end Desingularization.LogResolution.DeckTransformations.CompletedCompositum

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.BallResidues Desingularization.LogResolution.DeckTransformations.CompletedCompositum

set_option maxHeartbeats 800000 in
theorem residueClassesConstant_of_existsReductionRelation {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hExistsReductionRelation : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsReductionRelation.{u} p) :
    ResidueClassesConstant k p := by
  intro K P _ _ _ _ _ η n n' j m T ⟨F⟩ g hg0
  have hηg : η g ≠ 0 := (map_ne_zero η).2 hg0
  obtain ⟨c0, hc0P, hc0⟩ := T.P₀_onto (‖η g‖⁻¹) (inv_nonneg.2 (norm_nonneg _))
  have hc0K : c0 ∈ T.K' := T.le₁ hc0P
  have hn : ‖c0‖ * ‖η g‖ = 1 := by rw [hc0, inv_mul_cancel₀ (norm_ne_zero_iff.2 hηg)]
  have hx1 : ‖c0 * η g‖ = 1 := by rw [norm_mul, hn]
  let xo : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1.le⟩
  have hP : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hpO : ((p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = 0 := by
    rw [show ((p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = unitBallInclusion (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) from rfl, map_natCast]; exact CharP.cast_eq_zero P p
  have hκ : CharP (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    rw [← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)), show (p : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = 0 from Subtype.ext hpO, map_zero]
  have hkk : CharP (residueSubfield T.K') p := ((algebraMap (residueSubfield T.K') _).charP_iff_charP p).2 hκ
  have halg := isAlgebraic_ballResidue_of_existsReductionRelation hExistsReductionRelation T g c0 hc0K hx1
  obtain ⟨e, hsep⟩ := exists_isSeparable_pow_of_isAlgebraic (residueSubfield T.K') halg
  have hrad : ballResidue xo ^ p ^ e ∈ residueSubfield T.K' := by
    have hpow : ballResidue (xo ^ p ^ e) = ballResidue xo ^ p ^ e := map_pow (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) _ _
    have hmem : ((xo ^ p ^ e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := by
      rw [show ((xo ^ p ^ e : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = (c0 * η g) ^ p ^ e from rfl]
      exact pow_mem (mul_mem (le_sup_left (a := T.K') hc0K)
        (le_sup_right (a := T.K') (b := η.fieldRange.toSubfield) ⟨g, rfl⟩)) _
    have := ballResidue_mem_residueSubfield_of_isSeparable T.prim (xo ^ p ^ e) hmem (by rw [hpow]; exact hsep)
    rwa [hpow] at this
  have hmem := mem_of_radicialMemFrobeniusAdjoinIsConstant Desingularization.LogResolution.DeckTransformations.radicialMemFrobeniusAdjoinIsConstant (residueSubfield T.K') (frameResidues F) (ballResidue xo)
    (ballResidue_coeff_mul_mem_adjoin T.toUltrametricSetting F g c0 hc0K hx1.le) ⟨e, hrad⟩
    (fun N => exists_ballResidue_eq_sum_mul_pow T.toUltrametricSetting F g hg0 c0 hc0K hx1.le hn N)
  obtain ⟨a, haK, ha⟩ := hmem
  refine ⟨a / c0, T.K'.div_mem haK hc0K, ?_⟩
  have hlt : ‖c0 * η g - (a : P)‖ < 1 := (ballResidue_eq_iff xo a).1 ha.symm
  have heq : η g - (a : P) / c0 = (c0 * η g - a) * c0⁻¹ := by
    have hc0ne : c0 ≠ 0 := by rintro rfl; rw [norm_zero, zero_mul] at hn; exact zero_ne_one hn
    field_simp
  rw [heq, norm_mul, norm_inv, hc0, inv_inv]
  calc ‖c0 * η g - (a : P)‖ * ‖η g‖ < 1 * ‖η g‖ :=
        mul_lt_mul_of_pos_right hlt (norm_pos_iff.2 hηg)
    _ = ‖η g‖ := one_mul _

end Desingularization.LogResolution.DeckTransformations
