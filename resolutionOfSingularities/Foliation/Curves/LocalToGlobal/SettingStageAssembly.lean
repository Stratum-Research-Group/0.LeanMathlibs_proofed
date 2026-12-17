import Foliation.Curves.LocalToGlobal.NormalisedDataStatement
import Foliation.Curves.LocalToGlobal.SettingFromModelStages
import Foliation.Curves.LocalToGlobal.TowerForDerivation
import Foliation.Curves.LocalToGlobal.ResidueLifts
import Foliation.Curves.LocalToGlobal.StrictHenselDerivationFacts

universe u

namespace Foliation.Curves.LocalToGlobal

open Statement.CompleteModels GlobalStep Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem isKummerNormalizedSetting_update_ev (S : StrictHenselianSetting k Ω E) (Osh : Subalgebra k E) (ev : E → Ω) (T : BlockTower Ω) (nz : ℕ)
    (z : Fin nz → Ω) (T' : BlockTower Ω) (lx : Fin S.frame.valueRank → E) (lt : Fin S.frame.residueTrdeg → E) (ly : T'.Index → E)
    (hev : ∀ h ∈ S.kummerNormalization, ev h = S.residueEval h) (hS : IsKummerNormalizedSetting S) :
    IsKummerNormalizedSetting { S with strictHenselization := Osh, residueEval := ev, thickTower := T, denseBlockLength := nz, denseBlock := z, extendedTower := T', monomialCoordLift := lx, transcendentalCoordLift := lt, towerCoordLift := ly } := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hS
  set S' : StrictHenselianSetting k Ω E :=
    { S with strictHenselization := Osh, residueEval := ev, thickTower := T, denseBlockLength := nz, denseBlock := z, extendedTower := T', monomialCoordLift := lx, transcendentalCoordLift := lt, towerCoordLift := ly } with hS'
  have hel : ∀ l, S.derivParam l ∈ S.kummerNormalization := fun l => h11 _ (h5 l)
  have hEl : ∀ l, S'.derivParamResidue l = S.derivParamResidue l := fun l => hev _ (hel l)
  have hA : S'.ExistsNonzeroParamResidue ↔ S.ExistsNonzeroParamResidue := by
    show (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S'.derivParamResidue l ≠ 0) ↔ (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.derivParamResidue l ≠ 0)
    simp only [hEl]
  have habar : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S'.derivParamLogResidue i = S.derivParamLogResidue i := by
    intro i hi
    obtain ⟨g, hg, he⟩ := h12 i hi
    apply hev
    show S.normalizedDerivation (S.regularParams i) / S.regularParams i ∈ S.kummerNormalization
    by_cases h0 : S.regularParams i = 0
    · rw [h0, div_zero]; exact S.kummerNormalization.zero_mem
    · rw [he, mul_div_cancel_left₀ _ h0]; exact hg
  have hstar : S'.minSlope = S.minSlope := by
    show min S.connectionSlope (⨅ i : Fin S.dim, if (i : ℕ) < S.numRoots ∧ S'.derivParamLogResidue i ≠ 0 then addVal (S'.derivParamLogResidue i) else ⊤) =
      min S.connectionSlope (⨅ i : Fin S.dim, if (i : ℕ) < S.numRoots ∧ S.derivParamLogResidue i ≠ 0 then addVal (S.derivParamLogResidue i) else ⊤)
    congr 1
    refine iInf_congr fun i => ?_
    by_cases hi : (i : ℕ) < S.numRoots
    · rw [habar i hi]
    · simp [hi]
  refine ⟨h1, h2, h3, h4, h5, h6, fun h hh => by show ev h ∈ S.residueField; rw [hev h hh]; exact h7 h hh, h8, h9, h10, h11, h12, ?_, h14, ?_, ?_, ?_⟩
  · intro hnA; exact h13 (fun h => hnA (hA.mpr h))
  · intro hnA l hl
    obtain ⟨b, hb, rest⟩ := h15 (fun h => hnA (hA.mpr h)) l hl
    exact ⟨b, fun l' => ⟨(hb l').1, (hev _ (hb l').1).trans (hb l').2⟩, rest⟩
  · intro hcA; exact h16 (hA.mp hcA)
  · intro hnA hδ
    show S'.minSlope ≠ ⊤
    rw [hstar]
    exact h17 (fun h => hnA (hA.mpr h)) (fun h hh => (hev _ (h11 h hh)).symm.trans (hδ h hh))

theorem existsNonzeroParamResidue_update_ev (S : StrictHenselianSetting k Ω E) (Osh : Subalgebra k E) (ev : E → Ω) (T : BlockTower Ω) (nz : ℕ)
    (z : Fin nz → Ω) (T' : BlockTower Ω) (lx : Fin S.frame.valueRank → E) (lt : Fin S.frame.residueTrdeg → E) (ly : T'.Index → E)
    (hev : ∀ h ∈ S.kummerNormalization, ev h = S.residueEval h) (hS : IsKummerNormalizedSetting S) :
    StrictHenselianSetting.ExistsNonzeroParamResidue { S with strictHenselization := Osh, residueEval := ev, thickTower := T, denseBlockLength := nz, denseBlock := z, extendedTower := T', monomialCoordLift := lx, transcendentalCoordLift := lt, towerCoordLift := ly }
      ↔ S.ExistsNonzeroParamResidue := by
  have hel : ∀ l, S.derivParam l ∈ S.kummerNormalization := fun l => hS.2.2.2.2.2.2.2.2.2.2.1 _ (hS.2.2.2.2.1 l)
  show (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ ev (S.derivParam l) ≠ 0) ↔ (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.residueEval (S.derivParam l) ≠ 0)
  simp only [fun l => hev _ (hel l)]

theorem nu_nonneg_of_norm_le_one {a : Ω} (h : ‖a‖ ≤ 1) : 0 ≤ addVal a := by
  classical
  unfold addVal
  by_cases ha : a = 0
  · rw [if_pos ha]; exact le_top
  · rw [if_neg ha]
    exact EReal.coe_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg a) h))

theorem isUnit_subalgebra_iff_inv_mem {H : Subalgebra k E} (x : H) : IsUnit x ↔ ((x : E) ≠ 0 ∧ (x : E)⁻¹ ∈ H) := by
  rw [isUnit_iff_isUnitIn]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨x.2, h.1, h.2⟩⟩

theorem existsStdSetting_of_inputs (hB1 : ExistsKummerNormalizedSetting.{u}) (hH : ExistsStrictHenselizationInAlgClosure.{u}) (hC4 : Local.Uniformization.ForallScaledGoodChartExists.{u})
    (hND : ExistsNonzeroDerivation.{u}) : ExistsStdSetting.{u} := by
  classical
  intro k K _ _ _ _ D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hwR hvg A₀ fπ l hA hAW hcent hwA hfA hf0 hfgen hl0
    hl hnt
  obtain ⟨Ω, E, iN, iU, iA, iF, iE, S₀, ι, hB0, hDc⟩ := exists_isSettingOverPoint D l w A₀ hA hwA hnt
  have hB0' := hB0
  obtain ⟨hchar, hStd, hAC, hAlg, hKfg, hAle, hAfg, hAfrac, hpT, hOeq, hOnorm, hOdim, hres_mem, hres_surj,
    hres_add, hres_mul, hres_alg, hres_zero, hK, hSA, hSO, hwv⟩ := hB0'
  obtain ⟨r', m, n, Osharp, c0, ps, bl, al, ρ, api, hbody⟩ :=
    hB1 k K D hD sX AX hX hs W hWm hWv β hβ hβZ w hw hvg A₀ fπ l hA hAW hcent hwA hfA hf0 hfgen hl Ω E S₀ ι hB0 hDc
  simp only at hbody
  obtain ⟨hB1o, hOint, hρadd, hρmul, hρalg, hρsurj, hρzero, hρres, hv1, hv2, hv3, hv4, hv5, hδT⟩ := hbody
  set S1 : StrictHenselianSetting k Ω E := { S₀ with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, blockPosition := ps, block := bl, connectionCoeff := al, residueEval := ρ } with hS1
  haveI := hchar
  haveI : IsAlgClosed Ω := hStd.1.2.2.isAlgClosed
  obtain ⟨hreg, hspanN, -⟩ := hB1o.2.2.2.2.2.1
  haveI : IsLocalRing Osharp := hreg.toIsLocalRing
  haveI : IsIntegrallyClosed Osharp := hOint

  obtain ⟨Osh, ev, hle, hHens, hIE, hspan, hevadd, hevmul, hevalg, hevmem, hevsurj, hevρ⟩ :=
    hH k Ω E Osharp S₀.residueField ρ (fun h hh => hB1o.2.2.2.2.2.2.1 h hh) hρsurj hρadd hρmul hρalg (by
      intro h
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_subalgebra_iff_inv_mem, hρzero h h.2]
      tauto)

  let δ : Derivation k S₀.residueField S₀.residueField := if h : S1.NoNonzeroParamResidue then (hδT h).choose else 0
  obtain ⟨Dt, T, nz, z, T', hDtext, hC4T, hTbody⟩ := exists_tower_for_derivation hC4 hND S₀.residueField S₀.frame hStd δ

  have hcX : ∀ i, S₀.frame.valueCoord i ∈ S₀.residueField ∧ S₀.frame.valueCoord i ≠ 0 := fun i => ⟨hStd.2.valueCoord_mem i, hStd.2.valueCoord_ne_zero i⟩
  have hcT : ∀ j, S₀.frame.residueCoord j ∈ S₀.residueField ∧ S₀.frame.residueCoord j ≠ 0 := by
    intro j
    refine ⟨hStd.2.residueCoord_mem j, fun h0 => ?_⟩
    have h1 := hStd.2.residueCoord_algIndep (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
    rw [MvPolynomial.aeval_X, h0, norm_zero] at h1
    exact zero_ne_one h1
  have hcY : ∀ p : T'.Index, T'.elemAt p ∈ S₀.residueField ∧ T'.elemAt p ≠ 0 := yy_mem_ne_zero hC4T
  choose ax bx hax hbx hx using fun i => exists_lift_div_of_ne_zero S₀ hpT hOeq hres_surj hres_zero (hcX i).1 (hcX i).2
  choose at' bt hat hbt ht using fun j => exists_lift_div_of_ne_zero S₀ hpT hOeq hres_surj hres_zero (hcT j).1 (hcT j).2
  choose ay by' hay hby hy using fun p => exists_lift_div_of_ne_zero S₀ hpT hOeq hres_surj hres_zero (hcY p).1 (hcY p).2
  set S3 : StrictHenselianSetting k Ω E := { S₀ with numRoots := r', rootDegree := m, regularParams := n, kummerNormalization := Osharp, divisorExponent := c0, blockPosition := ps, block := bl, connectionCoeff := al, residueEval := ev, strictHenselization := Osh, thickTower := T, denseBlockLength := nz, denseBlock := z, extendedTower := T', monomialCoordLift := fun i => (ax i : E) / (bx i : E), transcendentalCoordLift := fun j => (at' j : E) / (bt j : E), towerCoordLift := fun p => (ay p : E) / (by' p : E) } with hS3
  have hevO : ∀ h ∈ S1.kummerNormalization, ev h = S1.residueEval h := fun h hh => hevρ h hh
  have hB1o3 : IsKummerNormalizedSetting S3 := isKummerNormalizedSetting_update_ev S1 Osh ev T nz z T' (fun i => (ax i : E) / (bx i : E))
    (fun j => (at' j : E) / (bt j : E)) (fun p => (ay p : E) / (by' p : E)) hevO hB1o
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hB1o3
  have hOK : ∀ h ∈ S₀.localRing, h ∈ S₀.functionField := by
    intro h hh
    have hh' : h ∈ (S₀.localRing : Set E) := hh
    rw [hOeq] at hh'
    obtain ⟨a, b, -, rfl⟩ := hh'
    exact S₀.functionField.div_mem (hAle a.2) (hAle b.2)
  have hOle : ∀ h ∈ S₀.localRing, h ∈ Osharp := by
    intro h hh
    have : h ∈ (S3.kummerNormalization : Set E) := by
      rw [b4]
      refine ⟨?_, ?_⟩
      · rw [show h = algebraMap S₀.functionField E ⟨h, hOK h hh⟩ from rfl]
        exact IntermediateField.algebraMap_mem _ _
      · exact isIntegral_algebraMap (x := (⟨h, hh⟩ : S₀.localRing))
    exact this
  have hevres : ∀ h ∈ S₀.localRing, ev h = S₀.residueMap h := fun h hh => (hevρ h (hOle h hh)).trans (hρres h hh)
  have hA₀R : A₀ ≤ w.R := by
    obtain ⟨p, -, hp⟩ := hwA
    exact hp ▸ le_localizationAt A₀ p
  have hιO : ∀ a ∈ A₀, ι a ∈ S₀.localRing := fun a ha => hSO ▸ Subalgebra.mem_map.mpr ⟨a, hA₀R ha, rfl⟩
  have hwle : ∀ a ∈ A₀, w.v a ≤ 1 := by
    intro a ha
    obtain ⟨R, ⟨q, -, hR⟩, hc⟩ := hcent
    exact (hc.2 a (hR ▸ le_localizationAt A₀ q ha)).1
  have hwv3 : ∀ a ∈ A₀, ‖ev (ι a)‖ = w.v a := fun a ha => by rw [hevres _ (hιO a ha), hwv a ha]
  have hS3 : S3.IsStandard := by
    refine
      { charZero := hchar, frame_standard := hStd, extendedTower_spec := hC4T, isAlgClosed := hAC, isAlgebraic := hAlg, functionField_fg := hKfg,
        affineRing_le := hAle, affineRing_fg := hAfg, affineRing_fraction := hAfrac, centrePrime_isPrime := hpT, localRing_eq := hOeq, localRing_normal := hOnorm,
        localRing_dim := hOdim, residueMap_mem := hres_mem, residueMap_surj := hres_surj, residueMap_add := hres_add, residueMap_mul := hres_mul,
        residueMap_algebraMap := hres_alg, residueMap_eq_zero_iff := hres_zero, numRoots_le := b1, rootDegree_pos := b2, regularParams_pow_mem := b3, kummerNormalization_eq := b4,
        regularParams_mem := b5, kummerNormalization_regular := b6, residueEval_mem_residueField := b7, regularParams_homogeneous := b8, divisorExponent_eq_zero := b9, blockPosition_eq_zero := b10,
        foliationDerivation_mem := ?_, foliationDerivation_ne_zero := ?_, normalizedDerivation_mem := b11, normalizedDerivation_logarithmic := b12, kummerNormalization_le := hle, strictHenselization_henselian := hHens,
        strictHenselization_indEtale := ⟨hle, hIE⟩, residueEval_add := hevadd, residueEval_mul := hevmul, residueEval_algebraMap := hevalg, residueEval_mem := hevmem,
        residueEval_surj := hevsurj, residueEval_eq_residueMap := hevres, residueCoordLift_fraction := ?_, residueMap_residueCoordLift := ?_, residueValuation_nonneg_of_mem_affineRing := ?_, blockPosition_lt_and_injective_in_block := b13,
        connectionCoeff_mem := b14, derivParam_expansion_connectionMatrix := b15, blockPosition_eq_zero_of_existsNonzeroParamResidue := b16, minSlope_ne_top := b17 }
    · intro h hh
      obtain ⟨a, rfl⟩ := (hK h).mp hh
      show S₀.foliationDerivation (ι a) ∈ S₀.functionField
      rw [hDc a]
      exact (hK _).mpr ⟨_, rfl⟩
    · obtain ⟨a, ha⟩ : ∃ a, D a ≠ 0 := by
        by_contra h
        exact hD (Derivation.ext fun x => by_contra fun hx => h ⟨x, hx⟩)
      refine ⟨ι a, (hK _).mpr ⟨a, rfl⟩, ?_⟩
      show S₀.foliationDerivation (ι a) ≠ 0
      rw [hDc a]
      exact (map_ne_zero_iff _ ι.toRingHom.injective).mpr (mul_ne_zero hl0 ha)
    · rintro ((i | j | p))
      · exact ⟨ax i, bx i, hax i, hbx i, rfl⟩
      · exact ⟨at' j, bt j, hat j, hbt j, rfl⟩
      · exact ⟨ay p, by' p, hay p, hby p, rfl⟩
    · rintro ((i | j | p))
      · exact hx i
      · exact ht j
      · exact hy p
    · intro h hh
      have hh' : h ∈ A₀.map ι := hSA ▸ hh
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hh'
      show 0 ≤ addVal (ev (ι a))
      exact nu_nonneg_of_norm_le_one (by rw [hwv3 a ha]; exact hwle a ha)

  have hker : S3.KerEvSpannedByN := by
    intro h hh h0
    obtain ⟨hHL, hmem⟩ := hHens
    obtain ⟨hLsh, hspan'⟩ := hspan
    have hm : (⟨h, hh⟩ : Osh) ∈ IsLocalRing.maximalIdeal Osh := (hmem ⟨h, hh⟩).mpr h0
    let n' : Fin S3.dim → Osh := fun i => ⟨n i, hle (b5 i)⟩
    have hle2 : IsLocalRing.maximalIdeal Osh ≤ Ideal.span (Set.range n') := by
      rw [← hspan', ← hspanN]
      show Ideal.map (Subalgebra.inclusion hle) _ ≤ _
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨a, ⟨i, hi⟩, rfl⟩
      apply Ideal.subset_span
      exact ⟨i, Subtype.ext hi.symm⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hle2 hm)
    refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    rw [AddSubmonoidClass.coe_finsetSum] at this
    simp only [MulMemClass.coe_mul] at this
    show h = ∑ i, n i * (c i : E)
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨Ω, E, iN, iU, iA, iF, iE, S3, ι, api, hS3, hker, hK, hSA, hSO, hwv3, hDc, ?_, hv1, hv2, hv3, hv4, hv5⟩

  intro hB
  have hB1' : S1.NoNonzeroParamResidue := fun h => hB ((existsNonzeroParamResidue_update_ev S1 Osh ev T nz z T' (fun i => (ax i : E) / (bx i : E))
    (fun j => (at' j : E) / (bt j : E)) (fun p => (ay p : E) / (by' p : E)) hevO hB1o).mpr h)
  have hδ : δ = (hδT hB1').choose := by simp only [δ, dif_pos hB1']
  have hspec := (hδT hB1').choose_spec
  rw [← hδ] at hspec
  refine ⟨Dt, fun h hh => ?_, hTbody⟩
  have hd : S1.normalizedDerivation h ∈ Osharp := b11 h hh
  show ev (S1.normalizedDerivation h) = derivationToFun Dt (ev h)
  rw [hevρ _ hd, hevρ h hh]
  have hx : ρ h ∈ S₀.residueField := by
    have h7 := b7 h hh
    rwa [show S3.residueEval h = ρ h from hevρ h hh] at h7
  exact (hspec h hh ⟨ρ h, hx⟩ rfl).trans (hDtext ⟨ρ h, hx⟩).symm

theorem existsSettingForValuation_of_inputs (hG : ExistsChartGeneratorData.{u}) (hB1 : ExistsKummerNormalizedSetting.{u}) (hH : ExistsStrictHenselizationInAlgClosure.{u}) (hC4 : Local.Uniformization.ForallScaledGoodChartExists.{u})
    (hND : ExistsNonzeroDerivation.{u}) (hB2 : StdSettingChoiceLemmas.{u}) : ExistsSettingForValuation.{u} :=
  existsSettingForValuation_of_stages hG (existsStdSetting_of_inputs hB1 hH hC4 hND) hB2

end Foliation.Curves.LocalToGlobal
