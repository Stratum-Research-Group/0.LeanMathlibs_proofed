import Desingularization.FunctorialResolution.SetupOverBase.LocalizedSections.FrobeniusResidue
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.SetupOverBase.LocalizedSections

private lemma reesTube_isIntegralOverIdeal_of_idem {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    (I : Ideal R) (hI : I = ⊤) (x : K) (hx : IsIdempotentElem x) : IsIntegralOverIdeal I x := by
  refine ⟨1, fun i => if i = 1 then -1 else 0, fun i => by rw [hI, Ideal.top_pow]; exact Submodule.mem_top, ?_⟩
  have hx2 : x * x = x := hx.eq
  simp [Finset.sum_range_succ, pow_two, hx2]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem reesTubeSetupFromJetData (hSE2 : Desingularization.FunctorialResolution.ProofSteps.ReesChartsExist.{u}) (hSE3L : Desingularization.FunctorialResolution.ProofSteps.JetDataLocalizes.{u}) (hSE5 : Desingularization.FunctorialResolution.ProofSteps.BlowupChartsSmooth.{u})
    (hPDL : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimensionOfPieceLe.{u}) (hSqL : FrobeniusImageLocalizes.{u}) (hBC : BasisChartConditions.{u}) : ReesTubeSetupFromJetData.{u} := by
  unfold ReesTubeSetupFromJetData
  intro k _ _ p _ _ A' _ _ _ _ 𝔞' IS' Q' hRees hFG h h₃ hCCB s ed hed horth hsum hdim B _ _ _ _ _ _ g' _ QB hQB
    hprime hsmooth hnzdA hnzdI φB hφB M e m hM hm hme dom J κ' w piece σV d τ t hJB hPres hdeg hFG2 hκ hσ hEt hEt2 hτ
    hpiece hwe f hf hjet B' _ _ _ _ hloc _ _
  set 𝔞B := Ideal.map (algebraMap A' B) 𝔞' with h𝔞B
  set ISB := Ideal.map (algebraMap A' B) IS' with hISB
  have hbase : QB.baseIdeal = ISB := hQB.1
  obtain ⟨QB', hR', hFG', hdvd', -, -⟩ :=
    hSE2 k B' (Ideal.map (algebraMap B B') 𝔞B) (Ideal.map (algebraMap B B') ISB) 1 1 le_rfl le_rfl
  have hbase' : QB'.baseIdeal = Ideal.map (algebraMap B B') QB.baseIdeal := by rw [hR'.1, hbase]
  have hRB : IsReesData QB (𝔞B ^ 1 * ISB ^ 1) QB.baseIdeal := by rw [hbase]; exact hQB
  have hR'c : IsReesData QB' (Ideal.map (algebraMap B B') (𝔞B ^ 1 * ISB ^ 1))
      (Ideal.map (algebraMap B B') QB.baseIdeal) := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hbase]; exact hR'
  have hm1 : 1 ≤ m := by omega
  obtain ⟨ι, κ'', σV', φK, hι, hφK, hJB', hPres', hκ'', hσV', hσ'', hEt', hEt2', hτ'⟩ :=
    hSE3L k p B (𝔞B ^ 1 * ISB ^ 1) QB hRB hprime e m hm1 hme J κ' w σV hJB hPres hκ hσ d τ t hEt hEt2 hτ f hf B' QB' hR'c
  have hm0 : m ≠ 0 := by omega
  have hres : ∀ c, Ideal.Quotient.mk QB.baseIdeal (σV c) = (c : B ⧸ QB.baseIdeal) := fun c =>
    LocalizedSections.frobeniusSection_residue k B QB.baseIdeal (p ^ e) m hm0 κ' σV hκ hσ c
  have hlocP := hSqL k p B B' QB.baseIdeal hprime e σV hres f hf hloc QB'.baseIdeal hbase' ι hι
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf (by simp)
  haveI domB' : IsDomain (powerSubalgebra k QB'.baseIdeal (p ^ e)) :=
    @IsLocalization.isDomain_of_le_nonZeroDivisors _ _ (Submonoid.powers f) _ _
      (ι : powerSubalgebra k QB.baseIdeal (p ^ e) →+* powerSubalgebra k QB'.baseIdeal (p ^ e)).toAlgebra hlocP dom
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  obtain ⟨L, N, n₀, ρ, IB, aB, κ, c1, hJG⟩ := hjet (powerSubalgebra k QB'.baseIdeal (p ^ e)) ι hlocP
  obtain ⟨h10, hsE, htE, hgpd, htorus, hcomm, hpt, hquot, hstab⟩ := hJG
  have hprime' : QB'.baseIdeal.IsPrime := by
    rw [hbase']
    refine IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (σV f)) B' _ hprime ?_
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨n, rfl⟩ hx
    exact hf (hprime.mem_of_pow_mem n hx)
  have hsmooth' : Algebra.Smooth k (B' ⧸ QB'.baseIdeal) := by
    rw [hbase']
    exact quotientSmoothOfSmoothMap k B B' (RingHom.Smooth.holdsForLocalizationAway B' (σV f)) _ hsmooth
  let S : JetTubes.JetSetup k B' (FractionRing B') QB' (p ^ e) m :=
    { jetData := J.map ι.toRingHom
      truncatedJetMap := κ''
      jetElements := fun i => φK (w i)
      isJetOf := hJB'
      presented := hPres'
      reesAlgebra_fg := hFG'
      ideal_isRadical := hprime'.isRadical
      truncatedJetMap_pow := hκ''
      t_dvd_of_mem_ideal := hdvd'
      jetLift := σV'
      jetLift_spec := hσ''
      dim := d
      etaleCoordinates := fun i => ι (τ i)
      etaleCoordinates_etale := hEt'
      groupoidIdeal := (J.map ι.toRingHom).basisChangeIdeal k
      f₀ := 1
      f₀_ne := h10
      sE_smooth := hsE
      tE_smooth := htE
      gpd := hgpd
      hasTheta := htorus
      thComm := hcomm
      exists_groupoid_point := hpt
      f := 1
      L := L
      N := N
      n₀ := n₀
      ρ := ρ
      quotientIdealI := IB
      quotientIdealA := aB
      κ := κ
      coefficientMap := c1
      quotient := hquot
      fittingExponent := h
      innerBound := M
      M := M
      innerBound_le := le_rfl
      m_eq := hm
      m_le_q := hme
      perfectField := inferInstance
      p := p
      p_prime := inferInstance
      charP := inferInstance
      e := e
      q_eq := rfl
      finiteType := inferInstance
      isReduced := inferInstance
      ideal_isPrime := hprime'
      smooth_quotient := hsmooth'
      liftedCoordinates := fun i => algebraMap B B' (t i)
      liftedCoordinates_etale := hEt2'
      etaleCoordinates_eq := hτ'
      isUnit_jetLift_f := by simp
      relativeDim := 0
      h₃ := h₃
      tubeLevel := 4 * M + 2 * h + 2
      consts := ⟨hM, le_rfl, by omega⟩
      tubeLevel_bound := by omega
      quotientStable := hstab }
  letI algAB' : Algebra A' B' := ((algebraMap B B').comp (algebraMap A' B)).toAlgebra
  haveI : IsScalarTower A' B B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k A' B' := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k A' B,
      ← IsScalarTower.algebraMap_apply k B B'])
  haveI hlocAB' := IsLocalization.localization_localization_isLocalization (Submonoid.powers g')
    (Submonoid.powers (σV f)) B'
  have hmapc : ∀ I : Ideal A', Ideal.map (algebraMap A' B') I =
      Ideal.map (algebraMap B B') (Ideal.map (algebraMap A' B) I) := fun I => by
    rw [Ideal.map_map]; rfl
  have hQC : IsReesData QB' (Ideal.map (algebraMap A' B') (𝔞' ^ 1 * IS' ^ 1)) (Ideal.map (algebraMap A' B') IS') := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hmapc, hmapc]; exact hR'
  have hφ : (φK.comp φB).comp (algebraMap A' (FractionRing A')) =
      (algebraMap B' (FractionRing B')).comp (algebraMap A' B') := by
    rw [RingHom.comp_assoc, hφB, ← RingHom.comp_assoc, hφK]; rfl
  haveI : Algebra.Smooth A' B := Algebra.Smooth.of_isLocalization_Away g'
  haveI : Algebra.FormallyUnramified A' B := Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers g')
  haveI : Nontrivial B :=
    ⟨⟨0, 1, fun h01 => hprime.ne_top ((Ideal.eq_top_iff_one _).2 (h01 ▸ QB.baseIdeal.zero_mem))⟩⟩
  have hbound : ∀ i : Fin J.rank, piece i ≤ J.rank + d := by
    intro i
    have hD := hpiece i
    have hidem : IsIdempotentElem (φB (ed (piece i))) := by
      unfold IsIdempotentElem; rw [← map_mul, (hed _ hD).2.eq]
    have hmem : φB (ed (piece i)) ∈ QB.piece 0 := by
      show φB (ed (piece i)) ∈ (QB.piece 0 : Set (FractionRing B))
      rw [hQB.2 0]
      exact reesTube_isIntegralOverIdeal_of_idem _ (by simp) _ hidem
    have hRBb : IsReesData QB (𝔞B ^ 1 * QB.baseIdeal ^ 1) QB.baseIdeal := by rw [hbase]; exact hQB
    refine hPDL k p B (FractionRing B) QB 𝔞B 1 1 e m d t le_rfl le_rfl hRBb hprime hsmooth hEt2 hm1 hme hnzdA hnzdI
      κ' J w hJB hPres hdeg _ (piece i) hmem hidem ⟨i, hwe i⟩ (fun Qe hRe => ?_)
    have hdimB := LocalizedSections.canonicalDimension_localization k A' (FractionRing A') B (FractionRing B) 0
      (Module.Free.of_subsingleton _ _) (by rw [Module.finrank, rank_subsingleton' (R := B) (M := Ω[B⁄A'])]; simp) φB hφB 𝔞' IS' 1 1 Q' QB hRees hQB
      (piece i) (ed (piece i)) (hed _ hD).1 (hed _ hD).2 (hdim _ hD) Qe hRe
    simpa using hdimB
  have hRS : IsReesData QB' (Ideal.map (algebraMap B B') 𝔞B ^ 1 * QB'.baseIdeal ^ 1) QB'.baseIdeal := by
    rw [hR'.1]; exact hR'
  obtain ⟨T⟩ := hSE5 k B' QB' (p ^ e) m S (Ideal.map (algebraMap B B') 𝔞B) 1 1 le_rfl le_rfl hRS
    (fun i j => if piece i = piece j then piece i else 0) (by
      intro i j a' b' hi hj
      have h₁ : φK (w i) ∈ QB'.piece (a' + 1, 0) := by
        have hw := hJB'.1 i
        rw [show (J.map ι.toRingHom).degree i = (a' + 1, 0) from hi] at hw
        exact hw
      have h₂ : φK (w j) ∈ QB'.piece (0, b' + 1) := by
        have hw := hJB'.1 j
        rw [show (J.map ι.toRingHom).degree j = (0, b' + 1) from hj] at hw
        exact hw
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hBC k A' B'
        (IsLocalization.localizationLocalizationSubmodule (Submonoid.powers g') (Submonoid.powers (σV f)))
        (𝔞' ^ 1 * IS' ^ 1) IS' Q' hRees hFG h h₃ hCCB s ed hed horth hsum hdim (φK.comp φB) hφ QB' hQC
        (piece i) (piece j) (hpiece i) (hpiece j) a' b' (φK (w i)) (φK (w j)) h₁ h₂
        (by rw [RingHom.comp_apply, ← map_mul]; exact congrArg φK (hwe i))
        (by rw [RingHom.comp_apply, ← map_mul]; exact congrArg φK (hwe j))
      refine ⟨hs1, hs2, ?_, hs3, hs4⟩
      show (if piece i = piece j then piece i else 0) ≤ J.rank + d
      split_ifs
      · exact hbound i
      · exact Nat.zero_le _)
  exact ⟨QB', p ^ e, m, domB', S, T, hR', rfl⟩

end Desingularization.FunctorialResolution.SetupOverBase
