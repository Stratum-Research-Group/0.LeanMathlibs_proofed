import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartParameter.ChartParameter
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.JetsUnderEtaleNeighborhoods
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.JetGroupoidData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.SetupOverBase.GlobalSections
import Desingularization.FunctorialResolution.SetupOverBase.LocalizedSections.FrobeniusResidue
import Desingularization.FunctorialResolution.SetupOverBase.NearPrime
import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.LocalPackages
universe u

open Polynomial

section

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.smooth_of_etale_coordinates {k C : Type u} [Field k] [CommRing C] [Algebra k C] {d : ℕ} (z : Fin d → C)
    (h : (MvPolynomial.aeval z : MvPolynomial (Fin d) k →ₐ[k] C).toRingHom.Etale) : Algebra.Smooth k C := by
  letI : Algebra (MvPolynomial (Fin d) k) C := (MvPolynomial.aeval z : MvPolynomial (Fin d) k →ₐ[k] C).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin d) k) C := IsScalarTower.of_algebraMap_eq (fun c => by
    show algebraMap k C c = MvPolynomial.aeval z (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C])
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) C := h
  haveI : Algebra.Smooth k (MvPolynomial (Fin d) k) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k (MvPolynomial (Fin d) k) C

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.jet_package_after_localization_of_facts (hBB : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasicProperties.{u}) (hSE3L : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsLocalize.{u}) (hSE5 : _root_.Desingularization.FunctorialResolution.GoodSetups.TubeExistsOfChartBounds.{u}) (hPDL : _root_.Desingularization.FunctorialResolution.GoodSetups.PieceDimensionLeJetRankAdd.{u})
    (hSqL : _root_.Desingularization.FunctorialResolution.SetupOverBase.FrobeniusImageLocalizes.{u}) (hBC : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeChartsGood.{u}) (hDC : _root_.Desingularization.FunctorialResolution.GoodSetups.RelativeDimensionAddsUnderSmoothBaseChange.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.JetPackageAfterLocalization.{u} := by
  intro k _ _ p _ _ A K _ _ _ _ _ _ Q hFG h h₃ hCC s ed hP B KB _ _ _ _ _ _ _ g' _ φ QB hbc hQBp M e m hM hm hmq
    J κ' w σV d τ t hJF piece hpc hwp f hf hSE4 B' KB' _ _ _ _ _ _ _ _ _ _ φ' QB' hbc' hCD hPC hLoc
  have hm1 : 1 ≤ m := by omega
  have hISB' : QB'.baseIdeal = QB.baseIdeal.map (algebraMap B B') := hbc'.2.1
  have hP' : QB'.baseIdeal.IsPrime := by rw [hISB']; exact (_root_.Desingularization.FunctorialResolution.SetupOverBase.map_isPrime_and_comap_eq_of_away (B := B') (σV f) QB.baseIdeal hQBp hf).1
  haveI := hP'
  haveI : Nontrivial B' :=
    ⟨⟨0, 1, fun h0 => hP'.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [← h0]; exact QB'.baseIdeal.zero_mem))⟩⟩
  haveI hdom' : IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e)) := inferInstance
  have hFGB : QB.bigradedAlgebra.FG := (hBB A K B KB φ Q QB hbc).2.2.1 hFG
  have hFG' : QB'.bigradedAlgebra.FG := (hBB B KB B' KB' φ' QB QB' hbc').2.2.1 hFGB
  obtain ⟨ι, κ'', σV', hι, -, hjet', hpres', hκp', hσs', hτe', hte', hτt'⟩ :=
    hSE3L k p B KB QB hQBp e m hm1 hmq J κ' w σV d τ t hJF f hf B' KB' φ' QB' hbc'
  have hsmS : Algebra.Smooth k (B' ⧸ QB'.baseIdeal) := _root_.Desingularization.FunctorialResolution.GoodSetups.smooth_of_etale_coordinates _ hte'
  have hσc : ∀ c, Ideal.Quotient.mk QB.baseIdeal (σV c) = (c : B ⧸ QB.baseIdeal) :=
    _root_.Desingularization.FunctorialResolution.SetupOverBase.LocalizedSections.frobeniusSection_residue k B QB.baseIdeal (p ^ e) m (by omega) κ' σV hJF.2.2.1 hJF.2.2.2.1
  have hloc := hSqL k p B B' QB.baseIdeal hQBp e σV hσc f hf inferInstance QB'.baseIdeal hISB' ι hι
  obtain ⟨L, N, n₀, ρ, IB, aB, κ, c1, hf0, hsE, htE, hgpd, hth, htc, hEII, hquot, hstab⟩ :=
    hSE4 (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e)) ι hloc
  let S : @_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k _ B' KB' _ _ _ _ QB' (p ^ e) m hdom' :=
    { jetData := J.map (ι : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e))
      truncatedJetMap := κ'', jetElements := fun i => φ' (w i), isJetOf := hjet', presented := hpres', reesAlgebra_fg := hFG'
      ideal_isRadical := hP'.isRadical, truncatedJetMap_pow := hκp'
      t_dvd_of_mem_ideal := fun Λ _ P t hP a ha =>
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartParameter.parameter_dvd_eval_of_mem_center (fun n n' m₁ m₂ h₁ h₂ => (hCD n n' m₁ m₂ h₁ h₂).2) P t hP a ha
      jetLift := σV', jetLift_spec := hσs', dim := d, etaleCoordinates := fun i => ι (τ i), etaleCoordinates_etale := hτe'
      groupoidIdeal := _, f₀ := 1, f₀_ne := hf0, sE_smooth := hsE, tE_smooth := htE, gpd := hgpd, hasTheta := hth
      thComm := htc, exists_groupoid_point := hEII, f := 1, L := L, N := N, n₀ := n₀, ρ := ρ, quotientIdealI := IB, quotientIdealA := aB, κ := κ
      coefficientMap := c1, quotient := hquot, fittingExponent := h, innerBound := M, M := M, innerBound_le := le_rfl, m_eq := hm, m_le_q := hmq
      perfectField := inferInstance, p := p, p_prime := inferInstance, charP := inferInstance, e := e, q_eq := rfl
      finiteType := inferInstance, isReduced := inferInstance
      ideal_isPrime := hP', smooth_quotient := hsmS, liftedCoordinates := fun i => algebraMap B B' (t i), liftedCoordinates_etale := hte', etaleCoordinates_eq := hτt'
      isUnit_jetLift_f := by rw [map_one]; exact isUnit_one
      relativeDim := 0, h₃ := h₃, tubeLevel := 4 * M + 2 * h + 2, consts := ⟨hM, le_rfl, by omega⟩, tubeLevel_bound := by omega
      quotientStable := hstab }
  letI : Algebra A B' := ((algebraMap B B').comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k A B' := IsScalarTower.of_algebraMap_eq (fun c => by
    show _ = algebraMap B B' (algebraMap A B (algebraMap k A c))
    rw [← IsScalarTower.algebraMap_apply k A B, ← IsScalarTower.algebraMap_apply k B B'])
  obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj g' (σV f)
  have hassoc : Associated (σV f) (algebraMap A B z) :=
    ⟨((IsLocalization.Away.algebraMap_isUnit g').pow n).unit, by rw [IsUnit.unit_spec]; exact hz⟩
  haveI hAw : IsLocalization.Away (g' * z) B' :=
    IsLocalization.Away.mul_of_associated (S := B) g' z (σV f) hassoc.symm
  haveI : Algebra.Smooth A B' := Algebra.Smooth.of_isLocalization_Away (g' * z)
  haveI : Algebra.FormallyUnramified A B' := Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (g' * z))
  have hbc₂ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData (φ'.comp φ) Q QB' := (hBB A K B KB φ Q QB hbc).2.2.2.2 B' KB' φ' QB' hbc'
  have hwi : ∀ i, φ' (w i) * (φ'.comp φ) (ed (piece i)) = φ' (w i) := fun i => by
    show φ' (w i) * φ' (φ (ed (piece i))) = _
    rw [← map_mul, hwp i]
  have hT6 : Nonempty S.TubeCover := hSE5 k B' KB' QB' (p ^ e) m S hCD
    (fun i j => if piece i = piece j then piece i else 0) (by
      intro i j a' b' _ _ h₁ h₂
      refine ⟨hBC k A K B' KB' (Submonoid.powers (g' * z)) Q hFG h h₃ hCC s ed hP (φ'.comp φ) QB' hbc₂
        (piece i) (hpc i) (piece j) (hpc j) a' b' _ _ h₁ h₂ (hwi i) (hwi j), ?_⟩
      show (if piece i = piece j then piece i else 0) ≤ J.rank + d
      split_ifs with hij
      · have hD := hpc i
        exact hPDL k B' KB' QB' (p ^ e) m d (fun i => algebraMap B B' (t i)) hP'.ne_top hFG' hCD hPC hte' hm1 κ''
          (J.map (ι : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e))) (fun i => φ' (w i)) hjet' hpres'
          ((φ'.comp φ) (ed (piece i))) (piece i) ((hBB A K B' KB' _ Q QB' hbc₂).1 _ _ (hP.1 _ hD).1)
          ((hP.1 _ hD).2.map (φ'.comp φ)) ⟨i, hwi i⟩
          (hDC k A K B' KB' 0 inferInstance Module.finrank_zero_of_subsingleton (φ'.comp φ) Q QB' hbc₂ (piece i)
            (ed (piece i)) (hP.1 _ hD).1 (hP.1 _ hD).2 (hP.2.2.2 _ hD))
      · exact Nat.zero_le _)
  exact hT6.elim fun T6 => ⟨p ^ e, m, hdom', S, T6, fun i => i, rfl, fun _ => rfl⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.local_setup_package_exists_of_jet_package (hFin : _root_.Desingularization.FunctorialResolution.GoodSetups.JetPackageAfterLocalization.{u}) (hSE3 : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsExistAfterBaseChange.{u}) (hSE4 : _root_.Desingularization.FunctorialResolution.JetGroupoidDataAfterLocalization.{u}) (hSE5a : _root_.Desingularization.FunctorialResolution.GoodSetups.ChartConstantBoundsExist.{u})
    (hN1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesAlgebraEventuallyPresented.{u}) (hσ : _root_.Desingularization.FunctorialResolution.FrobeniusSectionLiftsResidue.{u}) (hSqS : _root_.Desingularization.FunctorialResolution.SetupOverBase.FrobeniusImageSmooth.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.LocalSetupPackageExists.{u} := by
  intro k _ _ p _ _ A K _ _ _ _ _ _ Q hpr hFG hMfg hsm ρ hρ d t ht s ed hP ι N hN hNe
  obtain ⟨h, h₃, hCC⟩ := hSE5a k A K Q hFG hsm
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨n₀, hn₀⟩ := hN1 A K Q hFG
  let M := 3 * h + h₃ + 2
  let m := 2 * M
  have hm1 : 1 ≤ m := by omega
  have hme : m ≤ p ^ m := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨g', hg', hB⟩ := hSE3 k p A K Q hpr hMfg ρ hρ d t ht N hN m m hm1 hme n₀ (hn₀ _ le_rfl)
  refine ⟨g', hg', ?_⟩
  intro B KB _ _ _ _ _ _ _ φ QB hbc
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (S := A) inferInstance (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g') _)
  obtain ⟨J, κ', w, wt, σV, τ, -, hJF, hw⟩ := hB B KB φ QB hbc
  have hpB : QB.baseIdeal.IsPrime := by rw [hbc.2.1]; exact (_root_.Desingularization.FunctorialResolution.SetupOverBase.map_isPrime_and_comap_eq_of_away (B := B) g' Q.baseIdeal hpr hg').1
  haveI := hpB
  obtain ⟨hSqft, hSqsm⟩ := hSqS k p B QB.baseIdeal hpB (_root_.Desingularization.FunctorialResolution.GoodSetups.smooth_of_etale_coordinates _ hJF.2.2.2.2.2.1) m
  obtain ⟨f, hf0, hf⟩ := hSE4 k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ m)) J
  have hσf : σV f ∉ QB.baseIdeal := (hσ k B QB.baseIdeal (p ^ m) m (by omega) κ' σV hJF.2.2.1 hJF.2.2.2.1 f).2 hf0
  choose pc hpc hpce using hNe
  choose x hxN hxw using hw
  refine ⟨σV f, hσf, ?_⟩
  intro B' KB' _ _ _ _ _ _ _ _ _ _ φ' QB' hbc' hCD hPC hLoc
  obtain ⟨q', m', dom, S, T6, wt', hI, hS⟩ := hFin k p A K Q hFG h h₃ hCC s ed hP B KB g' φ QB hbc hpB M m m le_rfl rfl
    hme J κ' w σV d τ (fun i => algebraMap A B (t i)) hJF (fun i => pc (wt i)) (fun i => hpc _)
    (fun i => by rw [hxw i, ← map_mul, hpce _ _ (hxN i)]) f hσf hf B' KB' φ' QB' hbc' hCD hPC hLoc
  exact ⟨q', m', dom, S, T6, fun i => wt (wt' i), hI, fun i => ⟨x (wt' i), hxN _, by rw [hS i, hxw]⟩⟩

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.exists_nonZeroDivisor_mem_map_of_flat {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] {I : Ideal A}
    (h : ∃ x ∈ I, x ∈ nonZeroDivisors A) : ∃ x ∈ I.map (algebraMap A B), x ∈ nonZeroDivisors B :=
  h.elim fun _ hx => ⟨_, Ideal.mem_map_of_mem _ hx.1, _root_.Desingularization.FunctorialResolution.SetupOverBase.algebraMap_mem_nonZeroDivisors_of_flat hx.2⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.smooth_neighborhood_with_package_of_facts (hLoc : _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialFractionsCompatible.{u}) (hSt : _root_.Desingularization.FunctorialResolution.GoodSetups.LocalSetupPackageExists.{u}) (hNb : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothNeighborhoodWithSection.{u}) (hSE2 : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataExists.{u})
    (hBC : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataBaseChange.{u}) (hSp : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataSplitsByWeight.{u}) (hDF : _root_.Desingularization.FunctorialResolution.GoodSetups.DomainHasSinglePiece.{u}) (hDC : _root_.Desingularization.FunctorialResolution.GoodSetups.RelativeDimensionAddsUnderSmoothBaseChange.{u})
    (hPR : _root_.Desingularization.FunctorialResolution.GoodSetups.PieceChartsSmoothOfRelativeDimension.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothNeighborhoodWithPackage.{u} := by
  intro k _ _ p _ _ A _ _ _ _ r 𝔞 𝔟 IS I _ 𝔡 d hreg hb
  obtain ⟨-, hev, hgo, -, -, -, -, hz𝔞, hz𝔟, hzIS, -⟩ := hb
  have move : ∀ (C : Type u) [CommRing C] [Algebra A C] [Algebra k C] [IsScalarTower k A C] [Algebra.Etale A C]
      [Nontrivial C] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (QC : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField C r)) (φ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField C r) (D : ℕ), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QC →
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k Q {D} (fun _ => 1) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k QC {D} (fun _ => 1) ∧ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k QC D := by
    intro C _ _ _ _ _ _ Q QC φ D hbc hP
    haveI : Subsingleton (KaehlerDifferential A C) := Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
    have h1 := hDC k A _ C _ 0 inferInstance Module.finrank_zero_of_subsingleton φ Q QC hbc D 1 Q.one_mem_piece
      IsIdempotentElem.one (hP.2.2.2 D (Finset.mem_singleton_self D))
    rw [map_one] at h1
    refine ⟨⟨fun _ _ => ⟨QC.one_mem_piece, IsIdempotentElem.one⟩, fun a ha b hb hab => ?_, by simp, fun a ha => ?_⟩,
      fun n n' m₁ m₂ h₁ h₂ => hPR k C _ QC D 1 QC.one_mem_piece IsIdempotentElem.one h1 h₁ h₂ (mul_one _)⟩
    · exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab
    · rw [Finset.mem_singleton.1 ha]; exact h1
  obtain ⟨Q, hQ, -, -, -, hsm, -⟩ := hSE2 k A 𝔞 𝔟 IS 𝔡 d
  obtain ⟨D, -, hPD⟩ := hDF k A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) Q (hsm hev hgo)
  obtain ⟨A', _, _, _, _, het, hft', hred', hp', hc', hdom', ρ, d', t, hρ, ht⟩ := hNb k A IS
  haveI := hdom' hreg
  obtain ⟨Q', hQ', hFG', hM', -, -, -⟩ := hSE2 k A' (𝔞.map (algebraMap A A')) (𝔟.map (algebraMap A A'))
    (IS.map (algebraMap A A')) (fun E => (𝔡 E).map (algebraMap A A')) d
  obtain ⟨φ₁, -, -, hφ₁⟩ := hBC k A A' r
  obtain ⟨hP', hR'⟩ := move A' Q Q' φ₁ D (hφ₁ _ _ _ _ _ Q Q' hQ hQ') hPD
  have hIS' : Q'.baseIdeal = IS.map (algebraMap A A') := hQ'.1
  obtain ⟨ρ', hρ', ht'⟩ : ∃ ρ' : A' ⧸ Q'.baseIdeal →ₐ[k] A', (∀ x, Ideal.Quotient.mk _ (ρ' x) = x) ∧
      (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q'.baseIdeal (t i)) :
        MvPolynomial (Fin d') k →ₐ[k] A' ⧸ Q'.baseIdeal).toRingHom.Etale := by
    rw [hIS']; exact ⟨ρ, hρ, ht⟩
  obtain ⟨g', hg', hB⟩ := hSt k p A' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A' r) Q' (hIS' ▸ hp') hFG' hM' (fun n n' m₁ m₂ h₁ h₂ => (hR' n n' m₁ m₂ h₁ h₂).1)
    ρ' hρ' d' t ht' {D} (fun _ => 1) hP'
    (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A' r) (hSp k A' _ _ _ _ d Q' hQ').1 (fun _ => ⟨D, Finset.mem_singleton_self D, fun x _ => mul_one x⟩)
  rw [hIS'] at hg'
  let B := Localization.Away g'
  haveI : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (S := A') inferInstance (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g') _)
  haveI : IsDomain B := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (fun h0 => hg' (h0 ▸ Ideal.zero_mem _)))
  haveI : Algebra.Etale A' B := Algebra.Etale.of_isLocalizationAway g'
  haveI : Algebra.Etale A B := Algebra.Etale.comp A A' B
  have hmapB : ∀ J : Ideal A, (J.map (algebraMap A A')).map (algebraMap A' B) = J.map (algebraMap A B) := by
    intro J; rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨QB, hQB, -⟩ := hSE2 k B (𝔞.map (algebraMap A B)) (𝔟.map (algebraMap A B))
    (IS.map (algebraMap A B)) (fun E => (𝔡 E).map (algebraMap A B)) d
  obtain ⟨φ₂, -, hw₂, hφ₂⟩ := hBC k A' B r
  obtain ⟨h, hh, hB'⟩ := hB B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) φ₂ QB (hφ₂ _ _ _ _ _ Q' QB hQ' (by simpa only [hmapB] using hQB))
  obtain ⟨hpB, hcB⟩ := _root_.Desingularization.FunctorialResolution.SetupOverBase.map_isPrime_and_comap_eq_of_away (B := B) g' (IS.map (algebraMap A A')) hp' hg'
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h,
    RingHom.smooth_algebraMap.mpr inferInstance, by rw [← hmapB]; exact hpB, ?_, by rw [← hQB.1]; exact hh, ?_⟩
  · rw [← hmapB, IsScalarTower.algebraMap_eq A A' B, ← Ideal.comap_comap, hcB, hc']
  intro B' _ _ _ _ _ _ _
  letI : Algebra A B' := ((algebraMap B B').comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k A B' := IsScalarTower.of_algebraMap_eq (fun c => by
    show _ = algebraMap B B' (algebraMap A B (algebraMap k A c))
    rw [← IsScalarTower.algebraMap_apply k A B, ← IsScalarTower.algebraMap_apply k B B'])
  haveI : Algebra.Etale B B' := Algebra.Etale.of_isLocalizationAway h
  haveI : Algebra.Etale A B' := Algebra.Etale.comp A B B'
  have hpB' := (_root_.Desingularization.FunctorialResolution.SetupOverBase.map_isPrime_and_comap_eq_of_away (B := B') h QB.baseIdeal (by rw [hQB.1, ← hmapB]; exact hpB) hh).1
  haveI : Nontrivial B' :=
    ⟨⟨0, 1, fun h0 => hpB'.ne_top ((Ideal.eq_top_iff_one _).2 (by rw [← h0]; exact Ideal.zero_mem _))⟩⟩
  have hmapB' : ∀ J : Ideal A, (J.map (algebraMap A B)).map (algebraMap B B') = J.map (algebraMap A B') := by
    intro J; rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨QB', hQB', -, -, hCD, -, hPC⟩ := hSE2 k B' (𝔞.map (algebraMap A B')) (𝔟.map (algebraMap A B'))
    (IS.map (algebraMap A B')) (fun E => (𝔡 E).map (algebraMap A B')) d
  obtain ⟨φ₃, -, hw₃, hφ₃⟩ := hBC k B B' r
  obtain ⟨φ₄, -, -, hφ₄⟩ := hBC k A B' r
  haveI : IsReduced (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r) := isReduced_localizationPreserves (nonZeroDivisors (MvPolynomial (Fin r) B')) _ inferInstance
  obtain ⟨q, m, dom, S, T6, wt, hI, hS⟩ := hB' B' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r) φ₃ QB' (hφ₃ _ _ _ _ _ QB QB' hQB (by simpa only [hmapB'] using hQB'))
    hCD (hPC (_root_.Desingularization.FunctorialResolution.GoodSetups.exists_nonZeroDivisor_mem_map_of_flat hz𝔞) (_root_.Desingularization.FunctorialResolution.GoodSetups.exists_nonZeroDivisor_mem_map_of_flat hz𝔟) (_root_.Desingularization.FunctorialResolution.GoodSetups.exists_nonZeroDivisor_mem_map_of_flat hzIS)) (hLoc B' r)
  refine ⟨QB', D, hQB', (move B' Q QB' φ₄ D (hφ₄ _ _ _ _ _ Q QB' hQ hQB') hPD).2, q, m, dom, S, T6, wt, hI, fun i => ?_⟩
  obtain ⟨x, hx, hxe⟩ := hS i
  rw [hxe]; exact hw₃ _ _ (hw₂ _ _ hx)

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.finiteType_global_sections {k : Type u} [Field k] {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) :
    Algebra.FiniteType k Γ(W.variety.X, ⊤) := by
  have h1 : LocallyOfFiniteType W.variety.s := W.variety.lft
  have h2 : W.variety.s.appTop.hom.FiniteType := HasRingHomProperty.iff_of_isAffine.mp h1
  have h3 : (algebraMap k Γ(W.variety.X, ⊤)).FiniteType :=
    h2.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  exact RingHom.finiteType_algebraMap.mp h3

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.isRegularLocalRing_localization_primeAtPoint {k : Type u} [Field k] {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X)
    (P : Ideal Γ(W.variety.X, ⊤)) [P.IsPrime] (hP : P = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  subst hP
  have hreg : IsRegularLocalRing (W.variety.X.presheaf.stalk w) := (W.admissible.2.1 w).fst
  letI : Algebra Γ(W.variety.X, ⊤) (W.variety.X.presheaf.stalk w) :=
    TopCat.Presheaf.algebra_section_stalk W.variety.X.presheaf (⟨w, trivial⟩ : (⊤ : W.variety.X.Opens))
  haveI : IsLocalization.AtPrime (W.variety.X.presheaf.stalk w) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal :=
    (isAffineOpen_top W.variety.X).isLocalization_stalk ⟨w, trivial⟩
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal.primeCompl
    (W.variety.X.presheaf.stalk w) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal)).toRingEquiv

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.good_setup_exists_over_good_base_of_ring_stage (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothNeighborhoodWithPackage.{u}) (hG : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothBaseChangeRealizedGeometrically.{u}) (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodBasePullsBack.{u}) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetupExistsOverGoodBase.{u} := by
  intro k _ _ p _ _ s j R W hW _ w 𝔞 𝔟 r cidx d 𝔡 hb
  haveI := _root_.Desingularization.FunctorialResolution.GoodSetups.finiteType_global_sections W hW
  haveI hISp : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).IsPrime := by rw [hb.2.1]; exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).isPrime
  obtain ⟨B, _, _, _, _, _, _, h, hsm, hpr, hco, hh, hpkg⟩ :=
    hR k p Γ(W.variety.X, ⊤) 𝔞 𝔟 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) _ 𝔡 d (_root_.Desingularization.FunctorialResolution.GoodSetups.isRegularLocalRing_localization_primeAtPoint W hW w _ hb.2.1) hb.2.2.2.2.1
  let C0 := Localization.Away h
  haveI : Algebra.FiniteType k C0 :=
    Algebra.FiniteType.trans (S := B) inferInstance (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers h) _)
  haveI : IsDomain C0 := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (fun h0 => hh (h0 ▸ Ideal.zero_mem _)))
  let f : Γ(W.variety.X, ⊤) →ₐ[k] C0 := IsScalarTower.toAlgHom k Γ(W.variety.X, ⊤) C0
  have hf : (f : Γ(W.variety.X, ⊤) →+* C0) = (algebraMap B C0).comp (algebraMap Γ(W.variety.X, ⊤) B) :=
    IsScalarTower.algebraMap_eq _ _ _
  have hfm : ∀ J : Ideal Γ(W.variety.X, ⊤), J.map f = (J.map (algebraMap _ B)).map (algebraMap B C0) := fun J => by
    rw [Ideal.map_map, ← hf]; rfl
  obtain ⟨hp0, hc0⟩ := _root_.Desingularization.FunctorialResolution.SetupOverBase.map_isPrime_and_comap_eq_of_away (B := C0) h _ hpr hh
  obtain ⟨W', hW', b, w', e, hbw, hbe, hgen', hIS', hISm⟩ := hG k p s j R W hW w hb.1 hb.2.1 C0 f
    (by rw [hf]; exact hsm.comp (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_isLocalization_Away h)))
    (by rw [hfm]; exact hp0)
    (by
      rw [hfm]
      show Ideal.comap (f : Γ(W.variety.X, ⊤) →+* C0) _ = _
      rw [hf, ← Ideal.comap_comap, hc0, hco])
  letI : Algebra B Γ(W'.variety.X, ⊤) := ((e : C0 →+* Γ(W'.variety.X, ⊤)).comp (algebraMap B C0)).toAlgebra
  haveI : IsScalarTower k B Γ(W'.variety.X, ⊤) := IsScalarTower.of_algebraMap_eq (fun c => by
    show _ = e (algebraMap B C0 (algebraMap k B c))
    rw [← IsScalarTower.algebraMap_apply k B C0, AlgEquiv.commutes])
  let eA : C0 ≃ₐ[B] Γ(W'.variety.X, ⊤) := { e.toRingEquiv with commutes' := fun _ => rfl }
  haveI : IsLocalization.Away h Γ(W'.variety.X, ⊤) := IsLocalization.isLocalization_of_algEquiv (Submonoid.powers h) eA
  haveI := _root_.Desingularization.FunctorialResolution.GoodSetups.finiteType_global_sections W' hW'
  haveI hdom : IsDomain Γ(W'.variety.X, ⊤) := e.symm.toMulEquiv.isDomain C0
  have happ : b.morphism.appTop.hom = (algebraMap B Γ(W'.variety.X, ⊤)).comp (algebraMap Γ(W.variety.X, ⊤) B) := by
    ext x
    rw [hbe]
    exact congrArg e (RingHom.congr_fun hf x)
  have hpk := hpkg Γ(W'.variety.X, ⊤)
  rw [← happ] at hpk
  obtain ⟨Q, D, hQ, hD, hpkg'⟩ := hpk
  exact ⟨W', b, w', hbw, ⟨⟨hW', hdom, _, _, r, cidx, d, _, hP k p s j R W W' hW hW' b w w' 𝔞 𝔟 cidx d 𝔡 hb hgen' hIS',
    Q, by rw [hISm]; exact hQ, D, hD, hpkg'⟩⟩⟩

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.good_setup_exists_near_general_point_of_base (h1 : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodBaseExistsNearGeneralPoint.{u}) (h2 : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetupExistsOverGoodBase.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetupExistsNearGeneralPoint.{u} := by
  intro k _ _ p _ _ s j R V ξ hξ
  obtain ⟨W, hW, _, a, w, haw, 𝔞, 𝔟, r, cidx, d, 𝔡, hb⟩ := h1 k p s j R V ξ hξ
  obtain ⟨W', b, w', hbw, hG⟩ := h2 k p s j R W hW w 𝔞 𝔟 cidx d 𝔡 hb
  refine ⟨W', ⟨b.morphism ≫ a.morphism, ?_, ?_, fun n => ?_, ?_⟩, w', ?_, hG⟩
  · have := a.smooth; have := b.smooth; infer_instance
  · rw [Category.assoc, a.comp_structureMorphism, b.comp_structureMorphism]
  · rw [b.boundary_eq_preimage, a.boundary_eq_preimage, Scheme.Hom.comp_base]; rfl
  · rw [b.ideal_eq_comap, a.ideal_eq_comap, Scheme.IdealSheafData.comap_comp]
  · show (b.morphism ≫ a.morphism) w' = ξ
    rw [Scheme.Hom.comp_apply, hbw, haw]

end

end

end Desingularization.FunctorialResolution.GoodSetups.LocalPackages
