import Desingularization.FunctorialResolution.SetupOverBase.BaseChangeConditions
import Desingularization.FunctorialResolution.JetGroupoidData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

lemma algebraMap_mem_nonZeroDivisors_of_flat {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] {x : A}
    (hx : x ∈ nonZeroDivisors A) : algebraMap A B x ∈ nonZeroDivisors B := by
  have hreg : IsSMulRegular B x := Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  refine mem_nonZeroDivisors_iff.mpr ⟨fun z hz => hreg ?_, fun z hz => hreg ?_⟩
  · show x • z = x • (0 : B)
    rw [smul_zero, Algebra.smul_def]
    exact hz
  · show x • z = x • (0 : B)
    rw [smul_zero, Algebra.smul_def, mul_comm]
    exact hz

private lemma hasReesTubeSetup_of_map_eq {k : Type u} [Field k] {A₀ A₂ B' : Type u} [CommRing A₀]
    [CommRing A₂] [CommRing B'] [Algebra k B'] {φ₀ : A₀ →+* B'} {φ₂ : A₂ →+* B'} {𝔞₀ IS₀ : Ideal A₀}
    {𝔞₂ IS₂ : Ideal A₂} (h𝔞 : 𝔞₀.map φ₀ = 𝔞₂.map φ₂) (hIS : IS₀.map φ₀ = IS₂.map φ₂)
    (h : HasReesTubeSetup k B' φ₀ 𝔞₀ IS₀) : HasReesTubeSetup k B' φ₂ 𝔞₂ IS₂ := by
  unfold HasReesTubeSetup at h ⊢
  rw [← h𝔞, ← hIS]
  exact h

theorem reesTubeSetupNearPrime_of_ingredients (hFin : ReesTubeSetupFromJetData.{u}) (hSE2 : Desingularization.FunctorialResolution.ProofSteps.ReesChartsExist.{u}) (hSE3 : Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist.{u})
    (hSE4 : Desingularization.FunctorialResolution.JetGroupoidDataAfterLocalization.{u}) (hSE5a : Desingularization.FunctorialResolution.ProofSteps.UniformFittingBounds.{u}) (hDD : RelativeDimensionDecomposition.{u}) (hDC : RelativeDimensionCanonical.{u})
    (hN1 : ReesAlgebraEventuallyPresented.{u}) (hσ : Desingularization.FunctorialResolution.FrobeniusSectionLiftsResidue.{u}) (hNblS : NormalizedBlowupSmoothOffBaseChange.{u}) (hQS : QuotientSmoothOfSmoothMap.{u})
    (hShr : SmoothNeighborhoodOfPrime.{u}) (hSqS : FrobeniusImageSmooth.{u}) (hRZ : RelDimOverZeroLocalization.{u}) (hRM : ReesDataMapsGraded.{u})
    (hFM : FlatInducesFractionRingMap.{u}) : ReesTubeSetupNearPrime.{u} := by
  unfold ReesTubeSetupNearPrime
  intro k _ _ p _ _ A _ _ _ _ 𝔞 IS hISp hNbl h𝔞nz hISnz
  obtain ⟨s𝔞, hs𝔞, hs𝔞nz⟩ := h𝔞nz
  obtain ⟨sIS, hsIS, hsISnz⟩ := hISnz
  obtain ⟨g, hgIS, d, t, hloc⟩ := hShr k A IS hISp
  obtain ⟨hSm₁, hEt₁⟩ := hloc (Localization.Away g)
  have hdisj₁ : Disjoint (↑(Submonoid.powers g) : Set A) ↑IS :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hgIS
  have hIS₁p : (Ideal.map (algebraMap A (Localization.Away g)) IS).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g) IS hISp hdisj₁
  have hIS₁c : Ideal.comap (algebraMap A (Localization.Away g)) (Ideal.map (algebraMap A (Localization.Away g)) IS) = IS :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) (Localization.Away g) hISp hdisj₁
  have hsm₁ : (algebraMap A (Localization.Away g)).Smooth := RingHom.Smooth.holdsForLocalizationAway (Localization.Away g) g
  have hNbl₁ := hNblS k A (Localization.Away g) hsm₁ 𝔞 IS hNbl
  obtain ⟨Q₁, hQ₁, hFG₁, -, -, -⟩ := hSE2 k (Localization.Away g) (Ideal.map (algebraMap A (Localization.Away g)) 𝔞) (Ideal.map (algebraMap A (Localization.Away g)) IS) 1 1 le_rfl le_rfl
  obtain ⟨s, ed, hed1, hed2, hed3, hed4⟩ :=
    hDD k (Localization.Away g) (FractionRing (Localization.Away g)) (Ideal.map (algebraMap A (Localization.Away g)) 𝔞) (Ideal.map (algebraMap A (Localization.Away g)) IS) 1 1 le_rfl le_rfl hNbl₁ Q₁ hQ₁
  obtain ⟨A', iA'1, iA'2, iA'3, iA'4, hEtA, hIS'p, hIS'c, iA'5, iA'6, r, hr, H⟩ :=
    hSE3 k p (Localization.Away g) ((Ideal.map (algebraMap A (Localization.Away g)) 𝔞) ^ 1 * (Ideal.map (algebraMap A (Localization.Away g)) IS) ^ 1) (Ideal.map (algebraMap A (Localization.Away g)) IS) Q₁ hQ₁ hFG₁ hIS₁p hSm₁ d
      (fun i => algebraMap A (Localization.Away g) (t i)) hEt₁ s ed hed1 hed2 hed3
  haveI : Nontrivial A' := by
    refine ⟨⟨0, 1, fun h => hIS'p.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩⟩
    rw [← h]
    exact Ideal.zero_mem _
  haveI : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing k A'
  have hsmE : (algebraMap (Localization.Away g) A').Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  have hNbl' := hNblS k (Localization.Away g) A' hsmE (Ideal.map (algebraMap A (Localization.Away g)) 𝔞) (Ideal.map (algebraMap A (Localization.Away g)) IS) hNbl₁
  obtain ⟨Q', hQ', hFG', -, -, hch'⟩ := hSE2 k A' (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) 𝔞)) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS)) 1 1 le_rfl le_rfl
  obtain ⟨hh, hh₃, hCB⟩ := hSE5a k A' (FractionRing A') Q' hFG' (hch' hNbl')
  obtain ⟨n₀, hn₀⟩ := hN1 A' (FractionRing A') Q' hFG'
  have hQ'c : IsReesData Q' (Ideal.map (algebraMap (Localization.Away g) A') ((Ideal.map (algebraMap A (Localization.Away g)) 𝔞) ^ 1 * (Ideal.map (algebraMap A (Localization.Away g)) IS) ^ 1)) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS)) := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]
    exact hQ'
  obtain ⟨M, hM⟩ : ∃ M, 3 * hh + hh₃ + 2 ≤ M := ⟨_, le_rfl⟩
  have hm1 : 1 ≤ 2 * M := by omega
  have hme : 2 * M ≤ p ^ (2 * M) := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨g', hg', HB⟩ := H (2 * M) (2 * M) hm1 hme Q' hQ'c (max n₀ 1) (hn₀ _ (le_max_left _ _))
  haveI := hIS'p
  have hdisj' : Disjoint (↑(Submonoid.powers g') : Set A') ↑(Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS)) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime g').mpr hg'
  have hISBp : (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g') (Localization.Away g') (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS)) hIS'p hdisj'
  have hISBc : Ideal.comap (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS))) = (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS)) :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g') (Localization.Away g') hIS'p hdisj'
  obtain ⟨QB, hQB, hFGB, -, -, -⟩ := hSE2 k (Localization.Away g') (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) 𝔞))) (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS))) 1 1 le_rfl le_rfl
  have hQBc : IsReesData QB (Ideal.map ((algebraMap A' (Localization.Away g')).comp (algebraMap (Localization.Away g) A')) ((Ideal.map (algebraMap A (Localization.Away g)) 𝔞) ^ 1 * (Ideal.map (algebraMap A (Localization.Away g)) IS) ^ 1))
      (Ideal.map ((algebraMap A' (Localization.Away g')).comp (algebraMap (Localization.Away g) A')) (Ideal.map (algebraMap A (Localization.Away g)) IS)) := by
    rw [← Ideal.map_map, ← Ideal.map_map]
    simp only [Ideal.map_mul, Ideal.map_pow]
    exact hQB
  obtain ⟨hdom, J, κ', w, piece, σV, τ, φK, hφK, hJB, hPres, hdeg, hFGB', -, hκ, hσV, hEtJ, hEtB, hτ,
    hpiece, hw⟩ := HB (Localization.Away g') QB hQBc
  have hbase : QB.baseIdeal = (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS))) := hQB.1
  haveI : IsScalarTower k (Localization.Away g) (Localization.Away g') := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq k A' (Localization.Away g'), IsScalarTower.algebraMap_eq k (Localization.Away g) A',
      IsScalarTower.algebraMap_eq (Localization.Away g) A' (Localization.Away g'), RingHom.comp_assoc])
  have hsmB : (algebraMap (Localization.Away g) (Localization.Away g')).Smooth := by
    rw [IsScalarTower.algebraMap_eq (Localization.Away g) A' (Localization.Away g')]
    exact hsmE.comp (RingHom.Smooth.holdsForLocalizationAway (Localization.Away g') g')
  have hISBeq : Ideal.map (algebraMap (Localization.Away g) (Localization.Away g')) (Ideal.map (algebraMap A (Localization.Away g)) IS) = (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS))) := by
    rw [IsScalarTower.algebraMap_eq (Localization.Away g) A' (Localization.Away g'), ← Ideal.map_map]
  have h𝔞Beq : Ideal.map (algebraMap (Localization.Away g) (Localization.Away g')) (Ideal.map (algebraMap A (Localization.Away g)) 𝔞) = (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) 𝔞))) := by
    rw [IsScalarTower.algebraMap_eq (Localization.Away g) A' (Localization.Away g'), ← Ideal.map_map]
  have hbsm : Algebra.Smooth k ((Localization.Away g') ⧸ QB.baseIdeal) := by
    rw [hbase, ← hISBeq]
    exact hQS k (Localization.Away g) (Localization.Away g') hsmB (Ideal.map (algebraMap A (Localization.Away g)) IS) hSm₁
  have hnz : ∀ x ∈ nonZeroDivisors A,
      algebraMap A' (Localization.Away g') (algebraMap (Localization.Away g) A' (algebraMap A (Localization.Away g) x)) ∈ nonZeroDivisors (Localization.Away g') :=
    fun x hx => algebraMap_mem_nonZeroDivisors_of_flat
      (algebraMap_mem_nonZeroDivisors_of_flat (algebraMap_mem_nonZeroDivisors_of_flat hx))
  have hnz1 : ∃ x ∈ (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) 𝔞))), x ∈ nonZeroDivisors (Localization.Away g') :=
    ⟨_, Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hs𝔞)), hnz _ hs𝔞nz⟩
  have hnz2 : ∃ x ∈ QB.baseIdeal, x ∈ nonZeroDivisors (Localization.Away g') := by
    rw [hbase]
    exact ⟨_, Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hsIS)), hnz _ hsISnz⟩
  obtain ⟨φ, hφ⟩ := hFM (Localization.Away g) A'
  obtain ⟨φB, hφB⟩ := hFM A' (Localization.Away g')
  have hcomp : φB.comp φ = φK := IsLocalization.ringHom_ext (nonZeroDivisors (Localization.Away g)) (by
    rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, hφB, RingHom.comp_assoc, hφK])
  have hs1 : ∀ D ∈ s, φ (ed D) ∈ Q'.piece 0 ∧ IsIdempotentElem (φ (ed D)) := fun D hD =>
    ⟨hRM (Localization.Away g) A' ((Ideal.map (algebraMap A (Localization.Away g)) 𝔞) ^ 1 * (Ideal.map (algebraMap A (Localization.Away g)) IS) ^ 1) (Ideal.map (algebraMap A (Localization.Away g)) IS) Q₁ Q' hQ₁ hQ'c φ hφ 0 (ed D) (hed1 D hD).1,
      (hed1 D hD).2.map φ⟩
  have hs2 : ∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → φ (ed D) * φ (ed D') = 0 := fun D hD D' hD' hne => by
    rw [← map_mul, hed2 D hD D' hD' hne, map_zero]
  have hs3 : ∑ D ∈ s, φ (ed D) = 1 := by rw [← map_sum, hed3, map_one]
  have hs4 : ∀ D ∈ s, ∀ (Qe : BigradedData A' (Localization.Away (φ (ed D)))),
      IsRestriction Q' (φ (ed D)) Qe → HasRelativeDimension k Qe D := by
    intro D hD
    by_cases h0 : φ (ed D) = 0
    · rw [h0]
      intro Qe _
      exact hRZ k A' (FractionRing A') Qe D
    · haveI : Subsingleton Ω[A'⁄(Localization.Away g)] := Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
      exact hDC k (Localization.Away g) (FractionRing (Localization.Away g)) A' (FractionRing A') 0 inferInstance
        Module.finrank_zero_of_subsingleton φ hφ (Ideal.map (algebraMap A (Localization.Away g)) 𝔞) (Ideal.map (algebraMap A (Localization.Away g)) IS) 1 1 le_rfl le_rfl hNbl₁ Q₁ Q' hQ₁ hQ' D (ed D)
        (hed1 D hD).1 (hed1 D hD).2 (hed4 D hD) h0
  have hw' : ∀ i, w i * φB (φ (ed (piece i))) = w i := fun i => by
    rw [show φB (φ (ed (piece i))) = φK (ed (piece i)) from RingHom.congr_fun hcomp _]
    exact hw i
  have hbp : QB.baseIdeal.IsPrime := by rw [hbase]; exact hISBp
  obtain ⟨hFTR, hSmR⟩ := hSqS k p (Localization.Away g') QB.baseIdeal hbp hbsm (2 * M)
  obtain ⟨f, hf0, hfR⟩ := hSE4 k _ J
  have hfσ : σV f ∉ QB.baseIdeal :=
    (hσ k (Localization.Away g') QB.baseIdeal (p ^ (2 * M)) (2 * M) (by omega) κ' σV hκ hσV f).2 hf0
  have hfin := hFin k p A' (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) 𝔞)) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS)) Q' hQ' hFG' hh hh₃ hCB s (fun D => φ (ed D)) hs1 hs2 hs3 hs4
    (Localization.Away g') g' QB hQB hbp hbsm hnz1 hnz2 φB hφB M (2 * M) (2 * M) hM rfl hme hdom J κ' w piece σV d τ
    (fun i => ((algebraMap A' (Localization.Away g')).comp (algebraMap (Localization.Away g) A')) (algebraMap A (Localization.Away g) (t i))) hJB hPres
    (by rw [hdeg]; exact le_max_right _ _) hFGB' hκ hσV hEtJ hEtB hτ hpiece hw' f hfσ hfR
  letI algAB : Algebra A (Localization.Away g') := ((algebraMap (Localization.Away g) (Localization.Away g')).comp (algebraMap A (Localization.Away g))).toAlgebra
  have htow : IsScalarTower k A (Localization.Away g') := IsScalarTower.of_algebraMap_eq' (by
    show algebraMap k (Localization.Away g') = ((algebraMap (Localization.Away g) (Localization.Away g')).comp (algebraMap A (Localization.Away g))).comp (algebraMap k A)
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq k A (Localization.Away g), ← IsScalarTower.algebraMap_eq k (Localization.Away g) (Localization.Away g')])
  have hISeq : Ideal.map (algebraMap A (Localization.Away g')) IS = (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS))) := by
    show Ideal.map ((algebraMap (Localization.Away g) (Localization.Away g')).comp (algebraMap A (Localization.Away g))) IS = _
    rw [← Ideal.map_map, hISBeq]
  have h𝔞eq : Ideal.map (algebraMap A (Localization.Away g')) 𝔞 = (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) 𝔞))) := by
    show Ideal.map ((algebraMap (Localization.Away g) (Localization.Away g')).comp (algebraMap A (Localization.Away g))) 𝔞 = _
    rw [← Ideal.map_map, h𝔞Beq]
  have hcomap : Ideal.comap (algebraMap A (Localization.Away g')) (Ideal.map (algebraMap A (Localization.Away g')) IS) = IS := by
    rw [hISeq]
    show Ideal.comap ((algebraMap (Localization.Away g) (Localization.Away g')).comp (algebraMap A (Localization.Away g))) (Ideal.map (algebraMap A' (Localization.Away g')) (Ideal.map (algebraMap (Localization.Away g) A') (Ideal.map (algebraMap A (Localization.Away g)) IS))) = IS
    rw [IsScalarTower.algebraMap_eq (Localization.Away g) A' (Localization.Away g'), ← Ideal.comap_comap, ← Ideal.comap_comap, hISBc, hIS'c,
      hIS₁c]
  have hnot : σV f ∉ Ideal.map (algebraMap A (Localization.Away g')) IS := by
    rw [hISeq, ← hbase]
    exact hfσ
  refine ⟨(Localization.Away g'), inferInstance, algAB, inferInstance, htow, inferInstance, inferInstance, σV f, ?_, ?_,
    hcomap, hnot, ?_⟩
  · show ((algebraMap (Localization.Away g) (Localization.Away g')).comp (algebraMap A (Localization.Away g))).Smooth
    exact hsm₁.comp hsmB
  · rw [hISeq]
    exact hISBp
  · intro B' _ _ _ _ _ _ _
    refine hasReesTubeSetup_of_map_eq ?_ ?_ (hfin B')
    · rw [← Ideal.map_map, h𝔞eq]
    · rw [← Ideal.map_map, hISeq]

end Desingularization.FunctorialResolution.SetupOverBase
