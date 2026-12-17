import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs

open scoped NNReal

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization IsLocalRing

def ForallStandardSetupChartInputs : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K), IsStandardFramedSetup K F → ValueGroupAndRankBounds K F ∧ ChartRingsRegularHenselisation K F ∧ ChartDerivationLatticeBasis K F

def ForallScaledGoodChartExists : Prop :=
  ∀ {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) (F : MonomialFrame K), BoundedCase.ScaledGoodChartExistsOfStandard K F

section Glue

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def toRequirementRules {T : BlockTower Ω} (ρ : ChartRequirements T) : ThickTowers.RequirementRules T := ⟨ρ.ringElems, ρ.latticeExps, ρ.maxIdealExps, ρ.residueConsts⟩

theorem mem_algClosureInCompletion_of_mem (K : IntermediateField k Ω) {x : Ω} (hx : x ∈ K) : x ∈ algClosureInCompletion K := by
  show x ∈ relAlgClosure K
  rw [mem_relAlgClosure_iff]
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : K))

theorem snoc_towerCoord_mem {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω} (hT : ∀ p, T.elemAt p ∈ K)
    (hz : ∀ l, z l ∈ K) (p : (T.snoc z).Index) : (T.snoc z).elemAt p ∈ K := by
  obtain ⟨j, t⟩ := p
  simp only [BlockTower.elemAt, BlockTower.snoc]
  split_ifs with h
  · exact hT ⟨⟨j, h⟩, _⟩
  · exact hz _

end Glue

section Sec

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem derivationToFun_coe {L : IntermediateField k Ω} (θ : Derivation k L L) (a : L) :
    derivationToFun θ (a : Ω) = ((θ a : L) : Ω) := by
  unfold derivationToFun
  rw [dif_pos a.2]

theorem restrictsToNonzeroDerivation_of_embedding {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω)
    (hmem : ∀ a, ι a ∈ K) (hsurj : ∀ z ∈ K, ∃ a, ι a = z) (D₀ : Derivation k K₀ K₀) (hD₀ : D₀ ≠ 0)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hD : ∀ a, derivationToFun D (ι a) = ι (D₀ a)) : BoundedCase.RestrictsToNonzeroDerivation K D := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hsurj _ ha
    have := hD b
    rw [hb, derivationToFun_coe] at this
    rw [this]; exact hmem _
  · obtain ⟨b, hb⟩ : ∃ b, D₀ b ≠ 0 := by
      by_contra h
      push Not at h
      exact hD₀ (Derivation.ext h)
    refine ⟨⟨ι b, mem_algClosureInCompletion_of_mem K (hmem b)⟩, hmem b, fun h0 => hb ?_⟩
    have := hD b
    rw [show ι b = ((⟨ι b, mem_algClosureInCompletion_of_mem K (hmem b)⟩ : algClosureInCompletion K) : Ω) from rfl, derivationToFun_coe, h0] at this
    exact (map_eq_zero_iff ι ι.toRingHom.injective).1 (by simpa using this.symm)

theorem maxFrameCoeff_ne_zero_and_mem (hF : F.IsMonomialFrame) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (hSD : BoundedCase.RestrictsToNonzeroDerivation K D) :
    BoundedCase.maxFrameCoeff F D ≠ 0 ∧ BoundedCase.maxFrameCoeff F D ∈ K := by
  classical
  have hmemK : ∀ a ∈ K, derivationToFun D a ∈ K := fun a ha => by
    have := hSD.apply_mem ⟨a, mem_algClosureInCompletion_of_mem K ha⟩ ha
    rwa [← derivationToFun_coe] at this
  have hab : ∀ e, BoundedCase.frameCoeffs F D e ∈ K := by
    rintro (i | j)
    · exact div_mem (hmemK _ (hF.valueCoord_mem i)) (hF.valueCoord_mem i)
    · exact hmemK _ (hF.residueCoord_mem j)
  unfold BoundedCase.maxFrameCoeff
  split_ifs with h
  · refine ⟨fun h0 => ?_, hab _⟩
    have hle : ‖BoundedCase.frameCoeffs F D h.choose‖ ≤ ‖BoundedCase.frameCoeffs F D (BoundedCase.maxFrameCoeffIndex F D ⟨h.choose⟩)‖ := by
      unfold BoundedCase.maxFrameCoeffIndex
      exact (@Finite.exists_max _ _ _ ⟨h.choose⟩ _ (fun e => ‖BoundedCase.frameCoeffs F D e‖)).choose_spec _
    rw [h0, norm_zero] at hle
    exact h.choose_spec (norm_le_zero_iff.1 hle)
  · exact ⟨one_ne_zero, one_mem K⟩

end Sec

section Main

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_centreChart_generators {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω)
    (hmem : ∀ a, ι a ∈ K) (hsurj : ∀ z ∈ K, ∃ a, ι a = z) {mX : ℕ} (yX : Fin (mX + 1) → K₀)
    (hX : Statement.RankOne.IsProjectiveModel k yX) :
    ∃ (G : Finset Ω) (i : Fin (mX + 1)), yX i ≠ 0 ∧ (∀ j, ι (yX j / yX i) ∈ G) ∧
      (∀ g ∈ G, g ∈ K ∧ ‖g‖ ≤ 1) ∧ K ≤ IntermediateField.adjoin k (↑G : Set Ω) := by
  classical
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖ι (yX i)‖)
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hne : yX i0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hX.1
    intro h0
    have h1 := hi0 i
    rw [h0, map_zero, norm_zero] at h1
    exact hi ((map_eq_zero_iff ι hinj).1 (norm_le_zero_iff.1 h1))
  have hne' : ι (yX i0) ≠ 0 := fun h => hne ((map_eq_zero_iff ι hinj).1 h)
  refine ⟨Finset.univ.image (fun j => ι (yX j / yX i0)), i0, hne,
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_, ?_⟩
  · intro g hg
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hg
    refine ⟨hmem _, ?_⟩
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (hi0 j) (norm_nonneg _)
  · intro z hz
    obtain ⟨a, rfl⟩ := hsurj z hz
    have ha : a ∈ IntermediateField.adjoin k (Set.range fun j => yX j / yX i0) := by
      rw [hX.2 i0 hne]; exact IntermediateField.mem_top
    have hmap : ι a ∈ (IntermediateField.adjoin k (Set.range fun j => yX j / yX i0)).map ι :=
      (IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map] at hmap
    refine IntermediateField.adjoin_le_iff.2 ?_ hmap
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

theorem exists_descentStandingData (hC1 : ForallStandardSetupChartInputs.{u}) (hC4 : ForallScaledGoodChartExists.{u}) (hstd : IsStandardFramedSetup K F)
    {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι : K₀ →ₐ[k] Ω)
    (hmem : ∀ a, ι a ∈ K) (hsurj : ∀ z ∈ K, ∃ a, ι a = z) (D₀ : Derivation k K₀ K₀) (hD₀ : D₀ ≠ 0)
    (ν₀ : AddValuation K₀ (WithTop ℝ)) (hν : ∀ a, a ≠ 0 → ν₀ a = ((addValReal (ι a) : ℝ) : WithTop ℝ))
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hD : ∀ a, derivationToFun D (ι a) = ι (D₀ a))
    {mX : ℕ} (yX : Fin (mX + 1) → K₀) (hX : Statement.RankOne.IsProjectiveModel k yX)
    (Φ₀ : Finset K₀) (hΦ : (0 : K₀) ∉ Φ₀) :
    ∃ (T : BlockTower Ω) (c : TowerChart F T) (G : Finset Ω) (γ : ℝ), DescentStandingData ι D₀ ν₀ c G D γ Φ₀ ∧
      ∃ i, yX i ≠ 0 ∧ ∀ j, ι (yX j / yX i) ∈ G := by
  classical
  obtain ⟨hd1, hl7, hl10⟩ := hC1 K F hstd
  have hF := hstd.2
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have hSD := restrictsToNonzeroDerivation_of_embedding ι hmem hsurj D₀ hD₀ D hD
  obtain ⟨hast0, hastK⟩ := maxFrameCoeff_ne_zero_and_mem hF hSD
  obtain ⟨G, i0, hi0, hGi, hGO, hKG⟩ := exists_centreChart_generators ι hmem hsurj yX hX
  obtain ⟨T0, n, z, T, hT4, hall⟩ := hC4 K F hstd D hSD
  have hTT : T.IsBlockTower F := hT4.2.2.2.2.2.1
  have htop : T.stageField F T.numBlocks = algClosureInCompletion K := hT4.2.2.2.2.2.2
  have hin : ∀ p, T.elemAt p ∈ K := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hT4.2.2.2.1 hn]; exact hT4.2.1
    · rw [hT4.2.2.2.2.1 hn]; exact snoc_towerCoord_mem hT4.2.1 hT4.2.2.1
  let Φ : Finset Ω := Φ₀.image ι
  have hΦL : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ T.stageField F T.numBlocks := by
    intro φ hφ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hφ
    refine ⟨fun h => hΦ ?_, by rw [htop]; exact mem_algClosureInCompletion_of_mem K (hmem f)⟩
    rwa [(map_eq_zero_iff ι hinj).1 h] at hf
  have hGL : (↑G : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks) := fun g hg => by
    rw [htop]; exact ⟨mem_algClosureInCompletion_of_mem K (hGO g hg).1, (hGO g hg).2⟩
  have hastL : BoundedCase.maxFrameCoeff F D ∈ T.stageField F T.numBlocks := by rw [htop]; exact mem_algClosureInCompletion_of_mem K hastK
  let Q : ℝ → ThickTowers.RequirementRules T := fun γ => toRequirementRules (descentRequirements F T G (fun _ => γ) (BoundedCase.maxFrameCoeff F D) Φ)
  have hQ : ∀ γ, (Q γ).IsAdmissible F := fun γ =>
    descentRequirements_wellFormed hstd hd1 hTT hGL (fun _ => γ) hast0 hastL hΦL
  have hgl : BoundedCase.GammaOnlyAtLevelZero Q := by
    intro γ γ' j hj
    refine ⟨rfl, ?_, rfl, rfl⟩
    funext d
    have hj0 : j ≠ 0 := by omega
    simp only [Q, toRequirementRules, descentRequirements, ChartRequirements.union, latticeAndMonomialRequirements, latticeExpRequirements, if_neg hj0]
  obtain ⟨c, hc, γ, hγQ, hγL, hm, hastMU, θ, hθ, hgood⟩ := hall Q hQ hgl
  have hm' : (descentRequirements F T G (fun _ => γ) (BoundedCase.maxFrameCoeff F D) Φ).SatisfiedBy c := hm
  unfold descentRequirements at hm'
  obtain ⟨⟨m1, m2⟩, ⟨-, m5⟩⟩ := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hm' |>.imp
    (fun h => (ChartRequirements.satisfiedBy_union_iff c _ _).1 h) (fun h => (ChartRequirements.satisfiedBy_union_iff c _ _).1 h)
  have hd1c := monoUnit_sub_conjugate_of_satisfiedBy hstd hd1 hTT hc m1
  have hGR := (generatorRequirements_satisfiedBy_iff c G).1 m2
  have hΦMU := monoUnit_of_monomialUnitRequirements_satisfiedBy hstd hd1 (fun φ hφ => (hΦL φ hφ).1) m5
  obtain ⟨kap2, hk, hd4, -⟩ := exists_isResidueFieldEnlargement_hasCoordIndexRootsOfUnity hstd hc
  refine ⟨T, chartWithResidueField c kap2, G, γ, ?_, i0, hi0, hGi⟩
  have hle := hk.kap_le
  have hc2 := isChart_chartWithResidueField hc hk
  refine
    { isStandardFramedSetup := hstd, valueGroupAndRankBounds := hd1, chartRingsRegularHenselisation := hl7, chartDerivationLatticeBasis := hl10, embedding_mem := hmem, embedding_surj := hsurj, valuation_eq := hν,
      derivation_comp_embedding := hD, derivation_ne_zero := hD₀, towerTop_eq := htop, exp_mem_valueGroup_lattice := ⟨hγQ, hγL⟩, zero_notMem_targets := hΦ,
      descentConditions := ?_, maxFrameCoeff_isMonomialTimesUnit := isMonomialTimesUnit_chartWithResidueField hle hastMU, exists_good_scaled_derivation := ?_, targets_isMonomialTimesUnit := ?_ }
  · refine ⟨hTT, hin, hc2, fun p a' ha' hne => ?_, ⟨fun g hg => ring_le_chartWithResidueField_of_kap_le hle _ (hGR hg), hKG⟩, hd4⟩
    obtain ⟨h1, h2, h3⟩ := hd1c p a' ha' hne
    exact ⟨isMonomialTimesUnit_chartWithResidueField hle h1, ring_le_chartWithResidueField_of_kap_le hle 0 h2, isMonomialTimesUnit_chartWithResidueField hle h3⟩
  · refine ⟨θ, hθ, lam_subset_chartWithResidueField hl10 hTT hc hk hgood.1, ?_⟩
    exact (good_iff_good_chartWithResidueField hstd hl7 hl10 hTT hc hk hgood.1).1 hgood.2
  · intro f hf
    exact isMonomialTimesUnit_chartWithResidueField hle (hΦMU _ (Finset.mem_image_of_mem ι hf))

end Main

end Foliation.Curves.Local.Uniformization
