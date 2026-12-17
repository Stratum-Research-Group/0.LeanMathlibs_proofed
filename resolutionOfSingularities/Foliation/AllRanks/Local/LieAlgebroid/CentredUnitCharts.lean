import Foliation.AllRanks.Local.LieAlgebroid.ThickTowerChartStatement
import Foliation.AllRanks.Local.Statement.RecentredCharts
import Foliation.AllRanks.Local.Recentring.RecentringRules
import Foliation.AllRanks.Local.Recentring.CentreSeparatingConjugates
import Foliation.Curves.Local.Uniformization.EnlargeResidueField
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.BasisFieldExpansion
import Foliation.Curves.Local.ThickTowers.GoodnessOfRescaledDerivation
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
import Foliation.AllRanks.Local.TowerCharts.TowerChartKapEnlargement

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Splitting LieAlgebroid

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def HasUnitCharts (K : IntermediateField k Ω) (F : MonomialFrame K) (T : BlockTower Ω) (δ : Derivation k Ω Ω) (φ s : EReal) :
    Prop :=
  ∀ Q : ℝ → RequirementRules T, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
    ∃ c : TowerChart F T, c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice ∧ (Q γ).Meets c ∧ φ < (γ : EReal) ∧
      (γ : EReal) < s ∧
      ∃ θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), (∀ h : T.stageField F T.numBlocks, (θ h : Ω) = F.valuePow (-γ) * δ (h : Ω)) ∧
        θ ∈ c.logDerivations ∧
        ∃ p : T.Index, F.valuePow (-γ) * δ (c.normalizedCoord p) ∈ c.stageRing T.numBlocks ∧ F.valuePow (-γ) * δ (c.normalizedCoord p) ≠ 0 ∧
          (F.valuePow (-γ) * δ (c.normalizedCoord p))⁻¹ ∈ c.stageRing T.numBlocks

theorem chartDerivationLatticeBasis_of_std {K : IntermediateField k Ω} {F : MonomialFrame K} (h : IsStandardFramedSetup K F) : ChartDerivationLatticeBasis K F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h10, -⟩ := allStatements_of_std K F h
  exact h10

theorem fieldBelowBlock_zero {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω) : fieldBelowBlock F T 0 = frameField F := by
  unfold fieldBelowBlock frameField
  congr 1
  ext v
  simp

theorem fieldBelowBlock_mono {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω) {i j : ℕ} (h : i ≤ j) :
    fieldBelowBlock F T i ≤ fieldBelowBlock F T j :=
  IntermediateField.adjoin.mono _ _ _
    (Set.union_subset_union_right _ fun _ ⟨p, hp, hv⟩ => ⟨p, lt_of_lt_of_le hp h, hv⟩)

theorem towerField_eq_relAlgClosure_fieldBelowBlock {K : IntermediateField k Ω} (F : MonomialFrame K) (T : BlockTower Ω) :
    ∀ j ≤ T.numBlocks, T.stageField F j = relAlgClosure (fieldBelowBlock F T j) := by
  intro j
  induction j with
  | zero => intro _; show frameFieldAlgClosure F = _; rw [fieldBelowBlock_zero]; rfl
  | succ j ih =>
    intro hj
    have hjJ : j < T.numBlocks := hj
    show (if h : j < T.numBlocks then relAlgClosureAdjoin (T.stageField F j) (Set.range (T.generator ⟨j, h⟩)) else T.stageField F j) = _
    rw [dif_pos hjJ, ih (Nat.le_of_succ_le hj)]
    unfold relAlgClosureAdjoin
    apply le_antisymm
    · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      rintro v (hv | ⟨t, rfl⟩)
      · exact relAlgClosure_mono (fieldBelowBlock_mono F T (Nat.le_succ j)) hv
      · apply Curves.Local.Derivations.le_relAlgClosure
        apply IntermediateField.subset_adjoin
        exact Or.inr ⟨⟨⟨j, hjJ⟩, t⟩, Nat.lt_succ_self j, rfl⟩
    · apply relAlgClosure_mono
      rw [fieldBelowBlock, IntermediateField.adjoin_le_iff]
      rintro v ((hv | hv) | ⟨p, hp, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl (Curves.Local.Derivations.le_relAlgClosure _
          (IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl hv)))))
      · exact IntermediateField.subset_adjoin _ _ (Or.inl (Curves.Local.Derivations.le_relAlgClosure _
          (IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr hv)))))
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
        · exact IntermediateField.subset_adjoin _ _ (Or.inl (Curves.Local.Derivations.le_relAlgClosure _
            (IntermediateField.subset_adjoin _ _ (Or.inr ⟨p, hp, rfl⟩))))
        · rcases p with ⟨⟨pj, hpj⟩, t⟩
          simp only at hp
          subst hp
          exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, rfl⟩)

theorem hasCentredUnitCharts_of_hasUnitCharts {K : IntermediateField k Ω} {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) {T : BlockTower Ω} {nz : ℕ}
    {z : Fin nz → Ω} {T' : BlockTower Ω} (hC4 : IsMaxThickTowerWithDenseBlock K F T z T') (δ : Derivation k Ω Ω) (φ s : EReal)
    (m0 : ℕ) (hm0 : 0 < m0) (hA : HasUnitCharts K F T' δ φ s) : HasCentredUnitCharts K F T' δ φ s m0 := by
  classical
  have hchar : CharZero k := hstd.1.1
  have hAC : IsAlgClosed Ω := hstd.1.2.2.isAlgClosed
  have hCZ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  intro Q hQ hQ0
  have hT : T'.IsBlockTower F := hC4.2.2.2.2.2.1
  have hCF : ChartFacts K F := chartFacts_of_std K F hstd

  have hch : ∀ (p : T'.Index) (x : Ω × ℝ), ∃ a : Ω,
      (x.1 ∈ T'.stageField F p.1.val ∧ ((x.2 : ℝ) : EReal) < addVal (T'.elemAt p - x.1) →
        a ∈ T'.stageField F p.1.val ∧ ((x.2 : ℝ) : EReal) < addVal (T'.elemAt p - a) ∧
        ∀ a' : Ω, Polynomial.aeval a' (minpoly (fieldBelowBlock F T' p.1.val) a) = 0 → a' ≠ a →
          addVal (a - a') ≤ ((x.2 : ℝ) : EReal)) := by
    intro p x
    by_cases H : x.1 ∈ T'.stageField F p.1.val ∧ ((x.2 : ℝ) : EReal) < addVal (T'.elemAt p - x.1)
    · have hLe := towerField_eq_relAlgClosure_fieldBelowBlock F T' p.1.val p.1.2.le
      obtain ⟨a, ha, hlt, hconj⟩ :=
        Recentring.exists_centre_separating_conjugates K F hstd (fieldBelowBlock F T' p.1.val) (T'.elemAt p) x.2 ⟨x.1, hLe ▸ H.1, H.2⟩
      exact ⟨a, fun _ => ⟨hLe ▸ ha, hlt, hconj⟩⟩
    · exact ⟨x.1, fun h => absurd h H⟩
  choose a₀ ha₀ using hch
  set a₁ : T'.Index → (T'.Index → Ω × ℝ) → Ω := fun p d => a₀ p (d p) with ha₁
  have hdep : ∀ p, DependsOnlyAbove p.1.val (a₁ p) := fun p d d' h => by
    simp only [ha₁]; rw [h p le_rfl]
  have hdisc : ∀ p d, (d p).1 ∈ T'.stageField F p.1.val → (((d p).2 : ℝ) : EReal) < addVal (T'.elemAt p - (d p).1) →
      a₁ p d ∈ T'.stageField F p.1.val ∧ (((d p).2 : ℝ) : EReal) < addVal (T'.elemAt p - a₁ p d) := fun p d h1 h2 =>
    ⟨(ha₀ p (d p) ⟨h1, h2⟩).1, (ha₀ p (d p) ⟨h1, h2⟩).2.1⟩
  obtain ⟨Q', hQ'r, hQ'0, hrec⟩ := Recentring.recentring_at_level_of_rules K F hstd T' hT a₁ hdep hdisc Q hQ hQ0
  obtain ⟨c, hc, γ, hγQ, hγL, hmeet, hφγ, hγs, θ, hθ, hθL, p, hu1, hu2, hu3⟩ := hA Q' hQ'r hQ'0
  obtain ⟨hc1, hmeet1, hR1, hLam1, -, hV1⟩ := hrec γ c hc hmeet
  set c1 := Statement.recentreAll c (fun p => a₁ p c.dataPairs) with hc1def

  set z1 := F.valuePow (-γ) * δ (c.normalizedCoord p) with hz1
  have hn1 : ‖z1‖ = 1 := by
    have a1 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl hu1).2
    have a2 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl hu3).2
    rw [norm_inv] at a2
    have hpos : 0 < ‖z1‖ := norm_pos_iff.2 hu2
    have : 1 ≤ ‖z1‖ := by rwa [inv_le_one₀ hpos] at a2
    exact le_antisymm a1 this
  set s0 : T'.stageField F T'.numBlocks := ⟨c.normalizedCoord p, normalizedCoord_mem_towerTopField hstd (chartDerivationLatticeBasis_of_std hstd) (Foliation.AllRanks.Local.LieAlgebroid.maxThickTowerDerivationStructure_of_isStandardFramedSetup hstd) hT c hc p⟩
  set s1 : T'.stageField F T'.numBlocks := ⟨c1.normalizedCoord p, normalizedCoord_mem_towerTopField hstd (chartDerivationLatticeBasis_of_std hstd) (Foliation.AllRanks.Local.LieAlgebroid.maxThickTowerDerivationStructure_of_isStandardFramedSetup hstd) hT c1 hc1 p⟩
  have hdiff := hV1 θ hθL p s0 s1 rfl rfl
  have hθs0 : ((θ s0 : T'.stageField F T'.numBlocks) : Ω) = z1 := hθ s0
  have hθs1 : ((θ s1 : T'.stageField F T'.numBlocks) : Ω) = F.valuePow (-γ) * δ (c1.normalizedCoord p) := hθ s1
  have hsum : F.valuePow (-γ) * δ (c1.normalizedCoord p) = z1 + (((θ s1 : T'.stageField F T'.numBlocks) : Ω) - ((θ s0 : T'.stageField F T'.numBlocks) : Ω)) := by
    rw [hθs0, hθs1]; ring
  obtain ⟨hv1, hv2, hv3⟩ := add_mem_normLtOneInSubalgebra_isUnit_of_norm_eq_one hT hc hCF hu1 hn1 hdiff
  rw [← hsum] at hv1 hv2 hv3

  have hdat := hc.isBlockData p.1 p.2
  have hcen := (ha₀ p (c.dataPairs p) ⟨hdat.1, hdat.2.2⟩).2.2

  have hN : ∀ i, ∃ N : ℕ, 0 < N ∧ (N : ℤ) • c1.exponent i ∈ AddSubgroup.closure (Set.range fun j => addValReal (F.valueCoord j)) :=
    fun i => TowerCharts.exists_nsmul_mem_closure_of_mem_span_rat _ (hstd.2.valueCoord_span _ (hc1.isBaseChart.exponent_mem i))
  choose N hN0 hNm using hN
  set mp := m0 * ∏ i, N i with hmp
  have hmp0 : 0 < mp := Nat.mul_pos hm0 (Finset.prod_pos fun i _ => hN0 i)
  have hmpg : ∀ i, (mp : ℤ) • c1.exponent i ∈ AddSubgroup.closure (Set.range fun j => addValReal (F.valueCoord j)) := by
    intro i
    have e : ((m0 * ∏ i, N i : ℕ) : ℤ) • c1.exponent i =
        ((m0 * ∏ i' ∈ Finset.univ.erase i, N i' : ℕ) : ℤ) • ((N i : ℤ) • c1.exponent i) := by
      rw [smul_smul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      push_cast
      ring_nf
    rw [hmp, e]
    exact AddSubgroup.zsmul_mem _ (hNm i) _
  have : NeZero (mp : Ω) := ⟨by exact_mod_cast hmp0.ne'⟩
  have hdeg : (Polynomial.cyclotomic mp Ω).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hmp0).ne'
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root _ hdeg
  have hζ : IsPrimitiveRoot ζ mp := (Polynomial.isRoot_cyclotomic_iff).1 hζr
  have hζ0 : ζ ∈ residueCoordAlgClosure F := by
    unfold residueCoordAlgClosure
    refine mem_relAlgClosure_of_pow hmp0 ?_
    rw [hζ.pow_eq_one]; exact one_mem _
  obtain ⟨S0, hS0⟩ := hc1.isBaseChart.residueField_fg
  set kap2 : IntermediateField k Ω := IntermediateField.adjoin k (Set.range F.residueCoord ∪ ((insert ζ S0 : Finset Ω) : Set Ω))
  have hk : Curves.Local.Uniformization.IsResidueFieldEnlargement c1 kap2 := by
    refine ⟨?_, ?_, ⟨insert ζ S0, rfl⟩⟩
    · rw [hS0]
      refine IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_right _ ?_)
      intro x hx; simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hx
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (⟨j, rfl⟩ | hx)
      · exact hc1.isBaseChart.residueField_le (by rw [hS0]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact hζ0
        · exact hc1.isBaseChart.residueField_le (by rw [hS0]; exact IntermediateField.subset_adjoin _ _ (Or.inr hx))
  have hζk : ζ ∈ kap2 := IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
  set c2 := Curves.Local.Uniformization.chartWithResidueField c1 kap2 with hc2def
  have hRR : ∀ x ∈ c.stageRing T'.numBlocks, x ∈ c2.stageRing T'.numBlocks := fun x hx =>
    Curves.Local.Uniformization.ring_le_chartWithResidueField hk.kap_le T'.numBlocks (by rw [hR1]; exact hx)
  refine ⟨c2, Curves.Local.Uniformization.isChart_chartWithResidueField hc1 hk, γ, hγQ, hγL, Curves.Local.Uniformization.meetsRequirements_chartWithResidueField hk.kap_le hmeet1, hφγ, hγs,
    ⟨mp, hmp0, dvd_mul_right _ _, hmpg, ζ, hζk, hζ⟩, θ, hθ,
    Curves.Local.Uniformization.lam_subset_chartWithResidueField (chartDerivationLatticeBasis_of_std hstd) hT hc1 hk (by rw [hLam1]; exact hθL), p,
    hRR _ hv1, ?_, hRR _ hv2, ?_⟩
  · intro h0
    have h0' : F.valuePow (-γ) * δ (c1.normalizedCoord p) = 0 := h0
    rw [h0', norm_zero] at hv3
    exact zero_ne_one hv3
  · intro _ a' ha' hne
    change a' ∈ Curves.LocalToGlobal.StrictHenselianSetting.conjugates _ (a₀ p (c.dataPairs p)) at ha'
    change a' ≠ a₀ p (c.dataPairs p) at hne
    change addValReal (a₀ p (c.dataPairs p) - a') ≤ c.radius p
    let Kp := fieldBelowBlock F T' p.1.val
    letI : Algebra Kp Ω := Kp.toAlgebra
    letI : Module.IsTorsionFree Kp Ω := DivisionSemiring.to_moduleIsTorsionFree
    have hroot : Polynomial.aeval a' (minpoly (fieldBelowBlock F T' p.1.val) (a₀ p (c.dataPairs p))) = 0 :=
      (Polynomial.mem_rootSet.1 ha').2
    have h := hcen a' hroot hne
    have hne0 : a₀ p (c.dataPairs p) - a' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have e : addVal (a₀ p (c.dataPairs p) - a') = ((addValReal (a₀ p (c.dataPairs p) - a') : ℝ) : EReal) := by simp [addVal, addValReal, hne0]
    rw [e] at h
    exact EReal.coe_le_coe_iff.1 h

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Splitting Statement.RationalCharts Slicing

def ExistsThickTowerWithUnitCharts : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch → bd.toAlgebroid.IsLieRinehart → bd.firstNormalModule.IsFlat → bd.secondNormalModule.IsFlat →
    ∀ (g : Fin ρ → Ω) (X : Derivation k E E), (∀ j, g j ∈ D.residueField) → (∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) →
      IsHomogeneousDerivation D 0 X → IsFoliationLogDerivation D X → HasResidueCoordinates D ch.basis X g → IsResidueDerivation D X (bd.toAlgebroid.anchor g) →

      bd.toAlgebroid.anchorOrder g < bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g → CyclicSlopesExceedPhi bd.toAlgebroid bd.firstNormalModule g →
      ∀ s : EReal, bd.toAlgebroid.anchorOrder g < s → s ≤ bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g →
      ∃ (T : BlockTower Ω) (nz : ℕ) (z : Fin nz → Ω) (T' : BlockTower Ω), IsMaxThickTowerWithDenseBlock D.residueField ch.frameOfResidueField T z T' ∧
        HasUnitCharts D.residueField ch.frameOfResidueField T' (bd.toAlgebroid.anchor g) (bd.toAlgebroid.anchorOrder g) s

theorem existsThickTowerWithCentredUnitCharts_of_uncentred (h : ExistsThickTowerWithUnitCharts.{u}) : ExistsThickTowerWithCentredUnitCharts.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hIm bd hbd hA hf1 hf2 g X hgK hg0 hh htt hfc hanc hhor h1 s hs1 hs2
  obtain ⟨T, nz, z, T', hC4, hP⟩ := h k Ω E n ρ D ch hok hIm bd hbd hA hf1 hf2 g X hgK hg0 hh htt hfc hanc hhor h1 s hs1 hs2
  exact ⟨T, nz, z, T', hC4, hasCentredUnitCharts_of_hasUnitCharts hok.isStandardFrame hC4 _ _ _ D.rootOrder hok.isValid.1.isWeakKummerData.1 hP⟩

end Foliation.AllRanks.Local.LieAlgebroid
