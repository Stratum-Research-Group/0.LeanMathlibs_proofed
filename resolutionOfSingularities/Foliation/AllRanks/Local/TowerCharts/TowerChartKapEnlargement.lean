import Foliation.AllRanks.Local.TowerCharts.TowerChartDefs
import Foliation.Curves.Local.Uniformization.EnlargeResidueField
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists Curves.Local.Uniformization

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

noncomputable section

theorem exists_nsmul_mem_closure_of_mem_span_rat {n : ℕ} (f : Fin n → ℝ) {v : ℝ}
    (hv : v ∈ Submodule.span ℚ (Set.range f)) :
    ∃ N : ℕ, 0 < N ∧ (N : ℤ) • v ∈ AddSubgroup.closure (Set.range f) := by
  classical
  obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hv
  refine ⟨∏ j, (q j).den, Finset.prod_pos fun j _ => (q j).den_pos, ?_⟩
  have hz : ∀ j, ∃ z : ℤ, (z : ℚ) = ((∏ j', (q j').den : ℕ) : ℚ) * q j := by
    intro j
    refine ⟨((∏ j' ∈ Finset.univ.erase j, (q j').den : ℕ) : ℤ) * (q j).num, ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    push_cast
    rw [mul_assoc, Rat.den_mul_eq_num]
  choose z hz using hz
  have e : ((∏ j, (q j).den : ℕ) : ℤ) • ∑ j, q j • f j = ∑ j, z j • f j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, ← mul_assoc]
    congr 1
    have := congrArg (fun x : ℚ => (x : ℝ)) (hz j)
    push_cast at this ⊢
    rw [this]
  rw [e]
  exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) _

theorem exists_clearsExponentDenominators (S : StrictHenselianSetting k Ω E) (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) :
    ∃ mp : ℕ, ClearsExponentDenominators S c mp := by
  classical
  have hN : ∀ i, ∃ N : ℕ, 0 < N ∧ (N : ℤ) • c.exponent i ∈
      AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j)) :=
    fun i => exists_nsmul_mem_closure_of_mem_span_rat _ (hS.frame_standard.2.valueCoord_span _ (hc.isBaseChart.exponent_mem i))
  choose N hN0 hNm using hN
  refine ⟨S.rootDegree * ∏ i, N i, ?_⟩
  unfold ClearsExponentDenominators
  refine ⟨Nat.mul_pos hS.rootDegree_pos (Finset.prod_pos fun i _ => hN0 i), dvd_mul_right _ _, fun i => ?_⟩
  have e : ((S.rootDegree * ∏ i, N i : ℕ) : ℤ) • c.exponent i =
      ((S.rootDegree * ∏ i' ∈ Finset.univ.erase i, N i' : ℕ) : ℤ) • ((N i : ℤ) • c.exponent i) := by
    rw [smul_smul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    push_cast
    ring_nf
  rw [e]
  exact AddSubgroup.zsmul_mem _ (hNm i) _

theorem exists_isPrimitiveRoot_of_pos (S : StrictHenselianSetting k Ω E) (hS : S.IsStandardRings) {mp : ℕ} (hmp : 0 < mp) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ mp := by
  have := hS.charZero
  have : IsAlgClosed Ω := hS.frame_standard.1.2.2.isAlgClosed
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : NeZero (mp : Ω) := ⟨by exact_mod_cast hmp.ne'⟩
  have hdeg : (Polynomial.cyclotomic mp Ω).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.2 hmp).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).1 hζ⟩

theorem towerRing_mono_of_chartRing_le (S : StrictHenselianSetting k Ω E) {c c' : TowerChart S.frame S.extendedTower} (h : c.stageRing S.extendedTower.numBlocks ≤ c'.stageRing S.extendedTower.numBlocks)
    (M : Fin S.dim → ℝ) : S.chartScaledHenselization c M ≤ S.chartScaledHenselization c' M := by
  unfold chartScaledHenselization Curves.LocalToGlobal.henselizationIn
  refine sInf_le_sInf fun H hH => ⟨hH.1, ?_, hH.2.2⟩
  refine subset_trans ?_ hH.2.1
  refine Set.union_subset_union_left _ fun x hx => ?_
  exact ⟨hx.1, h hx.2⟩

theorem meetsTowerChartRules_chartWithResidueField (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (Cq : Ω → ℝ) {c : TowerChart S.frame S.extendedTower}
    {kap2 : IntermediateField k Ω} (hk : IsResidueFieldEnlargement c kap2) {M : Fin S.dim → ℝ}
    (h : MeetsTowerChartRules S L Cq c M) : MeetsTowerChartRules S L Cq (chartWithResidueField c kap2) M := by
  have hle := hk.kap_le
  have hE : ∀ N, IsChartExponent S c N → IsChartExponent S (chartWithResidueField c kap2) N := fun N hN => ⟨hN.1, ring_le_chartWithResidueField hle 0 hN.2⟩
  obtain ⟨hc, h2, h2b, h3, h4, h4p, h50, h5, h6a, h6b, ⟨h8a, h8b, h8c, h8d, h8e⟩, h9⟩ := h
  refine ⟨isChart_chartWithResidueField hc hk, h2.trans (ring_le_chartWithResidueField hle _), fun s hs => isMonomialTimesUnit_chartWithResidueField hle (h2b s hs),
    fun p => ⟨fun p' => ring_le_chartWithResidueField hle _ ((h3 p).1 p'), ring_le_chartWithResidueField hle 0 (h3 p).2⟩,
    fun p => ⟨isMonomialTimesUnit_chartWithResidueField hle (h4 p).1, fun a' ha' => mem_Rx_chartWithResidueField hle ((h4 p).2 a' ha')⟩,
    fun p a' ha' a'' ha'' hne => ⟨isMonomialTimesUnit_chartWithResidueField hle (h4p p a' ha' a'' ha'' hne).1, hE _ (h4p p a' ha' a'' ha'' hne).2⟩,
    h50, fun i => ⟨(h5 i).1, hE _ (h5 i).2.1, hE _ (h5 i).2.2⟩, fun j => hE _ (h6a j),
    fun γ hγ => hE _ (h6b γ hγ), ⟨hE _ h8a, hE _ h8b, hE _ h8c, hE _ h8d,
      fun q => ⟨hE _ (h8e q).1, hE _ (h8e q).2.1, hE _ (h8e q).2.2⟩⟩,
    fun i => ⟨(h9 i).1, hE _ (h9 i).2⟩⟩

theorem exists_kapExt_mem (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) {ζ : Ω}
    (hζ : ζ ∈ residueCoordAlgClosure S.frame) : ∃ kap2 : IntermediateField k Ω, IsResidueFieldEnlargement c kap2 ∧ ζ ∈ kap2 := by
  classical
  obtain ⟨S0, hS0⟩ := hc.isBaseChart.residueField_fg
  refine ⟨IntermediateField.adjoin k (Set.range S.frame.residueCoord ∪ ((insert ζ S0 : Finset Ω) : Set Ω)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hS0]
    refine IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_right _ ?_)
    intro x hx; simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hx
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (⟨j, rfl⟩ | hx)
    · exact hc.isBaseChart.residueField_le (by rw [hS0]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hζ
      · exact hc.isBaseChart.residueField_le (by rw [hS0]; exact IntermediateField.subset_adjoin _ _ (Or.inr hx))
  · exact ⟨insert ζ S0, rfl⟩
  · exact IntermediateField.subset_adjoin _ _ (Or.inr (by simp))

theorem towerChartResidueFieldEnlargementExists : TowerChartResidueFieldEnlargementExists (k := k) (Ω := Ω) (E := E) := by
  intro S hSG L _ Cq _ c M _ hR
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  have hc : c.IsTowerChart := hR.1
  obtain ⟨mp, hmp⟩ := exists_clearsExponentDenominators S hS c hc
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_pos S hS hmp.1
  have hζ0 : ζ ∈ residueCoordAlgClosure S.frame := by
    unfold residueCoordAlgClosure
    refine mem_relAlgClosure_of_pow hmp.1 ?_
    rw [hζ.pow_eq_one]; exact one_mem _
  obtain ⟨kap2, hk, hζk⟩ := exists_kapExt_mem S c hc hζ0
  refine ⟨chartWithResidueField c kap2, rfl, rfl, rfl, hk.kap_le, isChart_chartWithResidueField hc hk, meetsTowerChartRules_chartWithResidueField S L Cq hk hR,
    fun Q hQ => meetsRequirements_chartWithResidueField hk.kap_le hQ, towerRing_mono_of_chartRing_le S (ring_le_chartWithResidueField hk.kap_le _) M, mp, ?_, ζ, hζk, hζ⟩
  exact ⟨hmp.1, hmp.2.1, fun i => hmp.2.2 i⟩

end

end Foliation.AllRanks.Local.TowerCharts
