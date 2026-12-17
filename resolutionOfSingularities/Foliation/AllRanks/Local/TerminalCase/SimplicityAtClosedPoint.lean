import Foliation.AllRanks.Local.TerminalCase.SimplicityBlockOrder

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists Foliation.Statement TowerCharts
open TerminalCase
open Curves.Local.NormalModule

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

open Classical in

noncomputable def paramBlock (ι : Fin S.denseBlockLength → S.extendedTower.Index) : ChartParamIndex S → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun p => if p ∈ Set.range ι then 1 else 3)
    (fun l => if (l : ℕ) < S.numRoots then 0 else 2))

open Classical in
theorem paramBlock_tower (ι : Fin S.denseBlockLength → S.extendedTower.Index) (p : S.extendedTower.Index) :
    paramBlock ι (.inr (.inl p)) = if p ∈ Set.range ι then 1 else 3 := rfl

theorem paramBlock_omega (ι : Fin S.denseBlockLength → S.extendedTower.Index) (l : Fin S.dim) :
    paramBlock ι (.inr (.inr l)) = if (l : ℕ) < S.numRoots then 0 else 2 := rfl

theorem paramBlock_le_three (ι : Fin S.denseBlockLength → S.extendedTower.Index) (q : ChartParamIndex S) : paramBlock ι q ≤ 3 := by
  rcases q with i | p | l
  · exact Nat.zero_le _
  · rw [paramBlock_tower]; split_ifs <;> omega
  · rw [paramBlock_omega]; split_ifs <;> omega

theorem paramBlock_zeta {ι : Fin S.denseBlockLength → S.extendedTower.Index} (t : Fin S.denseBlockLength) : paramBlock ι (.inr (.inl (ι t))) = 1 := by
  rw [paramBlock_tower, if_pos ⟨t, rfl⟩]

theorem paramBlock_tower_of_not_mem_range {ι : Fin S.denseBlockLength → S.extendedTower.Index} {p : S.extendedTower.Index} (hp : p ∉ Set.range ι) : paramBlock ι (.inr (.inl p)) = 3 := by
  rw [paramBlock_tower, if_neg hp]

def boundaryToBlockZero (ι : Fin S.denseBlockLength → S.extendedTower.Index) (hre : S.numRoots ≤ S.dim) : Fin S.frame.valueRank ⊕ Fin S.numRoots → {q // paramBlock ι q = 0} :=
  Sum.elim (fun i => ⟨.inl i, rfl⟩)
    (fun i => ⟨.inr (.inr ⟨i, lt_of_lt_of_le i.2 hre⟩), by rw [paramBlock_omega]; exact if_pos i.2⟩)

theorem boundaryToBlockZero_bijective (ι : Fin S.denseBlockLength → S.extendedTower.Index) (hre : S.numRoots ≤ S.dim) : Function.Bijective (boundaryToBlockZero ι hre) := by
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    rcases a with i | i <;> rcases b with i' | i' <;> simp [boundaryToBlockZero] at h'
    · rw [h']
    · exact congrArg Sum.inr (Fin.ext h')
  · rintro ⟨q, hq⟩
    rcases q with i | p | l
    · exact ⟨.inl i, rfl⟩
    · by_cases hp : p ∈ Set.range ι
      · rw [paramBlock_tower, if_pos hp] at hq; exact absurd hq (by norm_num)
      · rw [paramBlock_tower, if_neg hp] at hq; exact absurd hq (by norm_num)
    · rw [paramBlock_omega] at hq
      by_cases hl : (l : ℕ) < S.numRoots
      · exact ⟨.inr ⟨l, hl⟩, Subtype.ext rfl⟩
      · rw [if_neg hl] at hq; exact absurd hq (by norm_num)

def zetaToBlockOne {ι : Fin S.denseBlockLength → S.extendedTower.Index} : Fin S.denseBlockLength → {q // paramBlock ι q = 1} :=
  fun t => ⟨.inr (.inl (ι t)), paramBlock_zeta t⟩

theorem zetaToBlockOne_bijective {ι : Fin S.denseBlockLength → S.extendedTower.Index} (hι : Function.Injective ι) : Function.Bijective (zetaToBlockOne (ι := ι)) := by
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    simp only [zetaToBlockOne, Sum.inr.injEq, Sum.inl.injEq] at h'
    exact hι h'
  · rintro ⟨q, hq⟩
    rcases q with i | p | l
    · exact absurd hq (by show (0 : ℕ) ≠ 1; norm_num)
    · by_cases hp : p ∈ Set.range ι
      · obtain ⟨t, rfl⟩ := hp; exact ⟨t, rfl⟩
      · rw [paramBlock_tower_of_not_mem_range hp] at hq; exact absurd hq (by norm_num)
    · by_cases hl : (l : ℕ) < S.numRoots
      · rw [paramBlock_omega, if_pos hl] at hq; exact absurd hq (by norm_num)
      · rw [paramBlock_omega, if_neg hl] at hq; exact absurd hq (by norm_num)

def omegaToBlockTwo (ι : Fin S.denseBlockLength → S.extendedTower.Index) (hre : S.numRoots ≤ S.dim) : Fin (S.dim - S.numRoots) → {q // paramBlock ι q = 2} :=
  fun a => ⟨.inr (.inr ⟨S.numRoots + a, by omega⟩), by rw [paramBlock_omega]; exact if_neg (by simp)⟩

theorem omegaToBlockTwo_bijective (ι : Fin S.denseBlockLength → S.extendedTower.Index) (hre : S.numRoots ≤ S.dim) : Function.Bijective (omegaToBlockTwo ι hre) := by
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    simp only [omegaToBlockTwo, Sum.inr.injEq, Fin.mk.injEq] at h'
    exact Fin.ext (by omega)
  · rintro ⟨q, hq⟩
    rcases q with i | p | l
    · exact absurd hq (by show (0 : ℕ) ≠ 2; norm_num)
    · by_cases hp : p ∈ Set.range ι
      · rw [paramBlock_tower, if_pos hp] at hq; exact absurd hq (by norm_num)
      · rw [paramBlock_tower, if_neg hp] at hq; exact absurd hq (by norm_num)
    · rw [paramBlock_omega] at hq
      by_cases hl : (l : ℕ) < S.numRoots
      · rw [if_pos hl] at hq; exact absurd hq (by norm_num)
      · refine ⟨⟨(l : ℕ) - S.numRoots, by have := l.isLt; omega⟩, Subtype.ext ?_⟩
        simp only [omegaToBlockTwo]
        congr 2
        exact Fin.ext (by simp only; omega)

variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ}

theorem norm_fr_el_le_one_of_mem_lat (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (m : Fin TS.ρ) {g : ℝ}
    (hg : g ∈ CS.chart.lattice) : ‖TS.frame.logDerivOfMonomial S.frame m g‖ ≤ 1 := by
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  obtain ⟨-, -, -, -, -, -, helR, -⟩ := frameDeriv_eq_principalPart_add_xpow_smul hTS hCS m
  exact (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hCS.meetsRules.1.1 (helR g hg)).2

theorem chartRowsForSimplicityBlockOrder : ChartRowsForSimplicityBlockOrder (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS CS hCS
  classical
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hc : CS.chart.IsTowerChart := hCS.meetsRules.1.1
  have hMG := Mv_mem_divisibleValueGroup hTS hCS.completionExponent_mem_divisibleValueGroup
  have hM := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hCS.meetsRules.1 hMG
  have hre : S.numRoots ≤ S.dim := hSr.numRoots_le
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hSr.frame_standard.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hSr.frame_standard.1.2.2 hSr.frame_standard.2 ha
  obtain ⟨ι, hι, hz⟩ : ∃ ι : Fin S.denseBlockLength → S.extendedTower.Index, Function.Injective ι ∧ ∀ j t, ∃ v : ChartParamIndex S → E,
      (∀ q, v q ∈ CS.finalChart) ∧
      TS.frameDeriv j (chartParam S CS.chart (TS.chartExponents CS.completionExponent) (.inr (.inl (ι t)))) = ∑ q, v q * chartParam S CS.chart (TS.chartExponents CS.completionExponent) q ∧
      (∀ l, v (.inr (.inr l)) = 0) ∧ (∀ p, p ∉ Set.range ι → v (.inr (.inl p)) = 0) ∧
      ∀ t', residueInKappa S.frame (S.residueEval (v (.inr (.inl (ι t'))))) =
        residueInKappa S.frame (TS.adaptedConnMatrix₁ j t t') - if t = t' then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame j CS.denseExponent) else 0 := by
    rcases hCS.tower_shape with ⟨-, hT, hZ, hY⟩ | ⟨h0, -, -⟩
    · exact ⟨zetaIndex hT, zetaIndex_injective hT, fun j t => frameDeriv_zeta_row hTS hCS hT hZ hY j t⟩
    · exact ⟨fun t => False.elim (by have := t.2; omega), fun a => False.elim (by have := a.2; omega),
        fun j t => False.elim (by have := t.2; omega)⟩
  set E0 := Equiv.ofBijective (boundaryToBlockZero ι hre) (boundaryToBlockZero_bijective ι hre) with hE0
  set E1 := Equiv.ofBijective (zetaToBlockOne (ι := ι)) (zetaToBlockOne_bijective hι) with hE1
  set E2 := Equiv.ofBijective (omegaToBlockTwo ι hre) (omegaToBlockTwo_bijective ι hre) with hE2
  have hM'L : CS.completionExponent ∈ CS.chart.lattice := hCS.exponents_mem_lattice.2.2.2.2.1
  have h2M : 2 * CS.completionExponent ∈ CS.chart.lattice := by rw [two_mul]; exact add_mem hM'L hM'L
  refine ⟨paramBlock ι, E0.symm, E1.symm, E2.symm, paramBlock_le_three ι, fun q => exists_lift_t hTS hCS q,
    fun m q => (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc ((hCS.frameCoeff_integral m).2.1 q)).2,
    fun m i => norm_fr_el_le_one_of_mem_lat hTS hCS m (AddSubgroup.subset_closure ⟨i, rfl⟩),
    fun m i => (chart_R_top_mem_Ka_norm_le_one hSr hP.c1L7 hc ((hCS.frameCoeff_integral m).2.2.1 i)).2,
    fun m => norm_fr_el_le_one_of_mem_lat hTS hCS m hCS.exponents_mem_lattice.2.2.2.1, fun m => norm_fr_el_le_one_of_mem_lat hTS hCS m hM'L, fun m => norm_fr_el_le_one_of_mem_lat hTS hCS m h2M,
    fun A hAR hArep m => ?_⟩

  have h0sq : (0 : E) ∈ S.maxIdealSqSet CS.finalChart := ⟨0, by simp, zero_mem _⟩
  have huniq : ∀ (q : ChartParamIndex S) (v : ChartParamIndex S → E), (∀ q', v q' ∈ CS.finalChart) →
      TS.frameDeriv m (chartParam S CS.chart (TS.chartExponents CS.completionExponent) q) = ∑ q', v q' * chartParam S CS.chart (TS.chartExponents CS.completionExponent) q' →
      ∀ q', residueInKappa S.frame (S.residueEval (A m q q')) = residueInKappa S.frame (S.residueEval (v q')) := by
    intro q v hv he q'
    exact residueInKappa_ev_row_coeff_unique hSr hP hc hM (hAR m q) hv (hArep m q) (by rw [he, sub_self]; exact h0sq) q'
  have hr0 : residueInKappa S.frame (S.residueEval 0) = 0 := by rw [ExpansionFormula.eval_zero hSr]; exact residueInKappa_zero hk1 hk2

  have hsingle : ∀ (q : ChartParamIndex S) (g : E), g ∈ CS.finalChart →
      TS.frameDeriv m (chartParam S CS.chart (TS.chartExponents CS.completionExponent) q) = g * chartParam S CS.chart (TS.chartExponents CS.completionExponent) q →
      ∀ q', residueInKappa S.frame (S.residueEval (A m q q')) = if q' = q then residueInKappa S.frame (S.residueEval g) else 0 := by
    intro q g hg he q'
    have := huniq q (fun q' => if q' = q then g else 0) (fun q' => by split_ifs; exacts [hg, zero_mem _])
      (by rw [he]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]) q'
    rw [this]
    split_ifs
    · rfl
    · exact hr0
  have rowX : ∀ i q', residueInKappa S.frame (S.residueEval (A m (.inl i) q')) =
      if q' = .inl i then residueInKappa S.frame (TS.frame.logDerivOfMonomial S.frame m (CS.chart.exponent i)) else 0 := by
    intro i q'
    obtain ⟨g, hg, hge, hgr⟩ := frameDeriv_boundaryParam_row hTS hCS m i
    rw [hsingle (.inl i) g hg hge q', hgr]
  have rowL : ∀ (i : Fin S.numRoots) (l : Fin S.dim), (l : ℕ) = i → ∀ q', residueInKappa S.frame (S.residueEval (A m (.inr (.inr l)) q')) =
      if q' = .inr (.inr l) then
        residueInKappa S.frame (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame m) i - TS.frame.logDerivOfMonomial S.frame m (2 * CS.completionExponent)) else 0 := by
    intro i l hl q'
    obtain ⟨g, hg, hge, hgr⟩ := frameDeriv_omega_row_of_lt hTS hCS m i l hl
    rw [hsingle (.inr (.inr l)) g hg hge q', hgr]
  refine ⟨fun q q' hlt => ?_, fun q q' => ?_, fun q q' => ?_, fun q q' => ?_⟩
  ·
    rcases q with i | p | l
    · rw [rowX i q', if_neg]
      rintro rfl; exact absurd hlt (lt_irrefl _)
    · by_cases hp : p ∈ Set.range ι
      · obtain ⟨t, rfl⟩ := hp
        obtain ⟨v, hv, he, hvw, hvT, -⟩ := hz m t
        rw [huniq _ v hv he q']
        rcases q' with i' | p' | l'
        · rw [paramBlock_zeta] at hlt; exact absurd hlt (by show ¬ (1 < 0); omega)
        · by_cases hp' : p' ∈ Set.range ι
          · obtain ⟨t', rfl⟩ := hp'; rw [paramBlock_zeta, paramBlock_zeta] at hlt; exact absurd hlt (lt_irrefl _)
          · rw [hvT p' hp', hr0]
        · rw [hvw l', hr0]
      · rw [paramBlock_tower_of_not_mem_range hp] at hlt; exact absurd hlt (not_lt.2 (paramBlock_le_three ι q'))
    · by_cases hl : (l : ℕ) < S.numRoots
      · rw [rowL ⟨l, hl⟩ l rfl q', if_neg]
        rintro rfl; exact absurd hlt (lt_irrefl _)
      · have ha : (l : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l.isLt; omega
        obtain ⟨v, hv, he, hvT, -⟩ := frameDeriv_omega_row_of_le hTS hCS m ⟨(l : ℕ) - S.numRoots, ha⟩ l (by show (l : ℕ) = S.numRoots + ((l : ℕ) - S.numRoots); omega)
        rw [huniq (.inr (.inr l)) v hv he q']
        rw [paramBlock_omega, if_neg hl] at hlt
        rcases q' with i' | p' | l'
        · exact absurd hlt (by show ¬ (2 < 0); omega)
        · rw [hvT p', hr0]
        · rw [paramBlock_omega] at hlt; split_ifs at hlt <;> omega
  ·
    obtain ⟨x, rfl⟩ := E0.surjective q
    obtain ⟨x', rfl⟩ := E0.surjective q'
    simp only [Equiv.symm_apply_apply, E0.injective.eq_iff]
    rcases x with i | i
    · show residueInKappa S.frame (S.residueEval (A m (.inl i) (boundaryToBlockZero ι hre x').1)) = _
      rw [rowX i]
      rcases x' with i' | i'
      · show (if Sum.inl i' = (Sum.inl i : ChartParamIndex S) then _ else _) = _
        by_cases h : i' = i
        · subst h; simp
        · rw [if_neg (fun h' => h (Sum.inl.inj h')), if_neg (fun h' => h (Sum.inl.inj h').symm)]
      · show (if (Sum.inr (Sum.inr _) : ChartParamIndex S) = Sum.inl i then _ else _) = _
        rw [if_neg (by simp), if_neg (by simp)]
    · show residueInKappa S.frame (S.residueEval (A m (.inr (.inr ⟨i, lt_of_lt_of_le i.2 hre⟩)) (boundaryToBlockZero ι hre x').1)) = _
      rw [rowL i _ rfl]
      rcases x' with i' | i'
      · show (if (Sum.inl i' : ChartParamIndex S) = Sum.inr (Sum.inr _) then _ else _) = _
        rw [if_neg (by simp), if_neg (by simp)]
      · show (if (Sum.inr (Sum.inr ⟨i', lt_of_lt_of_le i'.2 hre⟩) : ChartParamIndex S) =
          Sum.inr (Sum.inr ⟨i, lt_of_lt_of_le i.2 hre⟩) then _ else _) = _
        by_cases h : i' = i
        · subst h; simp
        · have h1 : ¬ ((Sum.inr (Sum.inr ⟨i', lt_of_lt_of_le i'.2 hre⟩) : ChartParamIndex S) =
              Sum.inr (Sum.inr ⟨i, lt_of_lt_of_le i.2 hre⟩)) := by
            intro h'; apply h; simp only [Sum.inr.injEq, Fin.mk.injEq] at h'; exact Fin.ext h'
          rw [if_neg h1, if_neg (fun h' => h (Sum.inr.inj h').symm)]
  ·
    obtain ⟨t, rfl⟩ := E1.surjective q
    obtain ⟨t', rfl⟩ := E1.surjective q'
    simp only [Equiv.symm_apply_apply, E1.injective.eq_iff]
    obtain ⟨v, hv, he, -, -, hres⟩ := hz m t
    show residueInKappa S.frame (S.residueEval (A m (.inr (.inl (ι t))) (.inr (.inl (ι t'))))) = _
    rw [huniq _ v hv he, hres]
  ·
    obtain ⟨a, rfl⟩ := E2.surjective q
    obtain ⟨b, rfl⟩ := E2.surjective q'
    simp only [Equiv.symm_apply_apply, E2.injective.eq_iff]
    obtain ⟨v, hv, he, -, hres⟩ := frameDeriv_omega_row_of_le hTS hCS m a ⟨S.numRoots + a, by omega⟩ rfl
    show residueInKappa S.frame (S.residueEval (A m (.inr (.inr ⟨S.numRoots + a, by omega⟩)) (.inr (.inr ⟨S.numRoots + b, by omega⟩)))) = _
    rw [huniq (.inr (.inr ⟨S.numRoots + a, by omega⟩)) v hv he, hres b _ rfl]

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

theorem isStronglyGood_closedPoint {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] : Statement.FrameSpanIsSG (k := k) (Ω := Ω) (E := E) :=
  isStronglyGood_closedPoint_of_residueMatrix frameDerivationExpansion_holds (residueMatrixCombinationNotNilpotent_of_chartRowsBlockOrder chartRowsForSimplicityBlockOrder)

end Foliation.AllRanks.Local.TerminalCase
