import Foliation.AllRanks.Local.RuleLists.DerivationExpansionBound
import Foliation.AllRanks.Local.GradedData.GradedDataStatements

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal StrictHenselianSetting Foliation.Statement Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase
open CodimOne.CurvesInputs

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem derivCoordCoeff_mem_Osh (hS : IsGradedStandard S) {X : Derivation k E E} (hX : InHenselLogDerivations S X) (p : S.CoordIndex) : Statement.derivCoordCoeff S X p ∈ S.strictHenselization := by
  obtain ⟨s, hs, X', hX', rfl⟩ := hX
  have h' := hS.toIsStandardRings.kummerNormalization_le (RuleLists.ExpansionFormula.derivCoordCoeff_mem_Osharp hS.toIsStandardRings hX' p)
  have e : Statement.derivCoordCoeff S (s • X') p = s * Statement.derivCoordCoeff S X' p := by
    rcases p with i | j | q
    · show (s • X') (S.monomialCoordLift i) / S.monomialCoordLift i = s * (X' (S.monomialCoordLift i) / S.monomialCoordLift i)
      rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    · show (s • X') (S.transcendentalCoordLift j) = s * X' (S.transcendentalCoordLift j)
      rw [Derivation.smul_apply, smul_eq_mul]
    · show (s • X') (S.towerCoordLift q) = s * X' (S.towerCoordLift q)
      rw [Derivation.smul_apply, smul_eq_mul]
  rw [e]; exact S.strictHenselization.mul_mem hs h'

theorem mem_divisibleValueGroup_of_mem_chartLat {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : ∀ γ ∈ c.lattice, γ ∈ divisibleValueGroup S.residueField := by
  intro γ hγ
  have : c.lattice ≤ (divisibleValueGroup S.residueField).toAddSubgroup :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
  exact this hγ

theorem half_mem_divisibleValueGroup' {K : IntermediateField k Ω} {M : ℝ} (hM : M ∈ divisibleValueGroup K) : M / 2 ∈ divisibleValueGroup K := by
  have e : M / 2 = ((1 / 2 : ℚ) : ℚ) • M := by rw [Rat.smul_def]; push_cast; ring
  rw [e]; exact (divisibleValueGroup K).smul_mem _ hM

theorem chartExpansionGeneralExponents : ChartExpansionGeneralExponents (k := k) (Ω := Ω) (E := E) := by
  intro S hS X hX fpc aij Bco eli elll hE C M0 Cq c M Mv hMi hCh h1 h2 h3
  obtain ⟨hc, hCq, hReq, hCG, -, -, -, hMG, -, -, -, -, -, -, hEpCT, -, hEpq, hMv, hlist⟩ := hCh
  have hF := hS.toIsStandardRings.frame_standard.2
  have hCTG : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc
  have hMvG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField := fun i => mem_divisibleValueGroup_of_mem_chartLat hc _ (hMv i).1
  have hM2 := half_mem_divisibleValueGroup' hMG
  refine RuleLists.memMonomialMulLogDerivations_sub_principalPart_of_mem_Osh hS.toIsStandardRings X (derivCoordCoeff_mem_Osh hS hX) hE hc hCq hReq hCG hEpCT hEpq (fun i => (hMv i).1) hlist
    (sub_mem (sub_mem hM2 hCG) hCTG) ?_
  rintro Nr (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, l, hi, hl, rfl⟩) | ⟨l, l', l'', hl, hl', hl'', rfl⟩)
  · convert h1 j using 2; ring
  · have e := hF.valuePow_add (Mv j - M / 2) (sub_mem (hMvG j) hM2) (S.centreBound Cq c.dataPairs) hCTG
    convert (c.stageRing 0).mul_mem (h1 j) hEpCT using 1
    rw [← e]; congr 1; ring
  · convert h2 l hl using 2; rw [hMi i hi]; ring
  · convert h3 l l' l'' hl hl' hl'' using 2; ring

theorem chartExpansionHalfExponents : ChartExpansionHalfExponents (k := k) (Ω := Ω) (E := E) := by
  intro S hS X hX fpc aij Bco eli elll hE C M0 Cq c M' lam' hCh h1 h2 h3
  refine chartExpansionGeneralExponents S hS X hX fpc aij Bco eli elll hE C M0 Cq c M' _ (fun i hi => if_pos hi) hCh h1
    (fun l hl => ?_) (fun l l' l'' hl hl' hl'' => ?_)
  · convert h2 l hl using 2
    rw [if_neg (not_lt.2 hl)]; ring
  · convert h3 l l' l'' hl hl' hl'' using 2
    rw [if_neg (not_lt.2 hl), if_neg (not_lt.2 hl'), if_neg (not_lt.2 hl'')]; ring

theorem chartExpansionLinearExponents : ChartExpansionLinearExponents (k := k) (Ω := Ω) (E := E) := by
  intro S hS X hX fpc aij Bco eli elll hE C M0 Cq c pos s0 M hCh
  obtain ⟨hc, hCq, hReq, hCG, -, -, -, hs0G, hMG, -, -, -, -, hML, hs0L, hEp1, hpos, hlist⟩ := hCh
  have hF := hS.toIsStandardRings.frame_standard.2
  have hCTG : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc
  have hEpCT : S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 := hEp1 _ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have hxs : S.frame.valuePow |s0| ∈ c.stageRing 0 := hEp1 _ (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  have hxM : S.frame.valuePow M ∈ c.stageRing 0 := hEp1 _ (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  have hEpq : ∀ p : S.extendedTower.Index, S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)) ∈ c.stageRing 0 :=
    fun p => hEp1 _ (Or.inl (Or.inr ⟨p, Or.inr rfl⟩))
  have habs : |s0| ∈ divisibleValueGroup S.residueField := by
    rcases abs_choice s0 with h | h <;> rw [h]
    · exact hs0G
    · exact neg_mem hs0G
  have hMvL : ∀ i, blockExponents S pos s0 M i ∈ c.lattice := by
    intro i
    unfold blockExponents
    split_ifs
    · rw [two_mul]; exact add_mem hML hML
    · rw [← nsmul_eq_mul]; exact add_mem hML (nsmul_mem hs0L _)
  have hn : ∀ n : ℕ, S.frame.valuePow ((n : ℝ) * |s0|) ∈ c.stageRing 0 := fun n => by
    rw [← nsmul_eq_mul, xpow_nsmul hF habs]; exact pow_mem hxs n
  have hzG : ∀ z : ℤ, (z : ℝ) * s0 + 2 * (S.dim : ℝ) * |s0| ∈ divisibleValueGroup S.residueField := by
    intro z
    have e : (z : ℝ) * s0 + 2 * (S.dim : ℝ) * |s0| = z • s0 + (2 * S.dim) • |s0| := by
      rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
    rw [e]; exact add_mem (zsmul_mem hs0G _) (nsmul_mem habs _)
  have hz : ∀ z : ℤ, -(2 * (S.dim : ℤ)) ≤ z → z ≤ 2 * (S.dim : ℤ) →
      S.frame.valuePow ((z : ℝ) * s0 + 2 * (S.dim : ℝ) * |s0|) ∈ c.stageRing 0 := by
    intro z hz1 hz2
    rcases abs_choice s0 with h | h
    · have h0 : (0 : ℤ) ≤ 2 * S.dim + z := by omega
      have hc' : (((2 * (S.dim : ℤ) + z).toNat : ℕ) : ℝ) = 2 * (S.dim : ℝ) + z := by
        have := Int.toNat_of_nonneg h0
        exact_mod_cast this
      have e : (z : ℝ) * s0 + 2 * (S.dim : ℝ) * |s0| = (((2 * (S.dim : ℤ) + z).toNat : ℕ) : ℝ) * |s0| := by
        rw [hc', h]; ring
      rw [e]; exact hn _
    · have h0 : (0 : ℤ) ≤ 2 * S.dim - z := by omega
      have hc' : (((2 * (S.dim : ℤ) - z).toNat : ℕ) : ℝ) = 2 * (S.dim : ℝ) - z := by
        have := Int.toNat_of_nonneg h0
        exact_mod_cast this
      have e : (z : ℝ) * s0 + 2 * (S.dim : ℝ) * |s0| = (((2 * (S.dim : ℤ) - z).toNat : ℕ) : ℝ) * |s0| := by
        rw [hc', h]; ring
      rw [e]; exact hn _
  have hadd : ∀ {a b : ℝ}, a ∈ divisibleValueGroup S.residueField → b ∈ divisibleValueGroup S.residueField → S.frame.valuePow a ∈ c.stageRing 0 → S.frame.valuePow b ∈ c.stageRing 0 →
      S.frame.valuePow (a + b) ∈ c.stageRing 0 := by
    intro a b ha hb hxa hxb
    rw [hF.valuePow_add a ha b hb]; exact (c.stageRing 0).mul_mem hxa hxb
  have hNG : M - S.errorExponent C (S.centreBound Cq c.dataPairs) s0 ∈ divisibleValueGroup S.residueField := by
    unfold errorExponent
    have e : 2 * (S.dim : ℝ) * |s0| = (2 * S.dim) • |s0| := by rw [nsmul_eq_mul]; push_cast; ring
    rw [e]; exact sub_mem hMG (add_mem (add_mem hCG hCTG) (nsmul_mem habs _))
  have hposI : ∀ l, (pos l : ℤ) < S.dim := fun l => by have := hpos l; omega
  refine RuleLists.memMonomialMulLogDerivations_sub_principalPart_of_mem_Osh hS.toIsStandardRings X (derivCoordCoeff_mem_Osh hS hX) hE hc hCq hReq hCG hEpCT hEpq hMvL hlist hNG ?_
  rintro Nr (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, l, hi, hl, rfl⟩) | ⟨l, l', l'', hl, hl', hl'', rfl⟩)
  · by_cases hj : (j : ℕ) < S.numRoots
    · have := hz 0 (by omega) (by omega)
      convert hadd hMG (hzG 0) hxM this using 2
      unfold blockExponents errorExponent; rw [if_pos hj]; push_cast; ring
    · have := hz (pos j) (by have := hposI j; omega) (by have := hposI j; omega)
      convert this using 2
      unfold blockExponents errorExponent; rw [if_neg hj]; push_cast; ring
  · by_cases hj : (j : ℕ) < S.numRoots
    · have := hz 0 (by omega) (by omega)
      convert hadd (add_mem hMG hCTG) (hzG 0) (hadd hMG hCTG hxM hEpCT) this using 2
      unfold blockExponents errorExponent; rw [if_pos hj]; push_cast; ring
    · have := hz (pos j) (by have := hposI j; omega) (by have := hposI j; omega)
      convert hadd hCTG (hzG _) hEpCT this using 2
      unfold blockExponents errorExponent; rw [if_neg hj]; push_cast; ring
  · have := hz (-(pos l : ℤ)) (by have := hposI l; omega) (by have := hposI l; omega)
    convert hadd hCTG (hzG _) hEpCT this using 2
    unfold blockExponents errorExponent; rw [if_pos hi, if_neg (not_lt.2 hl)]; push_cast; ring
  · have := hz ((pos l' : ℤ) + pos l'' - pos l)
      (by have := hposI l; have := hposI l'; have := hposI l''; omega)
      (by have := hposI l; have := hposI l'; have := hposI l''; omega)
    convert hadd hCTG (hzG _) hEpCT this using 2
    unfold blockExponents errorExponent
    rw [if_neg (not_lt.2 hl), if_neg (not_lt.2 hl'), if_neg (not_lt.2 hl'')]; push_cast; ring

end Foliation.AllRanks.Local.GradedData
