import Foliation.Curves.LocalToGlobal.HenselChartRing

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

theorem one_sub_mem_addSubmonoidClosure {r n : ℕ} (gam : Fin r → ℝ) (hind : LinearIndependent ℤ gam) (e : Fin n → ℝ)
    (he : ∀ j, e j ∈ AddSubmonoid.closure (Set.range gam))
    (h1 : 1 - ∑ j, e j ∈ AddSubmonoid.closure (Set.range gam))
    (hspan : ∀ i, gam i ∈ Submodule.span ℚ (Set.range e)) (i : Fin r) :
    1 - gam i ∈ AddSubmonoid.closure (Set.range gam) := by
  classical
  have hQ : LinearIndependent ℚ gam := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hind
  obtain ⟨n0, hn0⟩ := (AddSubmonoid.mem_closure_range_iff_of_fintype).1 h1
  choose nj hnj using fun j => (AddSubmonoid.mem_closure_range_iff_of_fintype).1 (he j)
  set m : Fin r → ℕ := fun l => n0 l + ∑ j, nj j l with hm
  have hone : (1 : ℝ) = ∑ l, m l • gam l := by
    have e1 : (1 : ℝ) = (1 - ∑ j, e j) + ∑ j, e j := by ring
    rw [e1, hn0]
    simp_rw [hnj]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hm]; simp only
    rw [add_smul, Finset.sum_smul]
  by_cases hmi : 1 ≤ m i
  · have hsplit : (1 : ℝ) - gam i = (m i - 1) • gam i + ∑ l ∈ Finset.univ.erase i, m l • gam l := by
      rw [hone, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : m i • gam i = (m i - 1) • gam i + gam i := by
        rw [← succ_nsmul, Nat.sub_add_cancel hmi]
      rw [this]; ring
    rw [hsplit]
    refine AddSubmonoid.add_mem _ (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _) ?_
    exact AddSubmonoid.sum_mem _ (fun l _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self l)) _)
  · exfalso
    have hmi0 : m i = 0 := by omega
    have hz : ∀ j, nj j i = 0 := by
      intro j
      have : ∑ j, nj j i = 0 := by
        have := hmi0; rw [hm] at this; simp only at this; omega
      exact (Finset.sum_eq_zero_iff.1 this) j (Finset.mem_univ j)
    have hsub : Set.range e ⊆ Submodule.span ℚ (gam '' {l | l ≠ i}) := by
      rintro _ ⟨j, rfl⟩
      rw [hnj j]
      refine Submodule.sum_mem _ (fun l _ => ?_)
      by_cases hl : l = i
      · subst hl; rw [hz j, zero_smul]; exact Submodule.zero_mem _
      · exact nsmul_mem (Submodule.subset_span (Set.mem_image_of_mem gam (show l ∈ {l | l ≠ i} from hl))) _
    have : gam i ∈ Submodule.span ℚ (gam '' {l | l ≠ i}) :=
      (Submodule.span_le.2 hsub) (hspan i)
    exact hQ.notMem_span_image (s := {l | l ≠ i}) (by simp) this

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem valuation_frameCoord_mem_divisibleValueGroup (hS : S.IsStandard) (j : Fin S.frame.valueRank) : addValReal (S.frame.valueCoord j) ∈ divisibleValueGroup S.residueField :=
  Submodule.subset_span ⟨S.frame.valueCoord j, ⟨hS.frame_standard.2.valueCoord_mem j, hS.frame_standard.2.valueCoord_ne_zero j⟩, rfl⟩

theorem abs_div_natCast_mem (G : Submodule ℚ ℝ) {v : ℝ} (hv : v ∈ G) (N : ℕ) : |v| / (N : ℝ) ∈ G := by
  have e : |v| / (N : ℝ) = ((N : ℚ)⁻¹ : ℚ) • |v| := by rw [Rat.smul_def]; push_cast; ring
  rw [e]
  refine G.smul_mem _ ?_
  rcases abs_choice v with h | h <;> rw [h]
  · exact hv
  · exact G.neg_mem hv

theorem lat_subset_divisibleValueGroup {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) : ∀ γ ∈ c.lattice, γ ∈ divisibleValueGroup S.residueField := by
  intro γ hγ
  have : c.lattice ≤ (divisibleValueGroup S.residueField).toAddSubgroup :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
  exact this hγ

theorem xpow_one_sub_gam_mem_towerRingZero (hS : S.IsStandard) (h5 : BaseMonomialMembership S.residueField S.frame) {Ch : ExpansionChoices S} (hOK : Ch.IsValid)
    {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ} (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) (i : Fin S.frame.valueRank) :
    S.frame.valuePow (1 - c.exponent i) ∈ c.stageRing 0 := by
  have hc : c.IsTowerChart := hMB.1
  have hEp := hMB.2.2.2.2.2.2.2
  have h1Q : (1 : ℝ) ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc 1 hMB.2.2.2.2.2.2.1.2.2.2.2.2.2
  have hmon := h5 c.toBaseChart hc.isBaseChart
  set e : Fin S.frame.valueRank → ℝ := fun j => |addValReal (S.frame.valueCoord j)| / Ch.monomialValuationBound with he
  have heQ : ∀ j, e j ∈ divisibleValueGroup S.residueField := fun j => abs_div_natCast_mem _ (valuation_frameCoord_mem_divisibleValueGroup hS j) _
  have he1 : ∀ j, e j ∈ AddSubmonoid.closure (Set.range c.exponent) := fun j =>
    ((hmon (e j) (heQ j)).1).1 (hEp _ (abs_valuation_frameCoord_div_mem_baseChartExponents j))
  have h1e : 1 - ∑ j, e j ∈ AddSubmonoid.closure (Set.range c.exponent) :=
    ((hmon _ ((divisibleValueGroup S.residueField).sub_mem h1Q (Submodule.sum_mem _ (fun j _ => heQ j)))).1).1 (hEp _ one_sub_sum_abs_valuation_div_mem_baseChartExponents)
  have hspan : ∀ l, c.exponent l ∈ Submodule.span ℚ (Set.range e) := by
    intro l
    have h := hS.frame_standard.2.valueCoord_span (c.exponent l) (hc.isBaseChart.exponent_mem l)
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨j, rfl⟩
    have hMx : (Ch.monomialValuationBound : ℝ) ≠ 0 := by exact_mod_cast hOK.monomialValuationBound_spec.1.ne'
    have hej : e j ∈ Submodule.span ℚ (Set.range e) := Submodule.subset_span ⟨j, rfl⟩
    have hsm : (Ch.monomialValuationBound : ℚ) • e j ∈ Submodule.span ℚ (Set.range e) := Submodule.smul_mem _ _ hej
    have e2 : (Ch.monomialValuationBound : ℚ) • e j = |addValReal (S.frame.valueCoord j)| := by
      rw [Rat.smul_def, he]; push_cast; field_simp
    rw [e2] at hsm
    rcases abs_choice (addValReal (S.frame.valueCoord j)) with h | h
    · rw [h] at hsm; exact hsm
    · rw [h] at hsm; simpa using Submodule.neg_mem _ hsm
  have hmem := one_sub_mem_addSubmonoidClosure c.exponent hc.isBaseChart.exponent_linearIndependent e he1 h1e hspan i
  exact ((hmon _ ((divisibleValueGroup S.residueField).sub_mem h1Q (hc.isBaseChart.exponent_mem i))).1).2 hmem

end

end Foliation.Curves.LocalToGlobal
