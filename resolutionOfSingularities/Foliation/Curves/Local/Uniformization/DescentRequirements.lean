import Foliation.Curves.Local.Uniformization.EnlargeResidueField
import Foliation.Curves.Local.Derivations.FrameTowerBasics
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

open scoped NNReal

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization

section Defs

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

structure ChartRequirements (T : BlockTower Ω) where
  ringElems : ℕ → (T.Index → Ω × ℝ) → Finset Ω
  latticeExps : ℕ → (T.Index → Ω × ℝ) → Finset ℝ
  maxIdealExps : ℕ → (T.Index → Ω × ℝ) → Finset ℝ
  residueConsts : ℕ → (T.Index → Ω × ℝ) → Finset Ω

namespace ChartRequirements

variable {T : BlockTower Ω}

def WellFormed (F : MonomialFrame K) (ρ : ChartRequirements T) : Prop :=
  (∀ j, DependsOnlyAbove j (ρ.ringElems j) ∧ DependsOnlyAbove j (ρ.latticeExps j) ∧ DependsOnlyAbove j (ρ.maxIdealExps j) ∧ DependsOnlyAbove j (ρ.residueConsts j)) ∧
  (∀ j d, (↑(ρ.ringElems j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j)) ∧
  (∀ j d, ∀ e ∈ ρ.latticeExps j d, e ∈ divisibleValueGroup K) ∧
  (∀ j d, ∀ e ∈ ρ.maxIdealExps j d, e ∈ divisibleValueGroup K ∧ 0 < e) ∧
  (∀ j d, (↑(ρ.residueConsts j d) : Set Ω) ⊆ residueCoordAlgClosure F)

def SatisfiedBy {F : MonomialFrame K} (c : TowerChart F T) (ρ : ChartRequirements T) : Prop :=
  MeetsRequirements c ρ.ringElems ρ.latticeExps ρ.maxIdealExps ρ.residueConsts

open Classical in

noncomputable def union (ρ ρ' : ChartRequirements T) : ChartRequirements T where
  ringElems j d := ρ.ringElems j d ∪ ρ'.ringElems j d
  latticeExps j d := ρ.latticeExps j d ∪ ρ'.latticeExps j d
  maxIdealExps j d := ρ.maxIdealExps j d ∪ ρ'.maxIdealExps j d
  residueConsts j d := ρ.residueConsts j d ∪ ρ'.residueConsts j d

end ChartRequirements

def fieldOfCoordsBelow (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k
    (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ {v | ∃ p : T.Index, p.1.val < j ∧ T.elemAt p = v})

open Classical in

noncomputable def conjugates (E : IntermediateField k Ω) (a : Ω) : Finset Ω :=
  ((minpoly E a).map (algebraMap E Ω)).roots.toFinset

noncomputable def monomialUnitWitnesses (F : MonomialFrame K) (h : Ω) : Finset Ω :=
  open Classical in {F.valuePow (-addValReal h) * h, F.valuePow (addValReal h) * h⁻¹}

noncomputable def absNonzeroExp (γ : ℝ) : Finset ℝ := open Classical in if γ = 0 then ∅ else {|γ|}

variable {T : BlockTower Ω}

open Classical in

noncomputable def centreConjugatePairs (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) (d : T.Index → Ω × ℝ) :
    Finset (T.Index × Ω) :=
  (Finset.univ.filter fun p : T.Index => p.1.val = j ∧ (d p).1 ∈ T.stageField F j ∧ (d p).2 ∈ divisibleValueGroup K).biUnion
    fun p => ((conjugates (fieldOfCoordsBelow F T j) (d p).1).erase (d p).1).image fun a' => (p, a')

open Classical in

noncomputable def centreDiffRequirements (F : MonomialFrame K) (T : BlockTower Ω) : ChartRequirements T where
  ringElems j d := (centreConjugatePairs F T j d).biUnion fun pa => monomialUnitWitnesses F ((d pa.1).1 - pa.2)
  latticeExps j d := (centreConjugatePairs F T j d).biUnion fun pa =>
              {addValReal ((d pa.1).1 - pa.2), addValReal ((d pa.1).1 - pa.2) - (d pa.1).2}
  maxIdealExps j d := (centreConjugatePairs F T j d).biUnion fun pa =>
              absNonzeroExp (addValReal ((d pa.1).1 - pa.2)) ∪ absNonzeroExp (addValReal ((d pa.1).1 - pa.2) - (d pa.1).2)
  residueConsts _ _ := ∅

open Classical in

noncomputable def generatorRequirements (T : BlockTower Ω) (G : Finset Ω) : ChartRequirements T where
  ringElems j _ := if j = T.numBlocks then G else ∅
  latticeExps _ _ := ∅
  maxIdealExps _ _ := ∅
  residueConsts _ _ := ∅

open Classical in

noncomputable def monomialUnitRequirements (F : MonomialFrame K) (T : BlockTower Ω) (Φ : Finset Ω) : ChartRequirements T where
  ringElems j _ := if j = T.numBlocks then Φ.biUnion (monomialUnitWitnesses F) else ∅
  latticeExps j _ := if j = T.numBlocks then Φ.image addValReal else ∅
  maxIdealExps j _ := if j = T.numBlocks then Φ.biUnion (fun φ => absNonzeroExp (addValReal φ)) else ∅
  residueConsts _ _ := ∅

open Classical in

noncomputable def latticeExpRequirements (T : BlockTower Ω) (gam : (T.Index → Ω × ℝ) → ℝ) : ChartRequirements T where
  ringElems _ _ := ∅
  latticeExps j d := if j = 0 then
                ((if gam d ∈ divisibleValueGroup K then {gam d} else ∅) ∪
                  (Finset.univ.filter fun p : T.Index => (d p).2 ∈ divisibleValueGroup K).image fun p => (d p).2)
              else ∅
  maxIdealExps _ _ := ∅
  residueConsts _ _ := ∅

noncomputable def latticeAndMonomialRequirements (F : MonomialFrame K) (T : BlockTower Ω) (gam : (T.Index → Ω × ℝ) → ℝ) (ast : Ω) :
    ChartRequirements T :=
  open Classical in (latticeExpRequirements (K := K) T gam).union (monomialUnitRequirements F T {ast})

noncomputable def descentUnitRequirements (F : MonomialFrame K) (T : BlockTower Ω) (Φ : Finset Ω) : ChartRequirements T := monomialUnitRequirements F T Φ

noncomputable def descentRequirements (F : MonomialFrame K) (T : BlockTower Ω) (G : Finset Ω)
    (gam : (T.Index → Ω × ℝ) → ℝ) (ast : Ω) (Φ : Finset Ω) : ChartRequirements T :=
  ((centreDiffRequirements F T).union (generatorRequirements T G)).union ((latticeAndMonomialRequirements F T gam ast).union (descentUnitRequirements F T Φ))

noncomputable def coordValueSubgroup (F : MonomialFrame K) : AddSubgroup ℝ := AddSubgroup.closure (Set.range fun i => addValReal (F.valueCoord i))

noncomputable def coordLatticeIndex {F : MonomialFrame K} (c : TowerChart F T) : ℕ := (coordValueSubgroup F).relIndex c.lattice

def HasCoordIndexRootsOfUnity {F : MonomialFrame K} (c : TowerChart F T) : Prop := ∀ ζ : Ω, ζ ^ coordLatticeIndex c = 1 → ζ ∈ c.residueField

end Defs

section Helpers

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem norm_eq_exp_neg_addValReal {a : Ω} (ha : a ≠ 0) : ‖a‖ = Real.exp (-addValReal a) := by
  unfold addValReal; rw [neg_neg, Real.exp_log (norm_pos_iff.2 ha)]

theorem addValReal_mul {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : addValReal (a * b) = addValReal a + addValReal b := by
  unfold addValReal; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]; ring

theorem norm_xpow (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ‖F.valuePow γ‖ = Real.exp (-γ) := by
  rw [norm_eq_exp_neg_addValReal (hF.valuePow_ne_zero γ hγ), hF.addValReal_valuePow γ hγ]

theorem abs_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : |γ| ∈ divisibleValueGroup K := by
  rcases abs_choice γ with h | h <;> rw [h]
  · exact hγ
  · exact neg_mem hγ

theorem xpow_add (hF : F.IsMonomialFrame) {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hδ : δ ∈ divisibleValueGroup K) :
    F.valuePow γ * F.valuePow δ = F.valuePow (γ + δ) := (hF.valuePow_add γ hγ δ hδ).symm

theorem xpow_zero_of_isMonomialFrame (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := xpow_zero hF

theorem xpow_neg_mul_self (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    F.valuePow (-γ) * F.valuePow γ = 1 := by
  rw [xpow_add hF (neg_mem hγ) hγ, neg_add_cancel, xpow_zero hF]

theorem mem_absNonzeroExp {γ e : ℝ} : e ∈ absNonzeroExp γ ↔ γ ≠ 0 ∧ e = |γ| := by
  unfold absNonzeroExp
  split_ifs with h <;> simp [h]

theorem absNonzeroExp_pos_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ∀ e ∈ absNonzeroExp γ, e ∈ divisibleValueGroup K ∧ 0 < e := by
  intro e he
  obtain ⟨h0, rfl⟩ := mem_absNonzeroExp.1 he
  exact ⟨abs_mem_divisibleValueGroup hγ, abs_pos.2 h0⟩

theorem xpow_abs_mem_of_forall_absNonzeroExp (hF : F.IsMonomialFrame) {c : TowerChart F T} {γ : ℝ}
    (h : ∀ e ∈ absNonzeroExp γ, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) : F.valuePow |γ| ∈ c.stageRing 0 := by
  by_cases h0 : γ = 0
  · rw [h0, abs_zero, xpow_zero hF]; exact (c.stageRing 0).one_mem
  · exact (h |γ| (mem_absNonzeroExp.2 ⟨h0, rfl⟩)).1

theorem mem_monomialUnitWitnesses {φ x : Ω} : x ∈ monomialUnitWitnesses F φ ↔ x = F.valuePow (-addValReal φ) * φ ∨ x = F.valuePow (addValReal φ) * φ⁻¹ := by
  unfold monomialUnitWitnesses; simp

theorem monomialUnitWitnesses_subset_normLeOneIn (hF : F.IsMonomialFrame) {L : IntermediateField k Ω} (hL0 : frameFieldAlgClosure F ≤ L) {φ : Ω}
    (hφ : φ ≠ 0) (hφL : φ ∈ L) (hγ : addValReal φ ∈ divisibleValueGroup K) : (↑(monomialUnitWitnesses F φ) : Set Ω) ⊆ normLeOneIn L := by
  intro x hx
  rcases mem_monomialUnitWitnesses.1 hx with rfl | rfl
  · refine ⟨L.mul_mem (hL0 (xpow_mem_frameFieldAlgClosure hF (neg_mem hγ))) hφL, ?_⟩
    rw [norm_mul, norm_xpow hF (neg_mem hγ), norm_eq_exp_neg_addValReal hφ, ← Real.exp_add]; simp
  · refine ⟨L.mul_mem (hL0 (xpow_mem_frameFieldAlgClosure hF hγ)) (L.inv_mem hφL), ?_⟩
    rw [norm_mul, norm_xpow hF hγ, norm_inv, norm_eq_exp_neg_addValReal hφ, ← Real.exp_neg, ← Real.exp_add]; simp

theorem mem_centreConjugatePairs {j : ℕ} {d : T.Index → Ω × ℝ} {pa : T.Index × Ω} :
    pa ∈ centreConjugatePairs F T j d ↔ pa.1.1.val = j ∧ (d pa.1).1 ∈ T.stageField F j ∧ (d pa.1).2 ∈ divisibleValueGroup K ∧
      pa.2 ∈ conjugates (fieldOfCoordsBelow F T j) (d pa.1).1 ∧ pa.2 ≠ (d pa.1).1 := by
  obtain ⟨p, a'⟩ := pa
  simp only [centreConjugatePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨q, ⟨hq1, hq2, hq3⟩, b, ⟨hb1, hb2⟩, rfl, rfl⟩
    exact ⟨hq1, hq2, hq3, hb2, hb1⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨p, ⟨h1, h2, h3⟩, a', ⟨h5, h4⟩, rfl, rfl⟩

theorem centreConjugatePairs_congr {j : ℕ} {d d' : T.Index → Ω × ℝ} (h : ∀ p : T.Index, j ≤ p.1.val → d p = d' p) :
    centreConjugatePairs F T j d = centreConjugatePairs F T j d' := by
  ext ⟨p, a'⟩
  simp only [mem_centreConjugatePairs]
  by_cases h1 : p.1.val = j
  · rw [h p h1.ge]
  · simp [h1]

end Helpers

section Helpers2

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

open Classical in
theorem monomialUnitRequirements_ringElems (Φ : Finset Ω) (j : ℕ) (d : T.Index → Ω × ℝ) :
    (monomialUnitRequirements F T Φ).ringElems j d = if j = T.numBlocks then Φ.biUnion (monomialUnitWitnesses F) else ∅ := rfl

open Classical in
theorem monomialUnitRequirements_latticeExps (Φ : Finset Ω) (j : ℕ) (d : T.Index → Ω × ℝ) :
    (monomialUnitRequirements F T Φ).latticeExps j d = if j = T.numBlocks then Φ.image addValReal else ∅ := rfl

open Classical in
theorem monomialUnitRequirements_maxIdealExps (Φ : Finset Ω) (j : ℕ) (d : T.Index → Ω × ℝ) :
    (monomialUnitRequirements F T Φ).maxIdealExps j d = if j = T.numBlocks then Φ.biUnion (fun φ => absNonzeroExp (addValReal φ)) else ∅ := rfl

open Classical in
theorem generatorRequirements_ringElems (G : Finset Ω) (j : ℕ) (d : T.Index → Ω × ℝ) :
    (generatorRequirements T G).ringElems j d = if j = T.numBlocks then G else ∅ := rfl

open Classical in
theorem latticeExpRequirements_latticeExps (gam : (T.Index → Ω × ℝ) → ℝ) (j : ℕ) (d : T.Index → Ω × ℝ) :
    (latticeExpRequirements (K := K) T gam).latticeExps j d = if j = 0 then
      ((if gam d ∈ divisibleValueGroup K then {gam d} else ∅) ∪
        (Finset.univ.filter fun p : T.Index => (d p).2 ∈ divisibleValueGroup K).image fun p => (d p).2)
    else ∅ := rfl

theorem exists_nsmul_mem_coordValueSubgroup (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    ∃ m : ℕ, 0 < m ∧ m • γ ∈ coordValueSubgroup F := by
  have hs := hF.valueCoord_span γ hγ
  clear hγ
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_pos, by rw [one_smul]; exact AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, hm1, h1⟩ := hx
    obtain ⟨m2, hm2, h2⟩ := hy
    refine ⟨m1 * m2, Nat.mul_pos hm1 hm2, ?_⟩
    have e : (m1 * m2) • (x + y) = m2 • (m1 • x) + m1 • (m2 • y) := by
      simp only [nsmul_eq_mul]; push_cast; ring
    rw [e]
    exact add_mem (nsmul_mem h1 m2) (nsmul_mem h2 m1)
  | smul a x _ hx =>
    obtain ⟨m, hm, h⟩ := hx
    refine ⟨a.den * m, Nat.mul_pos a.den_pos hm, ?_⟩
    have e : (a.den * m) • (a • x) = a.num • (m • x) := by
      have h0 := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num a)
      push_cast at h0
      rw [Rat.smul_def, nsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
      push_cast
      linear_combination ((m : ℝ) * x) * h0
    rw [e]
    exact zsmul_mem h _

theorem mem_divisibleValueGroup_of_mem_lat {c : TowerChart F T} (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ c.lattice) : γ ∈ divisibleValueGroup K := by
  have : c.lattice ≤ (divisibleValueGroup K).toAddSubgroup :=
    (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 hc.isBaseChart.exponent_mem)
  exact this hγ

end Helpers2

section Main

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace ChartRequirements

theorem wellFormed_union {ρ ρ' : ChartRequirements T} (h : ρ.WellFormed F) (h' : ρ'.WellFormed F) : (ρ.union ρ').WellFormed F := by
  classical
  obtain ⟨hd, hr, he, hep, hcs⟩ := h
  obtain ⟨hd', hr', he', hep', hcs'⟩ := h'
  refine ⟨fun j => ⟨fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => ?_⟩,
    fun j d => ?_, fun j d e he0 => ?_, fun j d e he0 => ?_, fun j d => ?_⟩
  · dsimp only [union]; rw [(hd j).1 d d' hdd, (hd' j).1 d d' hdd]
  · dsimp only [union]; rw [(hd j).2.1 d d' hdd, (hd' j).2.1 d d' hdd]
  · dsimp only [union]; rw [(hd j).2.2.1 d d' hdd, (hd' j).2.2.1 d d' hdd]
  · dsimp only [union]; rw [(hd j).2.2.2 d d' hdd, (hd' j).2.2.2 d d' hdd]
  · dsimp only [union]; rw [Finset.coe_union]; exact Set.union_subset (hr j d) (hr' j d)
  · dsimp only [union] at he0
    rcases Finset.mem_union.1 he0 with h0 | h0
    exacts [he j d e h0, he' j d e h0]
  · dsimp only [union] at he0
    rcases Finset.mem_union.1 he0 with h0 | h0
    exacts [hep j d e h0, hep' j d e h0]
  · dsimp only [union]; rw [Finset.coe_union]; exact Set.union_subset (hcs j d) (hcs' j d)

theorem satisfiedBy_union_iff (c : TowerChart F T) (ρ ρ' : ChartRequirements T) :
    (ρ.union ρ').SatisfiedBy c ↔ ρ.SatisfiedBy c ∧ ρ'.SatisfiedBy c := by
  classical
  unfold SatisfiedBy MeetsRequirements
  dsimp only [union]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h j hj
      refine ⟨fun x hx => h1 (Finset.mem_union_left _ hx), fun e he => h2 e (Finset.mem_union_left _ he),
        fun e he => h3 e (Finset.mem_union_left _ he), fun x hx => h4 (Finset.mem_union_left _ hx)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := h j hj
      refine ⟨fun x hx => h1 (Finset.mem_union_right _ hx), fun e he => h2 e (Finset.mem_union_right _ he),
        fun e he => h3 e (Finset.mem_union_right _ he), fun x hx => h4 (Finset.mem_union_right _ hx)⟩
  · rintro ⟨h, h'⟩ j hj
    obtain ⟨h1, h2, h3, h4⟩ := h j hj
    obtain ⟨h1', h2', h3', h4'⟩ := h' j hj
    refine ⟨fun x hx => ?_, fun e he => ?_, fun e he => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_union.1 hx with hx | hx; exacts [h1 hx, h1' hx]
    · rcases Finset.mem_union.1 he with he | he; exacts [h2 e he, h2' e he]
    · rcases Finset.mem_union.1 he with he | he; exacts [h3 e he, h3' e he]
    · rcases Finset.mem_union.1 hx with hx | hx; exacts [h4 hx, h4' hx]

theorem exists_chart_satisfiedBy (hOC : ExistsChartWithRequirements K F) (hT : T.IsBlockTower F) (ρ : ChartRequirements T) (hρ : ρ.WellFormed F)
    (Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b)))
    (hA1 : ∀ b : Fin T.numBlocks, DependsOnlyAbove (b.val + 1) (Adm b))
    (hA2 : ∀ b d, ∀ db ∈ Adm b d, IsBlockData K (T.stageField F b) (T.generator b) db)
    (hA3 : ∀ b d (g0 rho0 : ℝ), 0 < g0 → ∃ db ∈ Adm b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0) :
    ∃ c : TowerChart F T, c.IsTowerChart ∧ (∀ b : Fin T.numBlocks, c.blockData b ∈ Adm b c.dataPairs) ∧ ρ.SatisfiedBy c := by
  obtain ⟨hd, hr, he, hep, hcs⟩ := hρ
  obtain ⟨c, hc, hadm, hm⟩ := hOC T hT ρ.ringElems ρ.latticeExps ρ.maxIdealExps ρ.residueConsts Adm hd hr he hep hcs hA1 hA2 hA3
  exact ⟨c, hc, hadm, hm⟩

end ChartRequirements

theorem fieldOfCoordsBelow_le (hstd : IsStandardFramedSetup K F) (hy : ∀ p : T.Index, T.elemAt p ∈ K) (j : ℕ) : fieldOfCoordsBelow F T j ≤ K := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro v ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, -, rfl⟩)
  · exact hstd.2.valueCoord_mem i
  · exact hstd.2.residueCoord_mem i
  · exact hy p

theorem L_eq_relAlgClosure_fieldOfCoordsBelow (hstd : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) (j : ℕ) :
    T.stageField F j = relAlgClosure (fieldOfCoordsBelow F T j) := by
  have Fy_mono : Monotone (fieldOfCoordsBelow F T) := fun j j' h => IntermediateField.adjoin_le_iff.2 fun v hv =>
    IntermediateField.subset_adjoin _ _ (by
      rcases hv with h1 | ⟨p, hp, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨p, lt_of_lt_of_le hp h, rfl⟩)
  induction j with
  | zero =>
    rw [BlockTower.L_zero]
    unfold frameFieldAlgClosure fieldOfCoordsBelow frameField
    congr 2
    ext v; simp
  | succ j ih =>
    by_cases hj : j < T.numBlocks
    · rw [BlockTower.L_succ_of_lt T F hj]
      unfold relAlgClosureAdjoin
      apply le_antisymm
      · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
        rw [IntermediateField.adjoin_le_iff]
        rintro v (hv | ⟨t, rfl⟩)
        · rw [ih] at hv; exact relAlgClosure_mono (Fy_mono (Nat.le_succ j)) hv
        · exact le_relAlgClosure _ (IntermediateField.subset_adjoin _ _
            (Or.inr ⟨⟨⟨j, hj⟩, t⟩, Nat.lt_succ_self j, rfl⟩))
      · apply relAlgClosure_mono
        apply IntermediateField.adjoin_le_iff.2
        have hFyL : fieldOfCoordsBelow F T j ≤ T.stageField F j := by rw [ih]; exact le_relAlgClosure _
        rintro v ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _
            (Or.inl (hFyL (IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨i, rfl⟩)))))
        · exact IntermediateField.subset_adjoin _ _
            (Or.inl (hFyL (IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩)))))
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
          · refine IntermediateField.subset_adjoin _ _ (Or.inl ?_)
            exact BlockTower.L_mono T F (Nat.succ_le_of_lt hp) (BlockTower.y_mem_L_succ T F p.1 p.2)
          · refine IntermediateField.subset_adjoin _ _ (Or.inr ?_)
            obtain ⟨⟨pj, hpj⟩, pt⟩ := p
            simp only at hp
            subst hp
            exact ⟨pt, rfl⟩
    · rw [BlockTower.L_succ_of_not_lt T F hj, ih]
      unfold fieldOfCoordsBelow
      congr 3
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p, Nat.lt_succ_of_lt hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, lt_of_lt_of_le p.1.isLt (Nat.le_of_not_lt hj), rfl⟩

theorem mem_conjugates_self (hstd : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) {j : ℕ} {a : Ω} (ha : a ∈ T.stageField F j) :
    a ∈ conjugates (fieldOfCoordsBelow F T j) a := by
  classical
  rw [L_eq_relAlgClosure_fieldOfCoordsBelow hstd hT j, mem_relAlgClosure_iff] at ha
  unfold conjugates
  rw [Multiset.mem_toFinset]
  have h0 : minpoly (fieldOfCoordsBelow F T j) a ≠ 0 := minpoly.ne_zero ha
  rw [Polynomial.mem_roots (Polynomial.map_ne_zero h0), Polynomial.IsRoot.def, Polynomial.eval_map,
    ← Polynomial.aeval_def]
  exact minpoly.aeval _ _

theorem conjugates_subset_L (hstd : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) {j : ℕ} {a : Ω} (ha : a ∈ T.stageField F j) :
    (↑(conjugates (fieldOfCoordsBelow F T j) a) : Set Ω) ⊆ T.stageField F j := by
  classical
  intro a' ha'
  unfold conjugates at ha'
  rw [Finset.mem_coe, Multiset.mem_toFinset] at ha'
  have hne : (minpoly (fieldOfCoordsBelow F T j) a).map (algebraMap (fieldOfCoordsBelow F T j) Ω) ≠ 0 := by
    intro h; rw [h] at ha'; simp at ha'
  have h0 : minpoly (fieldOfCoordsBelow F T j) a ≠ 0 := by intro h; apply hne; rw [h, Polynomial.map_zero]
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_map,
    ← Polynomial.aeval_def] at ha'
  have hmem : a' ∈ relAlgClosure (fieldOfCoordsBelow F T j) := by
    rw [mem_relAlgClosure_iff]
    exact IsAlgebraic.isIntegral (⟨_, h0, ha'⟩ : IsAlgebraic (fieldOfCoordsBelow F T j) a')
  rw [L_eq_relAlgClosure_fieldOfCoordsBelow hstd hT j]
  exact hmem

theorem centreDiffRequirements_wellFormed (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F) : (centreDiffRequirements F T).WellFormed F := by
  classical
  have hF := hstd.2
  refine ⟨fun j => ⟨fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => ?_, fun d d' hdd => rfl⟩,
    fun j d => ?_, fun j d e he => ?_, fun j d e he => ?_, fun j d => ?_⟩
  · dsimp only [centreDiffRequirements]
    rw [centreConjugatePairs_congr hdd]
    refine Finset.biUnion_congr rfl fun pa hpa => ?_
    rw [hdd pa.1 (mem_centreConjugatePairs.1 hpa).1.ge]
  · dsimp only [centreDiffRequirements]
    rw [centreConjugatePairs_congr hdd]
    refine Finset.biUnion_congr rfl fun pa hpa => ?_
    rw [hdd pa.1 (mem_centreConjugatePairs.1 hpa).1.ge]
  · dsimp only [centreDiffRequirements]
    rw [centreConjugatePairs_congr hdd]
    refine Finset.biUnion_congr rfl fun pa hpa => ?_
    rw [hdd pa.1 (mem_centreConjugatePairs.1 hpa).1.ge]
  · intro x hx
    obtain ⟨pa, hpa, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_centreConjugatePairs.1 hpa
    have ha'L := conjugates_subset_L hstd hT h2 h4
    have hne : (d pa.1).1 - pa.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
    exact monomialUnitWitnesses_subset_normLeOneIn hF (BlockTower.L_mono T F (Nat.zero_le j)) hne (sub_mem h2 ha'L)
      (hC1.1 _ hne) hx
  · obtain ⟨pa, hpa, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨-, -, h3, -, h5⟩ := mem_centreConjugatePairs.1 hpa
    have hne : (d pa.1).1 - pa.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
    rcases Finset.mem_insert.1 he with he | he
    · rw [he]; exact hC1.1 _ hne
    · rw [Finset.mem_singleton.1 he]; exact sub_mem (hC1.1 _ hne) h3
  · obtain ⟨pa, hpa, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨-, -, h3, -, h5⟩ := mem_centreConjugatePairs.1 hpa
    have hne : (d pa.1).1 - pa.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
    rcases Finset.mem_union.1 he with he | he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (hC1.1 _ hne) e he
    · exact absNonzeroExp_pos_mem_divisibleValueGroup (sub_mem (hC1.1 _ hne) h3) e he
  · intro x hx; simp [centreDiffRequirements] at hx

theorem monoUnit_sub_conjugate_of_satisfiedBy (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (hm : (centreDiffRequirements F T).SatisfiedBy c) :
    ∀ p : T.Index, ∀ a' ∈ conjugates (fieldOfCoordsBelow F T p.1) (c.center p), a' ≠ c.center p →
      c.IsMonomialTimesUnit p.1 (addValReal (c.center p - a')) (c.center p - a') ∧
      F.valuePow |addValReal (F.valuePow (-c.radius p) * (c.center p - a'))| ∈ c.stageRing 0 ∧
      c.IsMonomialTimesUnit p.1 (addValReal (F.valuePow (-c.radius p) * (c.center p - a'))) (F.valuePow (-c.radius p) * (c.center p - a')) := by
  classical
  have hF := hstd.2
  intro p a' ha' hne
  have haL : c.center p ∈ T.stageField F p.1 := (hc.isBlockData p.1 p.2).1
  have hρ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1
  have hpair : (p, a') ∈ centreConjugatePairs F T p.1 c.dataPairs := mem_centreConjugatePairs.2 ⟨rfl, haL, hρ, ha', hne⟩
  obtain ⟨h1, h2, h3, -⟩ := hm p.1 (le_of_lt p.1.isLt)
  have hsub : c.center p - a' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hγ : addValReal (c.center p - a') ∈ divisibleValueGroup K := hC1.1 _ hsub
  have hReq : ∀ x ∈ monomialUnitWitnesses F (c.center p - a'), x ∈ c.stageRing p.1 := fun x hx =>
    h1 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(p, a'), hpair, hx⟩))
  have hE1 : addValReal (c.center p - a') ∈ c.lattice :=
    h2 _ (Finset.mem_biUnion.2 ⟨(p, a'), hpair, Finset.mem_insert_self _ _⟩)
  have hE2 : addValReal (c.center p - a') - c.radius p ∈ c.lattice :=
    h2 _ (Finset.mem_biUnion.2 ⟨(p, a'), hpair, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have hEp1 : ∀ e ∈ absNonzeroExp (addValReal (c.center p - a')), F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := fun e he =>
    h3 e (Finset.mem_biUnion.2 ⟨(p, a'), hpair, Finset.mem_union_left _ he⟩)
  have hEp2 : ∀ e ∈ absNonzeroExp (addValReal (c.center p - a') - c.radius p), F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := fun e he =>
    h3 e (Finset.mem_biUnion.2 ⟨(p, a'), hpair, Finset.mem_union_right _ he⟩)
  have hvcc : addValReal (F.valuePow (-c.radius p) * (c.center p - a')) = addValReal (c.center p - a') - c.radius p := by
    rw [addValReal_mul (hF.valuePow_ne_zero _ (neg_mem hρ)) hsub, hF.addValReal_valuePow _ (neg_mem hρ)]; ring
  have hm1 : F.valuePow (-addValReal (c.center p - a')) * (c.center p - a') ∈ c.stageRing p.1 :=
    hReq _ (mem_monomialUnitWitnesses.2 (Or.inl rfl))
  have hm2 : F.valuePow (addValReal (c.center p - a')) * (c.center p - a')⁻¹ ∈ c.stageRing p.1 :=
    hReq _ (mem_monomialUnitWitnesses.2 (Or.inr rfl))
  refine ⟨⟨hsub, hE1, hm1, hm2, xpow_abs_mem_of_forall_absNonzeroExp hF hEp1⟩, ?_, ?_⟩
  · rw [hvcc]; exact xpow_abs_mem_of_forall_absNonzeroExp hF hEp2
  · rw [hvcc]
    refine ⟨mul_ne_zero (hF.valuePow_ne_zero _ (neg_mem hρ)) hsub, hE2, ?_, ?_, xpow_abs_mem_of_forall_absNonzeroExp hF hEp2⟩
    · rw [← mul_assoc, xpow_add hF (neg_mem (sub_mem hγ hρ)) (neg_mem hρ),
        show -(addValReal (c.center p - a') - c.radius p) + -c.radius p = -addValReal (c.center p - a') by ring]
      exact hm1
    · rw [mul_inv, inv_eq_of_mul_eq_one_right (xpow_neg_mul_self hF hρ), ← mul_assoc,
        xpow_add hF (sub_mem hγ hρ) hρ, sub_add_cancel]
      exact hm2

theorem generatorRequirements_wellFormed {G : Finset Ω} (hG : (↑G : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks)) : (generatorRequirements T G).WellFormed F := by
  classical
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun j d => ?_, fun j d e he => ?_, fun j d e he => ?_, fun j d => ?_⟩
  · rw [generatorRequirements_ringElems]
    split_ifs with h
    · subst h; exact hG
    · simp
  · simp [generatorRequirements] at he
  · simp [generatorRequirements] at he
  · simp [generatorRequirements]

theorem generatorRequirements_satisfiedBy_iff (c : TowerChart F T) (G : Finset Ω) : (generatorRequirements T G).SatisfiedBy c ↔ (↑G : Set Ω) ⊆ c.stageRing T.numBlocks := by
  classical
  unfold ChartRequirements.SatisfiedBy MeetsRequirements
  constructor
  · intro h
    have := (h T.numBlocks le_rfl).1
    rwa [generatorRequirements_ringElems, if_pos rfl] at this
  · intro h j hj
    refine ⟨?_, by simp [generatorRequirements], by simp [generatorRequirements], by simp [generatorRequirements]⟩
    rw [generatorRequirements_ringElems]
    split_ifs with hj'
    · subst hj'; exact h
    · simp

theorem monomialUnitRequirements_wellFormed (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F) {Φ : Finset Ω}
    (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ T.stageField F T.numBlocks) : (monomialUnitRequirements F T Φ).WellFormed F := by
  classical
  have hF := hstd.2
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun j d => ?_, fun j d e he => ?_, fun j d e he => ?_, fun j d => ?_⟩
  · rw [monomialUnitRequirements_ringElems]
    split_ifs with h
    · subst h
      intro x hx
      obtain ⟨φ, hφ, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      exact monomialUnitWitnesses_subset_normLeOneIn hF (BlockTower.L_mono T F (Nat.zero_le _)) (hΦ φ hφ).1 (hΦ φ hφ).2
        (hC1.1 _ (hΦ φ hφ).1) hx
    · simp
  · rw [monomialUnitRequirements_latticeExps] at he
    split_ifs at he with h
    · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 he; exact hC1.1 _ (hΦ φ hφ).1
    · simp at he
  · rw [monomialUnitRequirements_maxIdealExps] at he
    split_ifs at he with h
    · obtain ⟨φ, hφ, he⟩ := Finset.mem_biUnion.1 he; exact absNonzeroExp_pos_mem_divisibleValueGroup (hC1.1 _ (hΦ φ hφ).1) e he
    · simp at he
  · simp [monomialUnitRequirements]

theorem monoUnit_of_monomialUnitRequirements_satisfiedBy (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) {c : TowerChart F T} {Φ : Finset Ω}
    (hΦ : ∀ φ ∈ Φ, φ ≠ 0) (hm : (monomialUnitRequirements F T Φ).SatisfiedBy c) :
    ∀ φ ∈ Φ, c.IsMonomialTimesUnit T.numBlocks (addValReal φ) φ := by
  classical
  have hF := hstd.2
  intro φ hφ
  obtain ⟨h1, h2, h3, -⟩ := hm T.numBlocks le_rfl
  rw [monomialUnitRequirements_ringElems, if_pos rfl] at h1
  rw [monomialUnitRequirements_latticeExps, if_pos rfl] at h2
  rw [monomialUnitRequirements_maxIdealExps, if_pos rfl] at h3
  have hReq : ∀ x ∈ monomialUnitWitnesses F φ, x ∈ c.stageRing T.numBlocks := fun x hx =>
    h1 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨φ, hφ, hx⟩))
  exact ⟨hΦ φ hφ, h2 _ (Finset.mem_image_of_mem _ hφ), hReq _ (mem_monomialUnitWitnesses.2 (Or.inl rfl)),
    hReq _ (mem_monomialUnitWitnesses.2 (Or.inr rfl)),
    xpow_abs_mem_of_forall_absNonzeroExp hF fun e he => h3 e (Finset.mem_biUnion.2 ⟨φ, hφ, he⟩)⟩

theorem latticeAndMonomialRequirements_wellFormed (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F)
    (gam : (T.Index → Ω × ℝ) → ℝ) {ast : Ω} (hast : ast ≠ 0) (hastL : ast ∈ T.stageField F T.numBlocks) :
    (latticeAndMonomialRequirements F T gam ast).WellFormed F := by
  classical
  have hg : (latticeExpRequirements (K := K) T gam).WellFormed F := by
    refine ⟨fun j => ⟨fun _ _ _ => rfl, fun d d' hdd => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      fun j d => by simp [latticeExpRequirements], fun j d e he => ?_, fun j d e he => by simp [latticeExpRequirements] at he,
      fun j d => by simp [latticeExpRequirements]⟩
    · rw [latticeExpRequirements_latticeExps, latticeExpRequirements_latticeExps]
      by_cases hj : j = 0
      · have : d = d' := funext fun p => hdd p (by rw [hj]; exact Nat.zero_le _)
        rw [this]
      · rw [if_neg hj, if_neg hj]
    · rw [latticeExpRequirements_latticeExps] at he
      by_cases hj : j = 0
      · rw [if_pos hj] at he
        rcases Finset.mem_union.1 he with he | he
        · by_cases hgq : gam d ∈ divisibleValueGroup K
          · rw [if_pos hgq] at he; rw [Finset.mem_singleton.1 he]; exact hgq
          · rw [if_neg hgq] at he; simp at he
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
          exact (Finset.mem_filter.1 hp).2
      · rw [if_neg hj] at he; simp at he
  unfold latticeAndMonomialRequirements
  exact ChartRequirements.wellFormed_union hg (monomialUnitRequirements_wellFormed hstd hC1 hT fun φ hφ => by
    rw [Finset.mem_singleton.1 hφ]; exact ⟨hast, hastL⟩)

theorem latticeAndMonomialRequirements_satisfiedBy_cases (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) {c : TowerChart F T}
    (gam : (T.Index → Ω × ℝ) → ℝ) {ast : Ω} (hast : ast ≠ 0) (hc : c.IsTowerChart)
    (hm : (latticeAndMonomialRequirements F T gam ast).SatisfiedBy c) :
    (gam c.dataPairs ∈ divisibleValueGroup K → gam c.dataPairs ∈ c.lattice) ∧ (∀ p, c.radius p ∈ c.lattice) ∧
      c.IsMonomialTimesUnit T.numBlocks (addValReal ast) ast := by
  classical
  unfold latticeAndMonomialRequirements at hm
  have h := (ChartRequirements.satisfiedBy_union_iff c _ _).1 hm
  refine ⟨fun hgq => ?_, hc.radius_mem_lattice, monoUnit_of_monomialUnitRequirements_satisfiedBy hstd hC1 (fun φ hφ => by
    rw [Finset.mem_singleton.1 hφ]; exact hast) h.2 ast (Finset.mem_singleton_self _)⟩
  obtain ⟨-, h2, -, -⟩ := h.1 0 (Nat.zero_le _)
  rw [latticeExpRequirements_latticeExps, if_pos rfl] at h2
  exact h2 _ (Finset.mem_union_left _ (by rw [if_pos hgq]; exact Finset.mem_singleton_self _))

theorem descentUnitRequirements_wellFormed (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F) {Φ : Finset Ω}
    (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ T.stageField F T.numBlocks) : (descentUnitRequirements F T Φ).WellFormed F :=
  monomialUnitRequirements_wellFormed hstd hC1 hT hΦ

theorem descentRequirements_wellFormed (hstd : IsStandardFramedSetup K F) (hC1 : ValueGroupAndRankBounds K F) (hT : T.IsBlockTower F) {G : Finset Ω}
    (hG : (↑G : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks)) (gam : (T.Index → Ω × ℝ) → ℝ) {ast : Ω} (hast : ast ≠ 0)
    (hastL : ast ∈ T.stageField F T.numBlocks) {Φ : Finset Ω} (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ T.stageField F T.numBlocks) :
    (descentRequirements F T G gam ast Φ).WellFormed F := by
  unfold descentRequirements
  exact ChartRequirements.wellFormed_union (ChartRequirements.wellFormed_union (centreDiffRequirements_wellFormed hstd hC1 hT) (generatorRequirements_wellFormed hG))
    (ChartRequirements.wellFormed_union (latticeAndMonomialRequirements_wellFormed hstd hC1 hT gam hast hastL) (descentUnitRequirements_wellFormed hstd hC1 hT hΦ))

theorem coordLatticeIndex_pos (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) : 0 < coordLatticeIndex c := by
  have hF := hstd.2
  unfold coordLatticeIndex AddSubgroup.relIndex
  have hfg : AddGroup.FG c.lattice := by
    rw [AddGroup.fg_iff_addSubgroup_fg]
    classical
    exact (AddSubgroup.fg_iff _).2 ⟨Set.range c.exponent, rfl, Set.finite_range _⟩
  have htor : IsAddTorsion (c.lattice ⧸ (coordValueSubgroup F).addSubgroupOf c.lattice) := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H γ =>
      obtain ⟨m, hm, hmem⟩ := exists_nsmul_mem_coordValueSubgroup hF (mem_divisibleValueGroup_of_mem_lat hc γ.2)
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨m, hm, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      simpa using hmem
  have := AddCommGroup.finite_of_fg_isAddTorsion _ htor
  exact Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite

theorem coordLatticeIndex_smul_mem_coordValueSubgroup (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ c.lattice) :
    (coordLatticeIndex c : ℤ) • γ ∈ coordValueSubgroup F := by
  have := AddSubgroup.nsmul_index_mem ((coordValueSubgroup F).addSubgroupOf c.lattice) ⟨γ, hγ⟩
  rw [AddSubgroup.mem_addSubgroupOf] at this
  unfold coordLatticeIndex AddSubgroup.relIndex
  rw [natCast_zsmul]
  simpa using this

theorem exists_isResidueFieldEnlargement_hasCoordIndexRootsOfUnity (hstd : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) :
    ∃ kap2 : IntermediateField k Ω, IsResidueFieldEnlargement c kap2 ∧ HasCoordIndexRootsOfUnity (chartWithResidueField c kap2) ∧
      coordLatticeIndex (chartWithResidueField c kap2) = coordLatticeIndex c := by
  classical
  have hN : 0 < coordLatticeIndex c := coordLatticeIndex_pos hstd hc
  obtain ⟨S, hS⟩ := hc.isBaseChart.residueField_fg
  let μ : Finset Ω := (Polynomial.nthRoots (coordLatticeIndex c) (1 : Ω)).toFinset
  have hμ : ∀ ζ : Ω, ζ ∈ μ ↔ ζ ^ coordLatticeIndex c = 1 := fun ζ => by
    simp only [μ, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]
  refine ⟨IntermediateField.adjoin k (Set.range F.residueCoord ∪ ↑(S ∪ μ)), ⟨?_, ?_, ⟨S ∪ μ, rfl⟩⟩, ?_, rfl⟩
  · rw [hS]
    refine IntermediateField.adjoin_le_iff.2 fun v hv => IntermediateField.subset_adjoin _ _ ?_
    rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ h))
  · rw [IntermediateField.adjoin_le_iff]
    rintro v (⟨j, rfl⟩ | hv)
    · have : F.residueCoord j ∈ c.residueField := by
        rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
      exact hc.isBaseChart.residueField_le this
    · rcases Finset.mem_union.1 hv with hv | hv
      · have : v ∈ c.residueField := by
          rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inr hv)
        exact hc.isBaseChart.residueField_le this
      · have hv1 : v ^ coordLatticeIndex c = 1 := (hμ v).1 hv
        have hint : IsIntegral k v :=
          ⟨Polynomial.X ^ coordLatticeIndex c - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', by
            simp [hv1]⟩
        show v ∈ relAlgClosure (IntermediateField.adjoin k (Set.range F.residueCoord))
        rw [mem_relAlgClosure_iff]
        exact hint.tower_top
  · intro ζ hζ
    exact IntermediateField.subset_adjoin _ _ (Or.inr (Finset.mem_coe.2 (Finset.mem_union_right _ ((hμ ζ).2 hζ))))

end Main

end Foliation.Curves.Local.Uniformization
