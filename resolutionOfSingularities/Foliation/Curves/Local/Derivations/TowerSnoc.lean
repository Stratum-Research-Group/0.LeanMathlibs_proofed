import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace BlockTower

def snoc (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω) : BlockTower Ω where
  numBlocks := T.numBlocks + 1
  blockLen := fun j => if h : (j : ℕ) < T.numBlocks then T.blockLen ⟨j, h⟩ else n
  generator := fun j t =>
            if h : (j : ℕ) < T.numBlocks then T.generator ⟨j, h⟩ (Fin.cast (dif_pos h) t) else z (Fin.cast (dif_neg h) t)

variable (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω)

@[simp] theorem snoc_J : (T.snoc z).numBlocks = T.numBlocks + 1 := rfl

theorem snoc_q_castSucc (j : Fin T.numBlocks) : (T.snoc z).blockLen (Fin.castSucc j) = T.blockLen j := by
  simp [snoc, j.isLt]

theorem snoc_q_last : (T.snoc z).blockLen (Fin.last T.numBlocks) = n := by
  simp [snoc]

def castSuccIdx (p : T.Index) : (T.snoc z).Index :=
  ⟨Fin.castSucc p.1, Fin.cast (T.snoc_q_castSucc z p.1).symm p.2⟩

def lastIdx (t : Fin n) : (T.snoc z).Index :=
  ⟨Fin.last T.numBlocks, Fin.cast (T.snoc_q_last z).symm t⟩

@[simp] theorem yy_castSuccIdx (p : T.Index) : (T.snoc z).elemAt (T.castSuccIdx z p) = T.elemAt p := by
  obtain ⟨j, t⟩ := p
  simp only [elemAt, castSuccIdx, snoc, Fin.val_castSucc, j.isLt, dite_true]
  congr 1

@[simp] theorem yy_lastIdx (t : Fin n) : (T.snoc z).elemAt (T.lastIdx z t) = z t := by
  simp only [elemAt, lastIdx, snoc, Fin.val_last, lt_irrefl, dite_false]
  congr 1

theorem snoc_y_castSucc (j : Fin T.numBlocks) (t : Fin ((T.snoc z).blockLen (Fin.castSucc j))) :
    (T.snoc z).generator (Fin.castSucc j) t = T.generator j (Fin.cast (T.snoc_q_castSucc z j) t) := by
  simp only [snoc, Fin.val_castSucc, j.isLt, dite_true]

theorem snoc_y_last (t : Fin ((T.snoc z).blockLen (Fin.last T.numBlocks))) :
    (T.snoc z).generator (Fin.last T.numBlocks) t = z (Fin.cast (T.snoc_q_last z) t) := by
  simp only [snoc, Fin.val_last, lt_irrefl, dite_false]

theorem range_snoc_y_castSucc (j : Fin T.numBlocks) :
    Set.range ((T.snoc z).generator (Fin.castSucc j)) = Set.range (T.generator j) := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (T.snoc_y_castSucc z j t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Fin.cast (T.snoc_q_castSucc z j).symm t, ?_⟩
    rw [snoc_y_castSucc]
    congr 1

theorem range_snoc_y_last : Set.range ((T.snoc z).generator (Fin.last T.numBlocks)) = Set.range z := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, (T.snoc_y_last z t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Fin.cast (T.snoc_q_last z).symm t, ?_⟩
    rw [snoc_y_last]
    congr 1

theorem L_snoc_of_le (F : MonomialFrame K) : ∀ j, j ≤ T.numBlocks → (T.snoc z).stageField F j = T.stageField F j
  | 0, _ => rfl
  | j + 1, hj => by
    have hj' : j < T.numBlocks := hj
    have h1 : j < (T.snoc z).numBlocks := by simp; omega
    simp only [stageField]
    rw [dif_pos h1, dif_pos hj', L_snoc_of_le F j (le_of_lt hj')]
    have : (⟨j, h1⟩ : Fin (T.snoc z).numBlocks) = Fin.castSucc ⟨j, hj'⟩ := rfl
    rw [this, range_snoc_y_castSucc]

theorem L_snoc_succ (F : MonomialFrame K) :
    (T.snoc z).stageField F (T.numBlocks + 1) = relAlgClosureAdjoin (T.stageField F T.numBlocks) (Set.range z) := by
  have h1 : T.numBlocks < (T.snoc z).numBlocks := by simp
  simp only [stageField]
  rw [dif_pos h1, L_snoc_of_le T z F T.numBlocks le_rfl]
  have : (⟨T.numBlocks, h1⟩ : Fin (T.snoc z).numBlocks) = Fin.last T.numBlocks := rfl
  rw [this, range_snoc_y_last]

theorem L_snoc_J (F : MonomialFrame K) :
    (T.snoc z).stageField F (T.snoc z).numBlocks = relAlgClosureAdjoin (T.stageField F T.numBlocks) (Set.range z) :=
  T.L_snoc_succ z F

theorem snoc_idx_cases (p : (T.snoc z).Index) : (∃ p', p = T.castSuccIdx z p') ∨ ∃ t, p = T.lastIdx z t := by
  obtain ⟨j, t⟩ := p
  induction j using Fin.lastCases with
  | last =>
    right
    refine ⟨Fin.cast (T.snoc_q_last z) t, ?_⟩
    simp only [lastIdx]
    congr 1
  | cast j' =>
    left
    refine ⟨⟨j', Fin.cast (T.snoc_q_castSucc z j') t⟩, ?_⟩
    simp only [castSuccIdx]
    congr 1

theorem castSuccIdx_injective : Function.Injective (T.castSuccIdx z) := by
  rintro ⟨j, t⟩ ⟨j', t'⟩ h
  have h1 := congrArg (fun s : (T.snoc z).Index => (s.1 : ℕ)) h
  have h2 := congrArg (fun s : (T.snoc z).Index => (s.2 : ℕ)) h
  simp [castSuccIdx] at h1 h2
  have hj : j = j' := Fin.ext h1
  subst hj
  exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).2 h2)

theorem lastIdx_injective : Function.Injective (T.lastIdx z) := by
  intro t t' h
  have h2 := congrArg (fun s : (T.snoc z).Index => (s.2 : ℕ)) h
  simp [lastIdx] at h2
  exact Fin.ext h2

theorem castSuccIdx_ne_lastIdx (p : T.Index) (t : Fin n) : T.castSuccIdx z p ≠ T.lastIdx z t := by
  intro h
  have := congrArg (fun s : (T.snoc z).Index => (s.1 : ℕ)) h
  simp [castSuccIdx, lastIdx] at this
  exact absurd this (ne_of_lt p.1.isLt)

theorem b_castSuccIdx (F : MonomialFrame K) (p : T.Index) : (T.snoc z).breadthAt F (T.castSuccIdx z p) = T.breadthAt F p := by
  simp only [breadthAt, yy_castSuccIdx]
  have : ((T.castSuccIdx z p).1 : ℕ) = (p.1 : ℕ) := rfl
  rw [this, L_snoc_of_le T z F _ (le_of_lt p.1.isLt)]

theorem b_lastIdx (F : MonomialFrame K) (t : Fin n) :
    (T.snoc z).breadthAt F (T.lastIdx z t) = breadth (T.stageField F T.numBlocks) (z t) := by
  simp only [breadthAt, yy_lastIdx]
  have : ((T.lastIdx z t).1 : ℕ) = T.numBlocks := rfl
  rw [this, L_snoc_of_le T z F _ le_rfl]

theorem castSuccIdx_mk (j : ℕ) (hj : j < T.numBlocks) (hj1 : j < (T.snoc z).numBlocks)
    (t : Fin ((T.snoc z).blockLen ⟨j, hj1⟩)) :
    T.castSuccIdx z ⟨⟨j, hj⟩, Fin.cast (T.snoc_q_castSucc z ⟨j, hj⟩) t⟩ = ⟨⟨j, hj1⟩, t⟩ :=
  Sigma.ext rfl ((Fin.heq_ext_iff rfl).2 rfl)

theorem lastIdx_mk (hj1 : T.numBlocks < (T.snoc z).numBlocks) (t : Fin ((T.snoc z).blockLen ⟨T.numBlocks, hj1⟩)) :
    T.lastIdx z (Fin.cast (T.snoc_q_last z) t) = ⟨⟨T.numBlocks, hj1⟩, t⟩ :=
  Sigma.ext rfl ((Fin.heq_ext_iff rfl).2 rfl)

end BlockTower

namespace TowerChart

variable {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

def restrict (c : TowerChart F (T.snoc z)) : TowerChart F T where
  toBaseChart := c.toBaseChart
  center p := c.center (T.castSuccIdx z p)
  radius p := c.radius (T.castSuccIdx z p)

def lastBlockData (c : TowerChart F (T.snoc z)) : BlockData Ω n :=
  ⟨fun t => c.center (T.lastIdx z t), fun t => c.radius (T.lastIdx z t)⟩

variable (c : TowerChart F (T.snoc z))

@[simp] theorem restrict_toBase : c.restrict.toBaseChart = c.toBaseChart := rfl

theorem restrict_Lat : c.restrict.lattice = c.lattice := rfl

theorem u_castSuccIdx (p : T.Index) : c.normalizedCoord (T.castSuccIdx z p) = c.restrict.normalizedCoord p := by
  simp [normalizedCoord, restrict]

theorem u_lastIdx (t : Fin n) : c.normalizedCoord (T.lastIdx z t) = c.lastBlockData.normalizedCoord F z t := by
  simp [normalizedCoord, lastBlockData, BlockData.normalizedCoord]

theorem range_u_castSucc (j : ℕ) (hj : j < T.numBlocks) (hj1 : j < (T.snoc z).numBlocks) :
    Set.range (fun t => c.normalizedCoord ⟨⟨j, hj1⟩, t⟩) = Set.range (fun t => c.restrict.normalizedCoord ⟨⟨j, hj⟩, t⟩) := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Fin.cast (T.snoc_q_castSucc z ⟨j, hj⟩) t, ?_⟩
    simp only
    rw [← u_castSuccIdx, T.castSuccIdx_mk z j hj hj1]
  · rintro ⟨t, rfl⟩
    refine ⟨Fin.cast (T.snoc_q_castSucc z ⟨j, hj⟩).symm t, ?_⟩
    simp only
    rw [← u_castSuccIdx]
    rfl

theorem range_u_last (hj1 : T.numBlocks < (T.snoc z).numBlocks) :
    Set.range (fun t => c.normalizedCoord ⟨⟨T.numBlocks, hj1⟩, t⟩) = Set.range (c.lastBlockData.normalizedCoord F z) := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Fin.cast (T.snoc_q_last z) t, ?_⟩
    rw [← u_lastIdx, T.lastIdx_mk z hj1]
  · rintro ⟨t, rfl⟩
    refine ⟨Fin.cast (T.snoc_q_last z).symm t, ?_⟩
    simp only
    rw [← u_lastIdx]
    rfl

theorem restrict_R_of_le : ∀ j, j ≤ T.numBlocks → c.restrict.stageRing j = c.stageRing j
  | 0, _ => rfl
  | j + 1, hj => by
    have hj' : j < T.numBlocks := hj
    have h1 : j < (T.snoc z).numBlocks := by simp; omega
    simp only [stageRing]
    rw [dif_pos h1, dif_pos hj', restrict_R_of_le j (le_of_lt hj'), c.range_u_castSucc j hj' h1]

theorem R_succ_snoc :
    c.stageRing (T.numBlocks + 1) = henselizationIn k ((c.restrict.stageRing T.numBlocks : Set Ω) ∪ Set.range (c.lastBlockData.normalizedCoord F z)) := by
  have h1 : T.numBlocks < (T.snoc z).numBlocks := by simp
  simp only [stageRing]
  rw [dif_pos h1, c.restrict_R_of_le T.numBlocks le_rfl, c.range_u_last h1]

theorem R_snoc_J : c.stageRing (T.snoc z).numBlocks = henselizationIn k ((c.restrict.stageRing T.numBlocks : Set Ω) ∪ Set.range (c.lastBlockData.normalizedCoord F z)) :=
  c.R_succ_snoc

theorem restrict_monomialProd : c.restrict.monomialProd = c.monomialProd := rfl

theorem restrict_Rx (j : ℕ) (hj : j ≤ T.numBlocks) : c.restrict.ringLocalizedMonomial j = c.ringLocalizedMonomial j := by
  simp only [ringLocalizedMonomial, restrict_monomialProd, c.restrict_R_of_le j hj]

end TowerChart

theorem isBreadthBlock_cast (L : IntermediateField k Ω) {q q' : ℕ} (h : q' = q) (y : Fin q → Ω) :
    IsBreadthBlock K L (fun t => y (Fin.cast h t)) ↔ IsBreadthBlock K L y := by
  subst h
  simp only [Fin.cast_eq_self]

namespace BlockTower
variable (T : BlockTower Ω) {n : ℕ} (z : Fin n → Ω)

theorem snoc_y_castSucc_eq_fun (j : Fin T.numBlocks) :
    (T.snoc z).generator (Fin.castSucc j) = fun t => T.generator j (Fin.cast (T.snoc_q_castSucc z j) t) :=
  funext (T.snoc_y_castSucc z j)

theorem snoc_y_last_eq_fun :
    (T.snoc z).generator (Fin.last T.numBlocks) = fun t => z (Fin.cast (T.snoc_q_last z) t) :=
  funext (T.snoc_y_last z)

theorem isTower_snoc_iff (F : MonomialFrame K) :
    (T.snoc z).IsBlockTower F ↔ T.IsBlockTower F ∧ IsBreadthBlock K (T.stageField F T.numBlocks) z := by
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have hj := h (Fin.castSucc j)
      rw [Fin.val_castSucc, T.L_snoc_of_le z F _ (le_of_lt j.isLt), snoc_y_castSucc_eq_fun] at hj
      exact (isBreadthBlock_cast _ _ _).1 hj
    · have hj := h (Fin.last T.numBlocks)
      rw [Fin.val_last, T.L_snoc_of_le z F _ le_rfl, snoc_y_last_eq_fun] at hj
      exact (isBreadthBlock_cast _ _ _).1 hj
  · rintro ⟨hT, hz⟩ j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.val_last, T.L_snoc_of_le z F _ le_rfl, snoc_y_last_eq_fun]
      exact (isBreadthBlock_cast _ _ _).2 hz
    | cast j =>
      rw [Fin.val_castSucc, T.L_snoc_of_le z F _ (le_of_lt j.isLt), snoc_y_castSucc_eq_fun]
      exact (isBreadthBlock_cast _ _ _).2 (hT j)

end BlockTower

namespace TowerChart
variable {F : MonomialFrame K} {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem forall_isBlockData_iff (c : TowerChart F T) :
    (∀ j : Fin T.numBlocks, IsBlockData K (T.stageField F j) (T.generator j) (c.blockData j)) ↔
      ∀ p : T.Index, c.center p ∈ T.stageField F p.1 ∧ c.radius p ∈ divisibleValueGroup K ∧
        ((c.radius p : ℝ) : EReal) < addVal (T.elemAt p - c.center p) :=
  ⟨fun h p => h p.1 p.2, fun h j t => h ⟨j, t⟩⟩

theorem isChart_snoc_iff (c : TowerChart F (T.snoc z)) :
    c.IsTowerChart ↔ c.restrict.IsTowerChart ∧ IsBlockData K (T.stageField F T.numBlocks) z c.lastBlockData ∧
      (∀ t, c.lastBlockData.radius t ∈ c.lattice) ∧ ∀ t, c.lastBlockData.center t ∈ c.restrict.ringLocalizedMonomial T.numBlocks := by
  constructor
  · intro hc
    have hd := (forall_isBlockData_iff c).1 hc.isBlockData
    refine ⟨⟨hc.isBaseChart, (forall_isBlockData_iff _).2 fun p => ?_, fun p => hc.radius_mem_lattice _, fun p => ?_⟩,
      fun t => ?_, fun t => hc.radius_mem_lattice _, fun t => ?_⟩
    · have := hd (T.castSuccIdx z p)
      rw [T.yy_castSuccIdx] at this
      have e : (((T.castSuccIdx z p).1 : Fin (T.snoc z).numBlocks) : ℕ) = (p.1 : ℕ) := rfl
      rw [e, T.L_snoc_of_le z F _ (le_of_lt p.1.isLt)] at this
      exact this
    · have := hc.center_mem (T.castSuccIdx z p)
      have e : (((T.castSuccIdx z p).1 : Fin (T.snoc z).numBlocks) : ℕ) = (p.1 : ℕ) := rfl
      rw [e, ← c.restrict_Rx _ (le_of_lt p.1.isLt)] at this
      exact this
    · have := hd (T.lastIdx z t)
      rw [T.yy_lastIdx] at this
      have e : (((T.lastIdx z t).1 : Fin (T.snoc z).numBlocks) : ℕ) = T.numBlocks := rfl
      rw [e, T.L_snoc_of_le z F _ le_rfl] at this
      exact this
    · have := hc.center_mem (T.lastIdx z t)
      have e : (((T.lastIdx z t).1 : Fin (T.snoc z).numBlocks) : ℕ) = T.numBlocks := rfl
      rw [e, ← c.restrict_Rx _ le_rfl] at this
      exact this
  · rintro ⟨hr, hz, hrho, ha⟩
    have hd := (forall_isBlockData_iff _).1 hr.isBlockData
    refine ⟨hr.isBaseChart, (forall_isBlockData_iff c).2 fun p => ?_, fun p => ?_, fun p => ?_⟩
    · rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
      · have := hd p'
        rw [T.yy_castSuccIdx]
        have e : (((T.castSuccIdx z p').1 : Fin (T.snoc z).numBlocks) : ℕ) = (p'.1 : ℕ) := rfl
        rw [e, T.L_snoc_of_le z F _ (le_of_lt p'.1.isLt)]
        exact this
      · have := hz t
        rw [T.yy_lastIdx]
        have e : (((T.lastIdx z t).1 : Fin (T.snoc z).numBlocks) : ℕ) = T.numBlocks := rfl
        rw [e, T.L_snoc_of_le z F _ le_rfl]
        exact this
    · rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
      · exact hr.radius_mem_lattice p'
      · exact hrho t
    · rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨t, rfl⟩
      · have := hr.center_mem p'
        have e : (((T.castSuccIdx z p').1 : Fin (T.snoc z).numBlocks) : ℕ) = (p'.1 : ℕ) := rfl
        rw [e, ← c.restrict_Rx _ (le_of_lt p'.1.isLt)]
        exact this
      · have := ha t
        have e : (((T.lastIdx z t).1 : Fin (T.snoc z).numBlocks) : ℕ) = T.numBlocks := rfl
        rw [e, ← c.restrict_Rx _ le_rfl]
        exact this

end TowerChart

end Foliation.Curves.Local.Derivations
