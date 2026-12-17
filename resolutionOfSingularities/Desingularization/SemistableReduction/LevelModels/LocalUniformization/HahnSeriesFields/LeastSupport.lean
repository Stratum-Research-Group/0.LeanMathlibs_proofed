import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RelativeIndependence

open Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

namespace TypeStabilizer
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {Y : Type*} [MulAction Γ Y] {y : Y}

lemma supports_inter_of_relativeRank_le (hG : IsHomogeneousMatroidAction Γ M) {A B : Set κ} (hA : IsFiniteRankFlat M A) (hB : IsFiniteRankFlat M B)
    (sA : MulAction.Supports Γ A y) (sB : MulAction.Supports Γ B y)
    (hmax : ∀ σ ∈ fixingSubgroup Γ A, relativeRank M (σ • B) B ≤ relativeRank M B A) :
    MulAction.Supports Γ (A ∩ B) y := by
  have hE := hG.ground
  have fA := hA.isRkFinite
  have fB := hB.isRkFinite
  have hC := hA.inter hE hB
  have fC := hC.isRkFinite
  obtain ⟨σ, hσ, hi⟩ := hG.free A B B fA fB fB
  have fB' := hG.isRkFinite_smul σ fB
  have h1 : relativeRank M (σ • B) (A ∪ B) = relativeRank M B A := by
    rw [(isIndepOver_iff_relativeRank_union_eq fB' fA fB).1 hi, hG.relativeRank_smul_of_mem_fixingSubgroup hσ]
  have iA : IsIndepOver M (σ • B) A (A ∪ B) := isIndepOver_union_base_right_iff.2 hi
  have iB : IsIndepOver M (σ • B) B (A ∪ B) := by
    rw [union_comm A B, isIndepOver_union_base_right_iff, isIndepOver_iff_relativeRank_le hE fB' fB fA, union_comm B A, h1]
    exact hmax σ hσ
  have iC := hG.canon A B (A ∪ B) (σ • B) hA hB subset_union_left subset_union_right
    (fA.union fB) fB' iA iB
  have h2 : relativeRank M B (A ∩ B) = relativeRank M B A := by
    rw [isIndepOver_iff_relativeRank_union_eq fB' fC (fA.union fB),
      union_eq_self_of_subset_left (inter_subset_left.trans subset_union_left), h1,
      hG.relativeRank_smul_of_mem_fixingSubgroup (mem_fixingSubgroup_of_subset hσ inter_subset_left)] at iC
    exact iC.symm
  rw [supports_iff_forall_fixingSubgroup] at sA ⊢
  intro τ hτ
  have fτ := hG.isRkFinite_smul τ fA
  obtain ⟨σ', hσ', hi'⟩ := hG.free A (τ • A) B fA fτ fB
  have fB'' := hG.isRkFinite_smul σ' fB
  have sB'' := supports_smul σ' sB
  rw [sA σ' hσ', supports_iff_forall_fixingSubgroup] at sB''
  have i3 : IsIndepOver M (σ' • B) (A ∩ B) (A ∪ τ • A) := by
    rw [isIndepOver_iff_relativeRank_union_eq fB'' fC (fA.union fτ),
      union_eq_self_of_subset_left (inter_subset_left.trans subset_union_left),
      (isIndepOver_iff_relativeRank_union_eq fB'' fA fτ).1 hi', hG.relativeRank_smul_of_mem_fixingSubgroup hσ',
      hG.relativeRank_smul_of_mem_fixingSubgroup (mem_fixingSubgroup_of_subset hσ' inter_subset_left), h2]
  obtain ⟨ρ, hρ, e⟩ := hG.stat (A ∩ B) (σ' • B) A τ hC fB'' fA hτ
    (i3.symm.mono hE (fA.union fτ) fC fB'' subset_union_left subset_rfl)
    (i3.symm.mono hE (fA.union fτ) fC fB'' subset_union_right subset_rfl)
  have e1 := sB'' ρ (mem_fixingSubgroup_of_subset hρ subset_union_right)
  have e2 := sA (ρ⁻¹ * τ) (mem_fixingSubgroup_iff.2 fun a ha => by rw [mul_smul, ← e a ha, inv_smul_smul])
  rwa [mul_smul, inv_smul_eq_iff, e1] at e2

lemma exists_supports_eq_of_natRank_eq (hG : IsHomogeneousMatroidAction Γ M) (h : ∃ A, IsFiniteRankFlat M A ∧ MulAction.Supports Γ A y) :
    ∃ A, IsFiniteRankFlat M A ∧ MulAction.Supports Γ A y ∧
      ∀ B, IsFiniteRankFlat M B → MulAction.Supports Γ B y → natRank M B = natRank M A → B = A := by
  classical
  have hE := hG.ground
  have hex : ∃ e, ∃ A, IsFiniteRankFlat M A ∧ MulAction.Supports Γ A y ∧ natRank M A = e :=
    let ⟨A, h1, h2⟩ := h; ⟨_, A, h1, h2, rfl⟩
  set e := Nat.find hex with he
  have hmin : ∀ A, IsFiniteRankFlat M A → MulAction.Supports Γ A y → e ≤ natRank M A :=
    fun A h1 h2 => Nat.find_min' hex ⟨A, h1, h2, rfl⟩
  obtain ⟨A₀, b₀, s₀, r₀⟩ := Nat.find_spec hex
  rw [← he] at r₀
  let P : ℕ → Prop := fun k => ∃ A B, IsFiniteRankFlat M A ∧ IsFiniteRankFlat M B ∧ MulAction.Supports Γ A y ∧
    MulAction.Supports Γ B y ∧ natRank M A = e ∧ natRank M B = e ∧ relativeRank M B A = k
  have hP : ∀ k, P k → k ≤ e := by
    rintro k ⟨A, B, bA, bB, -, -, -, rB, rfl⟩
    exact rB ▸ relativeRank_le_natRank bB.isRkFinite bA.isRkFinite
  have hPf : P (Nat.findGreatest P e) :=
    Nat.findGreatest_spec (hP _ ⟨A₀, A₀, b₀, b₀, s₀, s₀, r₀, r₀, rfl⟩)
      ⟨A₀, A₀, b₀, b₀, s₀, s₀, r₀, r₀, rfl⟩
  have hle : ∀ k, P k → k ≤ Nat.findGreatest P e := fun k hk => Nat.le_findGreatest (hP k hk) hk
  obtain ⟨A, B, bA, bB, sA, sB, rA, rB, hf⟩ := hPf
  have sC : MulAction.Supports Γ (A ∩ B) y := by
    refine supports_inter_of_relativeRank_le hG bA bB sA sB fun σ hσ => ?_
    rw [hf]
    refine hle _ ⟨B, σ • B, bB, hG.isFiniteRankFlat_smul σ bB, sB, ?_, rB, by rw [hG.natRank_smul, rB], rfl⟩
    have := supports_smul σ sB
    rwa [supports_iff_forall_fixingSubgroup.1 sA σ hσ] at this
  have bC := bA.inter hE bB
  have h0 : relativeRank M B (A ∩ B) = 0 := by
    have h1 := hmin _ bC sC
    have h2 := relativeRank_add_natRank bB.isRkFinite bC.isRkFinite
    rw [union_eq_self_of_subset_right inter_subset_right] at h2
    omega
  have hf0 : Nat.findGreatest P e = 0 := by
    have := relativeRank_anti_right hE bB.isRkFinite bA.isRkFinite (inter_subset_left (t := B))
    omega
  have key : ∀ A B, IsFiniteRankFlat M A → IsFiniteRankFlat M B → MulAction.Supports Γ A y →
      MulAction.Supports Γ B y → natRank M A = e → natRank M B = e → B ⊆ A := by
    intro A B bA bB sA sB rA rB
    have := hle _ ⟨A, B, bA, bB, sA, sB, rA, rB, rfl⟩
    rw [← bA.closure_eq, ← relativeRank_eq_zero_iff hE bB.isRkFinite bA.isRkFinite]
    omega
  exact ⟨A₀, b₀, s₀, fun B bB sB rB => subset_antisymm
    (key _ _ b₀ bB s₀ sB r₀ (rB.trans r₀)) (key _ _ bB b₀ sB s₀ (rB.trans r₀) r₀)⟩

lemma leastSupport_spec (hG : IsHomogeneousMatroidAction Γ M) (h : ∃ A, IsFiniteRankFlat M A ∧ MulAction.Supports Γ A y) :
    IsFiniteRankFlat M (leastSupport Γ M y) ∧ MulAction.Supports Γ (leastSupport Γ M y) y ∧
    ∀ S : Set κ, M.IsRkFinite S → MulAction.Supports Γ S y → leastSupport Γ M y ⊆ M.closure S := by
  obtain ⟨A, bA, sA, hu⟩ := exists_supports_eq_of_natRank_eq hG h
  have key : ∀ S : Set κ, M.IsRkFinite S → MulAction.Supports Γ S y → A ⊆ M.closure S := by
    intro S fS sS
    obtain ⟨σ, hσ, hi⟩ := hG.free S A A fS bA.isRkFinite bA.isRkFinite
    have := supports_smul σ sA
    rw [supports_iff_forall_fixingSubgroup.1 sS σ hσ] at this
    rw [hu _ (hG.isFiniteRankFlat_smul σ bA) this (hG.natRank_smul σ A)] at hi
    exact hi.subset_closure_of_self hG.ground bA.isRkFinite fS
  have e : leastSupport Γ M y = A := subset_antisymm (sInter_subset_of_mem ⟨bA, sA⟩)
    (subset_sInter fun B hB => (key B hB.1.isRkFinite hB.2).trans hB.1.closure_eq.subset)
  rw [e]
  exact ⟨bA, sA, key⟩

lemma leastSupport_smul_subset (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (y : Y) : leastSupport Γ M (σ • y) ⊆ σ • leastSupport Γ M y := by
  intro a ha
  rw [mem_smul_set_iff_inv_smul_mem]
  intro B hB
  rw [← mem_smul_set_iff_inv_smul_mem]
  exact ha _ ⟨hG.isFiniteRankFlat_smul σ hB.1, supports_smul σ hB.2⟩

end TypeStabilizer

section
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {Y : Type*} [MulAction Γ Y] {n : ℕ} {A B D : Set κ}

lemma IsHomogeneousMatroidAction.leastSupport_smul (hG : IsHomogeneousMatroidAction Γ M) (σ : Γ) (y : Y) : leastSupport Γ M (σ • y) = σ • leastSupport Γ M y := by
  refine subset_antisymm (TypeStabilizer.leastSupport_smul_subset hG σ y) ?_
  have := TypeStabilizer.leastSupport_smul_subset hG σ⁻¹ (σ • y)
  rw [inv_smul_smul] at this
  exact smul_set_subset_iff_subset_inv_smul_set.2 this

lemma HasBoundedSupport.exists_isFiniteRankFlat_supports (hF : HasBoundedSupport Γ M Y n) (y : Y) :
    ∃ A, IsFiniteRankFlat M A ∧ MulAction.Supports Γ A y :=
  let ⟨A, h1, h2, h3⟩ := hF y
  ⟨A, ⟨h1, Matroid.eRk_lt_top_iff.1 (h2.trans_lt (ENat.natCast_lt_top n))⟩, h3⟩

lemma isFiniteRankFlat_leastSupport (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (y : Y) : IsFiniteRankFlat M (leastSupport Γ M y) :=
  (TypeStabilizer.leastSupport_spec hG (hF.exists_isFiniteRankFlat_supports y)).1

lemma isRkFinite_leastSupport (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (y : Y) : M.IsRkFinite (leastSupport Γ M y) :=
  (isFiniteRankFlat_leastSupport hG hF y).isRkFinite

lemma supports_leastSupport (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (y : Y) :
    MulAction.Supports Γ (leastSupport Γ M y) y :=
  (TypeStabilizer.leastSupport_spec hG (hF.exists_isFiniteRankFlat_supports y)).2.1

lemma smul_eq_self_of_leastSupport_subset (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) {y : Y} {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ D) (h : leastSupport Γ M y ⊆ D) : σ • y = y :=
  supports_iff_forall_fixingSubgroup.1 (supports_leastSupport hG hF y) σ (mem_fixingSubgroup_of_subset hσ h)

lemma leastSupport_subset_closure (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) {y : Y} (hDRkFinite : M.IsRkFinite D)
    (h : MulAction.Supports Γ D y) : leastSupport Γ M y ⊆ M.closure D :=
  (TypeStabilizer.leastSupport_spec hG (hF.exists_isFiniteRankFlat_supports y)).2.2 D hDRkFinite h

lemma natRank_leastSupport_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (y : Y) : natRank M (leastSupport Γ M y) ≤ n := by
  obtain ⟨A, h1, h2, h3⟩ := hF y
  have fA : M.IsRkFinite A := Matroid.eRk_lt_top_iff.1 (h2.trans_lt (ENat.natCast_lt_top n))
  rw [← cast_natRank fA] at h2
  exact (natRank_le_of_subset_closure fA (leastSupport_subset_closure hG hF fA h3)).trans (by exact_mod_cast h2)

variable (Γ M) in
noncomputable def natRelRank (A : Set κ) (y : Y) : ℕ := relativeRank M (leastSupport Γ M y) A

lemma cast_natRelRank (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fA : M.IsRkFinite A) (y : Y) :
    (natRelRank Γ M A y : ℕ∞) = relRank Γ M A y := cast_relativeRank (isRkFinite_leastSupport hG hF y) fA

lemma natRelRank_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fA : M.IsRkFinite A) (y : Y) :
    natRelRank Γ M A y ≤ n := (relativeRank_le_natRank (isRkFinite_leastSupport hG hF y) fA).trans (natRank_leastSupport_le hG hF y)

lemma natRelRank_le_of_subset (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fB : M.IsRkFinite B) (h : A ⊆ B) (y : Y) :
    natRelRank Γ M B y ≤ natRelRank Γ M A y := relativeRank_anti_right hG.ground (isRkFinite_leastSupport hG hF y) fB h

lemma relRank_le_of_subset (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fB : M.IsRkFinite B) (h : A ⊆ B) (y : Y) :
    relRank Γ M B y ≤ relRank Γ M A y := by
  rw [← cast_natRelRank hG hF fB, ← cast_natRelRank hG hF (fB.subset h)]
  exact_mod_cast natRelRank_le_of_subset hG hF fB h y

lemma natRelRank_smul_of_mem_fixingSubgroup (hG : IsHomogeneousMatroidAction Γ M) {σ : Γ} (h : σ ∈ fixingSubgroup Γ A) (y : Y) :
    natRelRank Γ M A (σ • y) = natRelRank Γ M A y := by
  rw [natRelRank, hG.leastSupport_smul, hG.relativeRank_smul_of_mem_fixingSubgroup h, natRelRank]

lemma natRelRank_eq_of_mem_typeOrbit (hG : IsHomogeneousMatroidAction Γ M) {x y : Y} (h : x ∈ typeOrbit Γ A y) :
    natRelRank Γ M A x = natRelRank Γ M A y := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact natRelRank_smul_of_mem_fixingSubgroup hG hσ y

lemma isIndepOver_leastSupport_iff_natRelRank_eq (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fA : M.IsRkFinite A)
    (hDRkFinite : M.IsRkFinite D) (y : Y) :
    IsIndepOver M (leastSupport Γ M y) A D ↔ natRelRank Γ M (A ∪ D) y = natRelRank Γ M A y :=
  isIndepOver_iff_relativeRank_union_eq (isRkFinite_leastSupport hG hF y) fA hDRkFinite

lemma isIndepOver_leastSupport_iff_natRelRank_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fA : M.IsRkFinite A)
    (hDRkFinite : M.IsRkFinite D) (y : Y) :
    IsIndepOver M (leastSupport Γ M y) A D ↔ natRelRank Γ M A y ≤ natRelRank Γ M (A ∪ D) y :=
  isIndepOver_iff_relativeRank_le hG.ground (isRkFinite_leastSupport hG hF y) fA hDRkFinite

lemma natRelRank_eq_zero_iff (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fA : M.IsRkFinite A) (y : Y) :
    natRelRank Γ M A y = 0 ↔ leastSupport Γ M y ⊆ M.closure A :=
  relativeRank_eq_zero_iff hG.ground (isRkFinite_leastSupport hG hF y) fA

lemma exists_mem_typeOrbit_isIndepOver (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (fA : M.IsRkFinite A)
    (hDRkFinite : M.IsRkFinite D) (y : Y) : ∃ x ∈ typeOrbit Γ A y, IsIndepOver M (leastSupport Γ M x) A D := by
  obtain ⟨σ, hσ, hi⟩ := hG.free A D _ fA hDRkFinite (isRkFinite_leastSupport hG hF y)
  exact ⟨σ • y, ⟨σ, hσ, rfl⟩, by rwa [hG.leastSupport_smul]⟩

lemma mem_typeOrbit_union_of_isIndepOver (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M Y n) (hA : IsFiniteRankFlat M A)
    (hDRkFinite : M.IsRkFinite D) {x y : Y} (h : x ∈ typeOrbit Γ A y) (hy : IsIndepOver M (leastSupport Γ M y) A D)
    (hx : IsIndepOver M (leastSupport Γ M x) A D) : x ∈ typeOrbit Γ (A ∪ D) y := by
  obtain ⟨σ, hσ, rfl⟩ := h
  rw [hG.leastSupport_smul] at hx
  obtain ⟨τ, hτ, e⟩ := hG.stat A D _ σ hA hDRkFinite (isRkFinite_leastSupport hG hF y) hσ hy hx
  refine ⟨τ, hτ, ?_⟩
  have := smul_eq_self_of_leastSupport_subset hG hF (σ := σ⁻¹ * τ) (y := y)
    (mem_fixingSubgroup_iff.2 fun a ha => by rw [mul_smul, e a ha, inv_smul_smul]) subset_rfl
  rwa [mul_smul, inv_smul_eq_iff] at this

variable {G : Type*} [Group G] [MulDistribMulAction Γ G]

lemma leastSupport_mul_subset_closure (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (x y : G) :
    leastSupport Γ M (x * y) ⊆ M.closure (leastSupport Γ M x ∪ leastSupport Γ M y) :=
  leastSupport_subset_closure hG hF ((isRkFinite_leastSupport hG hF x).union (isRkFinite_leastSupport hG hF y))
    (supports_iff_forall_fixingSubgroup.2 fun σ hσ => by
      rw [smul_mul', smul_eq_self_of_leastSupport_subset hG hF hσ subset_union_left,
        smul_eq_self_of_leastSupport_subset hG hF hσ subset_union_right])

lemma leastSupport_inv (x : G) : leastSupport Γ M x⁻¹ = leastSupport Γ M x := by
  simp only [leastSupport, MulAction.Supports, smul_inv', inv_inj]

lemma leastSupport_one_subset (hA : IsFiniteRankFlat M A) : leastSupport Γ M (1 : G) ⊆ A :=
  sInter_subset_of_mem ⟨hA, fun σ _ => smul_one σ⟩

lemma natRelRank_inv (A : Set κ) (x : G) : natRelRank Γ M A x⁻¹ = natRelRank Γ M A x := by rw [natRelRank, leastSupport_inv, natRelRank]

lemma natRelRank_mul_left_le (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fB : M.IsRkFinite B) {x : G}
    (h : leastSupport Γ M x ⊆ M.closure B) (y : G) : natRelRank Γ M B (x * y) ≤ natRelRank Γ M B y :=
  relativeRank_le_of_subset_closure (isRkFinite_leastSupport hG hF y) fB (subset_closure_of_subset hG.ground subset_rfl)
    (subset_closure_trans (leastSupport_mul_subset_closure hG hF x y) (union_subset (subset_closure_mono_right h subset_union_right)
      (subset_closure_of_subset hG.ground subset_union_left)))

lemma natRelRank_mul_left (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fB : M.IsRkFinite B) {x : G}
    (h : leastSupport Γ M x ⊆ M.closure B) (y : G) : natRelRank Γ M B (x * y) = natRelRank Γ M B y := by
  refine le_antisymm (natRelRank_mul_left_le hG hF fB h y) ?_
  have := natRelRank_mul_left_le hG hF fB (x := x⁻¹) (by rwa [leastSupport_inv]) (x * y)
  rwa [inv_mul_cancel_left] at this

lemma natRelRank_mul_right (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fB : M.IsRkFinite B) {x : G}
    (h : leastSupport Γ M x ⊆ M.closure B) (y : G) : natRelRank Γ M B (y * x) = natRelRank Γ M B y := by
  rw [← natRelRank_inv, mul_inv_rev, natRelRank_mul_left hG hF fB (by rwa [leastSupport_inv]), natRelRank_inv]

lemma relRank_mul_left (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fB : M.IsRkFinite B) {x : G}
    (h : leastSupport Γ M x ⊆ M.closure B) (y : G) : relRank Γ M B (x * y) = relRank Γ M B y := by
  rw [← cast_natRelRank hG hF fB, ← cast_natRelRank hG hF fB, natRelRank_mul_left hG hF fB h]

lemma relRank_mul_right (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fB : M.IsRkFinite B) {x : G}
    (h : leastSupport Γ M x ⊆ M.closure B) (y : G) : relRank Γ M B (y * x) = relRank Γ M B y := by
  rw [← cast_natRelRank hG hF fB, ← cast_natRelRank hG hF fB, natRelRank_mul_right hG hF fB h]

lemma smul_mem_connectedSubgroup {g h : G} {σ : Γ} (hσ : σ ∈ fixingSubgroup Γ A) (hh : h ∈ connectedSubgroup Γ A g) :
    σ • h ∈ connectedSubgroup Γ A g := by
  induction hh using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact Subgroup.subset_closure ⟨σ • x, smul_mem_typeOrbit hσ hx, σ • y, smul_mem_typeOrbit hσ hy, by
      rw [smul_mul', smul_inv']⟩
  | one => rw [smul_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [smul_mul']; exact mul_mem hx hy
  | inv x _ hx => rw [smul_inv']; exact inv_mem hx

lemma typeOrbit_subset_connectedSubgroup {g h : G} (hAB : A ⊆ B) (hh : h ∈ connectedSubgroup Γ A g) :
    typeOrbit Γ B h ⊆ connectedSubgroup Γ A g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact smul_mem_connectedSubgroup (mem_fixingSubgroup_of_subset hσ hAB) hh

lemma mul_inv_mem_connectedSubgroup {g x y : G} (hx : x ∈ typeOrbit Γ A g) (hy : y ∈ typeOrbit Γ A g) :
    x * y⁻¹ ∈ connectedSubgroup Γ A g := Subgroup.subset_closure ⟨x, hx, y, hy, rfl⟩

lemma connectedSubgroup_le_of_forall_mul_inv_mem {g : G} {H : Subgroup G}
    (h : ∀ x ∈ typeOrbit Γ A g, ∀ y ∈ typeOrbit Γ A g, x * y⁻¹ ∈ H) : connectedSubgroup Γ A g ≤ H :=
  (Subgroup.closure_le H).2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)

lemma connectedSubgroup_le_connectedSubgroup_of_subset {g h : G} (hAB : A ⊆ B) (hh : h ∈ connectedSubgroup Γ A g) : connectedSubgroup Γ B h ≤ connectedSubgroup Γ A g :=
  connectedSubgroup_le_of_forall_mul_inv_mem fun _ hx _ hy => mul_mem (typeOrbit_subset_connectedSubgroup hAB hh hx) (inv_mem (typeOrbit_subset_connectedSubgroup hAB hh hy))

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
