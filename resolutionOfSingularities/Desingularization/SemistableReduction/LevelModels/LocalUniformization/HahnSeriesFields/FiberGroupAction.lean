import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LeastSupport

open Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid (algebraicMatroid)

section
variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ] {B : Set κ} {N m : ℕ}

def blockRange {J : Type*} (α : J → Fin N → κ) : Set κ := range fun x : J × Fin N => α x.1 x.2

theorem mem_blockRange {J : Type*} (α : J → Fin N → κ) (i : J) (j : Fin N) : α i j ∈ blockRange α :=
  ⟨(i, j), rfl⟩

theorem range_subset_blockRange {J : Type*} (α : J → Fin N → κ) (i : J) : range (α i) ⊆ blockRange α := by
  rintro _ ⟨j, rfl⟩
  exact mem_blockRange α i j

theorem isRkFinite_blockRange {J : Type*} [Finite J] (M : Matroid κ) (α : J → Fin N → κ) :
    M.IsRkFinite (blockRange α) := isRkFinite_range M _

theorem IsGenericBlock.isGeneric {J : Type*} {α : J → Fin N → κ} (h : IsGenericBlock k B α) (i : J) : IsGeneric k B (α i) :=
  IsGeneric.comp (isGenericBlock_iff_isGeneric_uncurry.1 h) (fun j => (i, j)) fun _ _ e => (Prod.ext_iff.1 e).2

theorem isGenericBlock_succ_iff (hB : (algebraicMatroid k κ).IsRkFinite B) {α : Fin (m + 1) → Fin N → κ} :
    IsGenericBlock k B α ↔ IsGeneric k B (α 0) ∧ IsGenericBlock k (B ∪ range (α 0)) fun j : Fin m => α j.succ := by
  rw [isGenericBlock_iff_isGeneric_uncurry, isGenericBlock_iff_isGeneric_uncurry, ← isGeneric_sumElim_iff hB]
  constructor
  · intro h
    have := h.comp (Sum.elim (fun j => (0, j)) fun x : Fin m × Fin N => (x.1.succ, x.2)) (by
      rintro (x | x) (y | y) e
      · simpa using e
      · simp [(Fin.succ_ne_zero _).symm] at e
      · simp at e
      · simpa [Prod.ext_iff] using e)
    convert this using 1
    ext (x | x) <;> rfl
  · intro h
    have := h.comp (fun x : Fin (m + 1) × Fin N =>
      Fin.cases (motive := fun _ => Fin N ⊕ Fin m × Fin N) (.inl x.2) (fun i => .inr (i, x.2)) x.1)
      (by
        rintro ⟨i, x⟩ ⟨j, y⟩ e
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all)
    convert this using 1
    ext ⟨i, x⟩
    cases i using Fin.cases <;> simp

theorem IsGenericBlock.of_subset_closure {J : Type*} [Finite J] {A : Set κ} {α : J → Fin N → κ} (h : IsGenericBlock k B α)
    (hB : (algebraicMatroid k κ).IsRkFinite B) (hA : A ⊆ (algebraicMatroid k κ).closure B) : IsGenericBlock k A α :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGeneric.of_subset_closure (isGenericBlock_iff_isGeneric_uncurry.1 h) hB hA

theorem IsGenericBlock.of_subset {J : Type*} [Finite J] {A : Set κ} {α : J → Fin N → κ} (h : IsGenericBlock k B α)
    (hB : (algebraicMatroid k κ).IsRkFinite B) (hA : A ⊆ B) : IsGenericBlock k A α :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGeneric.of_subset (isGenericBlock_iff_isGeneric_uncurry.1 h) hB hA

theorem IsGenericBlock.image {J : Type*} [Finite J] {α : J → Fin N → κ} (h : IsGenericBlock k B α)
    (hB : (algebraicMatroid k κ).IsRkFinite B) (σ : κ ≃ₐ[k] κ) : IsGenericBlock k (σ '' B) fun i j => σ (α i j) :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGeneric.image (isGenericBlock_iff_isGeneric_uncurry.1 h) hB σ

theorem IsGenericBlock.map_of_forall_mem_eq_self {J : Type*} [Finite J] {α : J → Fin N → κ} (h : IsGenericBlock k B α)
    (hB : (algebraicMatroid k κ).IsRkFinite B) (σ : κ ≃ₐ[k] κ) (hσ : ∀ c ∈ B, σ c = c) :
    IsGenericBlock k B fun i j => σ (α i j) :=
  IsGeneric.map_algEquiv_of_forall_apply_eq (isGenericBlock_iff_isGeneric_uncurry.1 h) hB σ hσ

theorem IsGenericBlock.exists_algEquiv_fixing_closure_map_eq [IsAlgClosed κ] {J : Type*} [Finite J] {α β : J → Fin N → κ}
    (hB : (algebraicMatroid k κ).IsRkFinite B) (ha : IsGenericBlock k B α) (hb : IsGenericBlock k B β) :
    ∃ τ : κ ≃ₐ[k] κ, (∀ c ∈ (algebraicMatroid k κ).closure B, τ c = c) ∧ ∀ i j, τ (α i j) = β i j :=
  let ⟨τ, h1, h2⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.IsGeneric.exists_algEquiv_fixing_closure_map_eq hB (isGenericBlock_iff_isGeneric_uncurry.1 ha) (isGenericBlock_iff_isGeneric_uncurry.1 hb)
  ⟨τ, h1, fun i j => h2 (i, j)⟩

end

namespace MoveSystem
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n)

theorem isLegal_iff_isGeneric {y : Y} {a : Fin N → κ} : S.IsLegal y a ↔ IsGeneric k (S.L (S.xi y)) a :=
  (isGeneric_intermediateField_iff_algebraicIndependent _).symm

theorem isLegal_of_isGeneric {y : Y} {a : Fin N → κ} {B : Set κ} (h : IsGeneric k B a)
    (hB : (algebraicMatroid k κ).IsRkFinite B) (hL : (S.L (S.xi y) : Set κ) ⊆ (algebraicMatroid k κ).closure B) :
    S.IsLegal y a := S.isLegal_iff_isGeneric.2 (h.of_subset_closure hB hL)

theorem IsLegal.of_grade_eq {S : MoveSystem k κ 𝒜 Y Ξ I N n} {y y' : Y} {a : Fin N → κ} (h : S.IsLegal y a)
    (e : S.xi y' = S.xi y) : S.IsLegal y' a := by rwa [IsLegal, e]

theorem residueAction_inv_residueAction (g : 𝒜) (c : κ) : S.res g⁻¹ (S.res g c) = c := by
  rw [← AlgEquiv.mul_apply, ← map_mul]; simp

theorem residueAction_residueAction_inv (g : 𝒜) (c : κ) : S.res g (S.res g⁻¹ c) = c := by
  rw [← AlgEquiv.mul_apply, ← map_mul]; simp

theorem residueField_smul (g : 𝒜) (x : Ξ) : (S.L (g • x) : Set κ) = S.res g '' S.L x := by
  apply subset_antisymm
  · intro c hc
    exact ⟨S.res g⁻¹ c, by simpa using S.L_smul g⁻¹ _ c hc, S.residueAction_residueAction_inv g c⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact S.L_smul g x c hc

theorem residueField_grade_smul (g : 𝒜) (y : Y) : (S.L (S.xi (g • y)) : Set κ) = S.res g '' S.L (S.xi y) := by
  rw [S.xi_smul, S.residueField_smul]

theorem IsLegal.smul {S : MoveSystem k κ 𝒜 Y Ξ I N n} {y : Y} {a : Fin N → κ} (h : S.IsLegal y a) (g : 𝒜) :
    S.IsLegal (g • y) fun j => S.res g (a j) := by
  rw [isLegal_iff_isGeneric, S.residueField_grade_smul]
  exact (S.isLegal_iff_isGeneric.1 h).image (S.L_fin _) _

theorem residueAction_eq_self_of_smul_eq {g : 𝒜} {y : Y} (h : g • y = y) : ∀ c ∈ S.L (S.xi y), S.res g c = c :=
  S.residueAction_apply_eq_of_mem_residueField g _ (by rw [← S.xi_smul, h])

theorem grade_smul_of_mem_fiberGroup {g : 𝒜} (hg : g ∈ S.Gp) (y : Y) : S.xi (g • y) = S.xi y := by
  rw [S.xi_smul, S.Gp_xi g hg]

theorem residueField_move_subset_closure (l : I × Bool) {a : Fin N → κ} {y : Y} (h : S.IsLegal y a) :
    (S.L (S.xi (S.mv l a y)) : Set κ) ⊆ (algebraicMatroid k κ).closure (S.L (S.xi y) ∪ range a) :=
  fun _ hc => sup_adjoin_subset_closure_union _ _ (S.L_mv l a y h hc)

theorem IsLegal.move {S : MoveSystem k κ 𝒜 Y Ξ I N n} {y : Y} {a : Fin N → κ} (h : S.IsLegal y a)
    (l : I × Bool) : S.IsLegal (S.mv l a y) a := S.legal_mv l a y h

theorem move_not_move_self (i : I) (b : Bool) {a : Fin N → κ} {y : Y} (h : S.IsLegal y a) :
    S.mv (i, !b) a (S.mv (i, b) a y) = y := S.mv_inv i b a y h

theorem move_move_not_self (i : I) (b : Bool) {a : Fin N → κ} {y : Y} (h : S.IsLegal y a) :
    S.mv (i, b) a (S.mv (i, !b) a y) = y := by simpa using S.mv_inv i (!b) a y h

theorem smul_move_of_residueAction_eq {g : 𝒜} (l : I × Bool) {a : Fin N → κ} {y : Y} (h : S.IsLegal y a)
    (hg : ∀ j, S.res g (a j) = a j) : g • S.mv l a y = S.mv l a (g • y) := by
  rw [S.mv_smul g l a y h, funext hg]

theorem smul_move_of_mem_fiberGroup {g : 𝒜} (hg : g ∈ S.Gp) (l : I × Bool) {a : Fin N → κ} {y : Y} (h : S.IsLegal y a) :
    g • S.mv l a y = S.mv l a (g • y) :=
  S.smul_move_of_residueAction_eq l h fun j => by simp [S.Gp_res g hg]

theorem grade_move_congr (l : I × Bool) {a : Fin N → κ} {y y' : Y} (h : S.IsLegal y a)
    (e : S.xi y' = S.xi y) : S.xi (S.mv l a y') = S.xi (S.mv l a y) := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' e.symm
  rw [← S.smul_move_of_mem_fiberGroup hg l h, S.grade_smul_of_mem_fiberGroup hg]

theorem eq_of_move_eq (l : I × Bool) {a : Fin N → κ} {y y' : Y} (h : S.IsLegal y a) (h' : S.IsLegal y' a)
    (e : S.mv l a y = S.mv l a y') : y = y' := by
  rw [← S.move_not_move_self l.1 l.2 h, ← S.move_not_move_self l.1 l.2 h']
  exact congrArg _ e

def moveFiberEquiv (l : I × Bool) {a : Fin N → κ} {y : Y} (h : S.IsLegal y a) :
    S.Fiber y ≃ S.Fiber (S.mv l a y) where
  toFun z := ⟨S.mv l a z.1, S.grade_move_congr l h z.2⟩
  invFun z := ⟨S.mv (l.1, !l.2) a z.1, by
    rw [S.grade_move_congr _ (h.move l) z.2]; exact congrArg _ (S.move_not_move_self l.1 l.2 h)⟩
  left_inv z := Subtype.ext (S.move_not_move_self l.1 l.2 (h.of_grade_eq z.2))
  right_inv z := Subtype.ext (S.move_move_not_self l.1 l.2 ((h.move l).of_grade_eq z.2))

theorem evalWord_nil (a : Fin ([] : List (I × Bool)).length → Fin N → κ) (y : Y) :
    S.evalWord [] a y = y := rfl

theorem evalWord_cons (l : I × Bool) (u : List (I × Bool)) (a : Fin (u.length + 1) → Fin N → κ)
    (y : Y) : S.evalWord (l :: u) a y = S.evalWord u (fun j => a j.succ) (S.mv l (a 0) y) := rfl

theorem isLegal_and_isGenericBlock_tail (l : I × Bool) {m : ℕ} {a : Fin (m + 1) → Fin N → κ} {y : Y}
    (h : IsGenericBlock k (S.L (S.xi y)) a) :
    S.IsLegal y (a 0) ∧ IsGenericBlock k (S.L (S.xi (S.mv l (a 0) y))) fun j : Fin m => a j.succ := by
  obtain ⟨h1, h2⟩ := (isGenericBlock_succ_iff (S.L_fin _)).1 h
  have h3 := S.isLegal_iff_isGeneric.2 h1
  exact ⟨h3, h2.of_subset_closure ((S.L_fin _).union (isRkFinite_range _ _)) (S.residueField_move_subset_closure l h3)⟩

theorem smul_evalWord (g : 𝒜) : ∀ (u : List (I × Bool)) (a : Fin u.length → Fin N → κ) (y : Y),
    IsGenericBlock k (S.L (S.xi y)) a → g • S.evalWord u a y = S.evalWord u (fun i j => S.res g (a i j)) (g • y)
  | [], _, _, _ => rfl
  | l :: u, a, y, h => by
    obtain ⟨h1, h2⟩ := S.isLegal_and_isGenericBlock_tail l (m := u.length) h
    rw [evalWord_cons, smul_evalWord g u _ _ h2, S.mv_smul g l _ y h1]
    rfl

theorem smul_evalWord_of_residueAction_eq_self {g : 𝒜} (u : List (I × Bool)) {a : Fin u.length → Fin N → κ} {y : Y}
    (h : IsGenericBlock k (S.L (S.xi y)) a) (hg : ∀ i j, S.res g (a i j) = a i j) :
    g • S.evalWord u a y = S.evalWord u a (g • y) := by
  rw [S.smul_evalWord g u a y h]
  simp only [hg]

theorem smul_evalWord_of_mem_fiberGroup {g : 𝒜} (hg : g ∈ S.Gp) (u : List (I × Bool)) {a : Fin u.length → Fin N → κ}
    {y : Y} (h : IsGenericBlock k (S.L (S.xi y)) a) : g • S.evalWord u a y = S.evalWord u a (g • y) :=
  S.smul_evalWord_of_residueAction_eq_self u h fun i j => by simp [S.Gp_res g hg]

theorem Stabilizer.smul_eq_self {S : MoveSystem k κ 𝒜 Y Ξ I N n} {y₀ : Y} (g : S.Stabilizer y₀) : g.val • y₀ = y₀ :=
  (show MulAction.stabilizer 𝒜 y₀ from g).2

def Stabilizer.mk (S : MoveSystem k κ 𝒜 Y Ξ I N n) {y₀ : Y} (g : 𝒜) (h : g • y₀ = y₀) : S.Stabilizer y₀ :=
  (⟨g, h⟩ : MulAction.stabilizer 𝒜 y₀)

@[simp] theorem Stabilizer.val_mk {y₀ : Y} (g : 𝒜) (h : g • y₀ = y₀) : (Stabilizer.mk S g h).val = g := rfl
@[simp] theorem Stabilizer.val_one {y₀ : Y} : (1 : S.Stabilizer y₀).val = 1 := rfl
@[simp] theorem Stabilizer.val_mul {y₀ : Y} (g h : S.Stabilizer y₀) : (g * h).val = g.val * h.val := rfl
@[simp] theorem Stabilizer.val_inv {y₀ : Y} (g : S.Stabilizer y₀) : g⁻¹.val = g.val⁻¹ := rfl
theorem Stabilizer.smul_def {y₀ : Y} (g : S.Stabilizer y₀) (c : κ) : g • c = S.res g.val c := rfl
theorem Stabilizer.smul_set_eq_image {y₀ : Y} (g : S.Stabilizer y₀) (T : Set κ) : g • T = S.res g.val '' T := rfl
theorem Stabilizer.coe_smul {y₀ : Y} (g : S.Stabilizer y₀) (y : S.Fiber y₀) : (g • y).1 = g.val • y.1 := rfl

def basePoint (y₀ : Y) : S.Fiber y₀ := ⟨y₀, rfl⟩

theorem smul_basePoint {y₀ : Y} (g : S.Stabilizer y₀) : g • S.basePoint y₀ = S.basePoint y₀ := Subtype.ext g.smul_eq_self

theorem finiteRankSupportSubgroup.smul_apply {y₀ : Y} (g : S.Stabilizer y₀) (γ : S.finiteRankSupportSubgroup y₀) (y : S.Fiber y₀) :
    (g • γ).1 y = g • γ.1 (g⁻¹ • y) := rfl

theorem finiteRankSupportSubgroup.ext_basePoint {y₀ : Y} {γ δ : S.finiteRankSupportSubgroup y₀} (h : γ.1 (S.basePoint y₀) = δ.1 (S.basePoint y₀)) :
    γ = δ := by
  refine Subtype.ext (Equiv.ext fun y => Subtype.ext ?_)
  obtain ⟨g, hg, e⟩ := S.Gp_trans y₀ y.1 y.2.symm
  rw [γ.2.1 g hg (S.basePoint y₀) y e.symm, δ.2.1 g hg (S.basePoint y₀) y e.symm, h]

theorem finiteRankSupportSubgroup.smul_apply_basePoint {y₀ : Y} (g : S.Stabilizer y₀) (γ : S.finiteRankSupportSubgroup y₀) :
    (g • γ).1 (S.basePoint y₀) = g • γ.1 (S.basePoint y₀) := by
  rw [finiteRankSupportSubgroup.smul_apply, smul_basePoint]

theorem finiteRankSupportSubgroup.smul_eq_self_iff {y₀ : Y} (g : S.Stabilizer y₀) (γ : S.finiteRankSupportSubgroup y₀) :
    g • γ = γ ↔ g.val • (γ.1 (S.basePoint y₀)).1 = (γ.1 (S.basePoint y₀)).1 := by
  rw [← Stabilizer.coe_smul, ← finiteRankSupportSubgroup.smul_apply_basePoint]
  exact ⟨fun h => by rw [h], fun h => finiteRankSupportSubgroup.ext_basePoint S (Subtype.ext h)⟩

def Stabilizer.residueAlgEquiv {S : MoveSystem k κ 𝒜 Y Ξ I N n} {y₀ : Y} (g : S.Stabilizer y₀) : κ ≃ₐ[S.L (S.xi y₀)] κ :=
  AlgEquiv.ofRingEquiv (f := (S.res g.val).toRingEquiv) fun x => S.residueAction_eq_self_of_smul_eq g.smul_eq_self x x.2

theorem exists_stabilizer_smul_eq_algEquiv {y₀ : Y} (τ : κ ≃ₐ[S.L (S.xi y₀)] κ) :
    ∃ g : S.Stabilizer y₀, ∀ c, g • c = τ c := by
  obtain ⟨g, h1, h2⟩ := S.lift y₀ (τ.restrictScalars k) fun c hc => τ.commutes ⟨c, hc⟩
  exact ⟨Stabilizer.mk S g h1, fun c => by rw [Stabilizer.smul_def, Stabilizer.val_mk, h2]; rfl⟩

theorem isHomogeneousMatroidAction_stabilizer [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) (y₀ : Y) :
    IsHomogeneousMatroidAction (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) := by
  have hG := algebraicMatroidIsHomogeneous (S.L (S.xi y₀)) κ fun h => hinf ((isRkFinite_intermediateField_iff (S.L_fin _)).1 h)
  refine ⟨rfl, fun g T => hG.eRk_smul g.residueAlgEquiv T, fun g T => hG.closure_smul g.residueAlgEquiv T,
    fun A B C fA fB fC => ?_, fun A B C σ hA fB fC hσ i1 i2 => ?_, hG.canon⟩
  · obtain ⟨τ, h1, h2⟩ := hG.free A B C fA fB fC
    obtain ⟨g, hg⟩ := S.exists_stabilizer_smul_eq_algEquiv τ
    refine ⟨g, mem_fixingSubgroup_iff.2 fun a ha => (hg a).trans (mem_fixingSubgroup_iff.1 h1 a ha), ?_⟩
    have : g • C = τ • C := image_congr fun c _ => hg c
    rwa [this]
  · obtain ⟨τ, h1, h2⟩ := hG.stat A B C σ.residueAlgEquiv hA fB fC (mem_fixingSubgroup_iff.2 ((mem_fixingSubgroup_iff (σ := σ)).1 hσ)) i1 i2
    obtain ⟨g, hg⟩ := S.exists_stabilizer_smul_eq_algEquiv τ
    exact ⟨g, mem_fixingSubgroup_iff.2 fun a ha => (hg a).trans (mem_fixingSubgroup_iff.1 h1 a ha),
      fun x hx => (hg x).trans (h2 x hx)⟩

theorem hasBoundedSupport_finiteRankSupportSubgroup (y₀ : Y) :
    HasBoundedSupport (S.Stabilizer y₀) (AlgebraicIndependent.matroid (S.L (S.xi y₀)) κ) (S.finiteRankSupportSubgroup y₀) n := by
  intro γ
  obtain ⟨T, fT, hT⟩ := γ.2.2
  obtain ⟨A, h1, h2, h3⟩ := S.bound y₀ (γ.1 (S.basePoint y₀)).1 T fT fun g hg hc => by
    have := hT (Stabilizer.mk S g hg) hc (S.basePoint y₀)
    rw [smul_basePoint] at this
    exact (congrArg Subtype.val this).symm
  exact ⟨A, h1, h2, supports_iff_forall_fixingSubgroup.2 fun g hg =>
    (finiteRankSupportSubgroup.smul_eq_self_iff S g γ).2 (h3 _ g.smul_eq_self (mem_fixingSubgroup_iff.1 hg))⟩

end MoveSystem

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
