import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LeastSupport

open Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

namespace TypeStabilizer
variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {n : ℕ} {A B : Set κ}

lemma isIndepOver_leastSupport_mul (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) {D : Set κ} (fA : M.IsRkFinite A)
    (hDRkFinite : M.IsRkFinite D) {s x : G} (hs : leastSupport Γ M s ⊆ D) (hx : IsIndepOver M (leastSupport Γ M x) A D)
    (hr : natRelRank Γ M A (s * x) ≤ natRelRank Γ M A x) : IsIndepOver M (leastSupport Γ M (s * x)) A D := by
  rw [isIndepOver_leastSupport_iff_natRelRank_le hG hF fA hDRkFinite, natRelRank_mul_left hG hF (fA.union hDRkFinite)
    (subset_closure_of_subset hG.ground (hs.trans subset_union_right)), (isIndepOver_leastSupport_iff_natRelRank_eq hG hF fA hDRkFinite x).1 hx]
  exact hr

def typeStabilizer (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (x₀ : G) : Subgroup G where
  carrier := {s | ∀ x ∈ typeOrbit Γ A x₀, IsIndepOver M (leastSupport Γ M x) A (leastSupport Γ M s) → s * x ∈ typeOrbit Γ A x₀}
  one_mem' := fun x hx _ => by rwa [one_mul]
  mul_mem' := by
    intro s t hs ht x hx hi
    have hE := hG.ground
    have fA := hA.isRkFinite
    have fs := isRkFinite_leastSupport hG hF s
    have ft := isRkFinite_leastSupport hG hF t
    have fst := isRkFinite_leastSupport hG hF (s * t)
    obtain ⟨x', hx', hi'⟩ := exists_mem_typeOrbit_isIndepOver hG hF fA (fst.union (fs.union ft)) x₀
    have fx' := isRkFinite_leastSupport hG hF x'
    have h1 := ht x' hx' (hi'.mono hE fx' fA (fst.union (fs.union ft)) subset_rfl
      (subset_union_right.trans subset_union_right))
    have h2 := isIndepOver_leastSupport_mul hG hF fA (fst.union (fs.union ft)) (s := t)
      (subset_union_right.trans subset_union_right) hi'
      (by rw [natRelRank_eq_of_mem_typeOrbit hG h1, natRelRank_eq_of_mem_typeOrbit hG hx'])
    have h3 := hs _ h1 (h2.mono hE (isRkFinite_leastSupport hG hF _) fA (fst.union (fs.union ft)) subset_rfl
      (subset_union_left.trans subset_union_right))
    obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_union_of_isIndepOver hG hF hA fst (mem_typeOrbit_trans hx (mem_typeOrbit_symm hx'))
      (hi'.mono hE fx' fA (fst.union (fs.union ft)) subset_rfl subset_union_left) hi
    have := smul_mem_typeOrbit (mem_fixingSubgroup_of_subset hτ subset_union_left) h3
    rwa [← mul_assoc, smul_mul', smul_eq_self_of_leastSupport_subset hG hF hτ subset_union_right] at this
  inv_mem' := by
    intro s hs x hx hi
    rw [leastSupport_inv] at hi
    have fs := isRkFinite_leastSupport hG hF s
    have h1 := hs x hx hi
    have h2 := isIndepOver_leastSupport_mul hG hF hA.isRkFinite fs subset_rfl hi
      (by rw [natRelRank_eq_of_mem_typeOrbit hG h1, natRelRank_eq_of_mem_typeOrbit hG hx])
    obtain ⟨τ, hτ, e⟩ := mem_typeOrbit_union_of_isIndepOver hG hF hA fs (mem_typeOrbit_trans hx (mem_typeOrbit_symm h1)) h2 hi
    rw [smul_mul', smul_eq_self_of_leastSupport_subset hG hF hτ subset_union_right] at e
    rw [← eq_inv_mul_iff_mul_eq.2 e]
    exact smul_mem_typeOrbit (mem_fixingSubgroup_of_subset hτ subset_union_left) hx

lemma mem_typeStabilizer_of_mul_mem_typeOrbit (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) {x₀ s x : G}
    (hx : x ∈ typeOrbit Γ A x₀) (hi : IsIndepOver M (leastSupport Γ M x) A (leastSupport Γ M s)) (h : s * x ∈ typeOrbit Γ A x₀) :
    s ∈ typeStabilizer hG hF hA x₀ := by
  intro y hy hi'
  obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_union_of_isIndepOver hG hF hA (isRkFinite_leastSupport hG hF s)
    (mem_typeOrbit_trans hy (mem_typeOrbit_symm hx)) hi hi'
  have := smul_mem_typeOrbit (mem_fixingSubgroup_of_subset hτ subset_union_left) h
  rwa [smul_mul', smul_eq_self_of_leastSupport_subset hG hF hτ subset_union_right] at this

lemma mul_inv_mem_typeStabilizer (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) {x₀ a a' x : G}
    (ha : a' ∈ typeOrbit Γ A a) (hx : x ∈ typeOrbit Γ A x₀) (h1 : IsIndepOver M (leastSupport Γ M x) A (leastSupport Γ M a))
    (h2 : IsIndepOver M (leastSupport Γ M a') A (leastSupport Γ M a ∪ leastSupport Γ M x))
    (hr : natRelRank Γ M A (a' * a⁻¹ * x) ≤ natRelRank Γ M A x) : a' * a⁻¹ ∈ typeStabilizer hG hF hA x₀ := by
  have hE := hG.ground
  have fA := hA.isRkFinite
  have fa := isRkFinite_leastSupport hG hF a
  have fa' := isRkFinite_leastSupport hG hF a'
  have fx := isRkFinite_leastSupport hG hF x
  have fu := isRkFinite_leastSupport hG hF (a⁻¹ * x)
  have i1 : IsIndepOver M (leastSupport Γ M a') A (leastSupport Γ M (a⁻¹ * x)) := by
    refine h2.mono_right hE fa' fA (fa.union fx) (subset_closure_mono_right ?_ subset_union_right)
    simpa only [leastSupport_inv] using leastSupport_mul_subset_closure hG hF a⁻¹ x
  have r1 : natRelRank Γ M A (a⁻¹ * x) ≤ natRelRank Γ M A x := by
    rw [← (isIndepOver_leastSupport_iff_natRelRank_eq hG hF fA fa' _).1 i1.symm,
      ← natRelRank_mul_left hG hF (fA.union fa') (subset_closure_of_subset hE subset_union_right), ← mul_assoc]
    exact (natRelRank_le_of_subset hG hF (fA.union fa') subset_union_left _).trans hr
  have i2 := isIndepOver_leastSupport_mul hG hF fA fa (s := a⁻¹) (leastSupport_inv a).subset h1 r1
  obtain ⟨τ, hτ, e⟩ := mem_typeOrbit_union_of_isIndepOver hG hF hA fu ha i2.symm i1
  refine mem_typeStabilizer_of_mul_mem_typeOrbit hG hF hA hx ?_ ?_
  · have i3 : IsIndepOver M (leastSupport Γ M a') (A ∪ leastSupport Γ M a) (leastSupport Γ M x) :=
      (h2.mono_base hE fa' fA (fa.union fx) (subset_closure_of_subset hE subset_union_left)
        (subset_closure_of_subset hE (union_subset_union_right _ subset_union_left))).mono hE fa' (fA.union fa)
        (fa.union fx) subset_rfl subset_union_right
    have i4 := h1.trans fx fA fa fa' i3.symm
    refine i4.mono_right hE fx fA (fa.union fa') (subset_closure_mono_right ?_ subset_union_right)
    simpa only [leastSupport_inv, union_comm] using leastSupport_mul_subset_closure hG hF a' a⁻¹
  · have := smul_mem_typeOrbit (mem_fixingSubgroup_of_subset hτ subset_union_left) hx
    rwa [← mul_inv_cancel_left a x, smul_mul', e,
      smul_eq_self_of_leastSupport_subset hG hF hτ subset_union_right, ← mul_assoc] at this

lemma connectedSubgroup_le_typeStabilizer (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) {g x₀ : G}
    (h0 : x₀ ∈ connectedSubgroup Γ A g) (hmax : ∀ h ∈ connectedSubgroup Γ A g, natRelRank Γ M A h ≤ natRelRank Γ M A x₀) :
    connectedSubgroup Γ A g ≤ typeStabilizer hG hF hA x₀ := by
  refine connectedSubgroup_le_of_forall_mul_inv_mem fun b hb a ha => ?_
  have hE := hG.ground
  have fA := hA.isRkFinite
  have fa := isRkFinite_leastSupport hG hF a
  have fb := isRkFinite_leastSupport hG hF b
  obtain ⟨x, hx, i1⟩ := exists_mem_typeOrbit_isIndepOver hG hF fA (fa.union fb) x₀
  have fx := isRkFinite_leastSupport hG hF x
  obtain ⟨c, hc, i2⟩ := exists_mem_typeOrbit_isIndepOver hG hF fA ((fa.union fb).union fx) g
  have fc := isRkFinite_leastSupport hG hF c
  have key : ∀ d ∈ typeOrbit Γ A g, leastSupport Γ M d ⊆ leastSupport Γ M a ∪ leastSupport Γ M b →
      c * d⁻¹ ∈ typeStabilizer hG hF hA x₀ := fun d hd hs =>
    mul_inv_mem_typeStabilizer hG hF hA (mem_typeOrbit_trans hc (mem_typeOrbit_symm hd)) hx
      (i1.mono hE fx fA (fa.union fb) subset_rfl hs)
      (i2.mono hE fc fA ((fa.union fb).union fx) subset_rfl (union_subset_union_left _ hs))
      (by
        rw [natRelRank_eq_of_mem_typeOrbit hG hx]
        exact hmax _ (mul_mem (mul_inv_mem_connectedSubgroup hc hd) (typeOrbit_subset_connectedSubgroup subset_rfl h0 hx)))
  have := mul_mem (inv_mem (key b hb subset_union_right)) (key a ha subset_union_left)
  simpa [mul_assoc] using this

lemma exists_natRelRank_max (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (fA : M.IsRkFinite A) (H : Subgroup G) :
    ∃ x₀ ∈ H, ∀ h ∈ H, natRelRank Γ M A h ≤ natRelRank Γ M A x₀ := by
  classical
  let P : ℕ → Prop := fun k => ∃ x ∈ H, natRelRank Γ M A x = k
  obtain ⟨x₀, h0, e⟩ : P (Nat.findGreatest P n) :=
    Nat.findGreatest_spec (natRelRank_le hG hF fA 1) ⟨1, one_mem _, rfl⟩
  exact ⟨x₀, h0, fun h hh => e ▸ Nat.le_findGreatest (natRelRank_le hG hF fA h) ⟨h, hh, rfl⟩⟩

lemma genericDim_connectedSubgroup_eq (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) {g x₀ : G}
    (h0 : x₀ ∈ connectedSubgroup Γ A g) (hmax : ∀ h ∈ connectedSubgroup Γ A g, natRelRank Γ M A h ≤ natRelRank Γ M A x₀) :
    genericDim Γ M (connectedSubgroup Γ A g) = natRelRank Γ M A x₀ := by
  refine le_antisymm (iInf₂_le_of_le A hA (iSup₂_le fun h hh => ?_)) (le_iInf₂ fun B hB => ?_)
  · rw [← cast_natRelRank hG hF hA.isRkFinite]
    exact_mod_cast hmax h hh
  · obtain ⟨x, hx, i⟩ := exists_mem_typeOrbit_isIndepOver hG hF hA.isRkFinite hB.isRkFinite x₀
    refine le_iSup₂_of_le x (typeOrbit_subset_connectedSubgroup subset_rfl h0 hx) ?_
    rw [← cast_natRelRank hG hF hB.isRkFinite, ← natRelRank_eq_of_mem_typeOrbit hG hx,
      ← (isIndepOver_leastSupport_iff_natRelRank_eq hG hF hA.isRkFinite hB.isRkFinite x).1 i]
    exact_mod_cast natRelRank_le_of_subset hG hF (hA.isRkFinite.union hB.isRkFinite) subset_union_right x

lemma mul_mem_typeOrbit (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (fB : M.IsRkFinite B)
    (hAB : A ⊆ B) {g : G} {e : ℕ} (hmax : ∀ h ∈ connectedSubgroup Γ A g, natRelRank Γ M A h ≤ e) {h x : G}
    (hh : h ∈ connectedSubgroup Γ A g) (hx : x ∈ connectedSubgroup Γ A g) (r : natRelRank Γ M B x = e)
    (i : IsIndepOver M (leastSupport Γ M x) B (leastSupport Γ M h)) : h * x ∈ typeOrbit Γ B x := by
  have hE := hG.ground
  have fA := hA.isRkFinite
  have fh := isRkFinite_leastSupport hG hF h
  have fx := isRkFinite_leastSupport hG hF x
  have rA : natRelRank Γ M A x = e := le_antisymm (hmax x hx) (r ▸ natRelRank_le_of_subset hG hF fB hAB x)
  have eU : A ∪ B = B := union_eq_self_of_subset_left hAB
  have i1 : IsIndepOver M (leastSupport Γ M x) A B := by rw [isIndepOver_leastSupport_iff_natRelRank_eq hG hF fA fB, eU, r, rA]
  have i2 : IsIndepOver M (leastSupport Γ M x) A (B ∪ leastSupport Γ M h) := i1.trans fx fA fB fh (by rwa [eU])
  have h1 : h * x ∈ typeOrbit Γ A x := connectedSubgroup_le_typeStabilizer hG hF hA hx (by rwa [rA]) hh x (mem_typeOrbit_self _ _)
    (i2.mono hE fx fA (fB.union fh) subset_rfl subset_union_right)
  have i3 := isIndepOver_leastSupport_mul hG hF fA (fB.union fh) subset_union_right i2 (natRelRank_eq_of_mem_typeOrbit hG h1).le
  have := mem_typeOrbit_union_of_isIndepOver hG hF hA fB h1 i1
    (i3.mono hE (isRkFinite_leastSupport hG hF _) fA (fB.union fh) subset_rfl subset_union_left)
  rwa [eU] at this

lemma exists_smul_mem_connectedSubgroup (hG : IsHomogeneousMatroidAction Γ M) (hF : HasBoundedSupport Γ M G n) (hA : IsFiniteRankFlat M A) (fB : M.IsRkFinite B)
    (hAB : A ⊆ B) {g g' : G} (hg : g' ∈ typeOrbit Γ A g) (i : IsIndepOver M (leastSupport Γ M g') A B) {h : G}
    (hh : h ∈ connectedSubgroup Γ A g) : ∃ D, M.IsRkFinite D ∧
      ∀ σ ∈ fixingSubgroup Γ A, IsIndepOver M (σ • D) A B → σ • h ∈ connectedSubgroup Γ B g' := by
  have hE := hG.ground
  have fA := hA.isRkFinite
  have eU : A ∪ B = B := union_eq_self_of_subset_left hAB
  induction hh using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have hDRkFinite := (isRkFinite_leastSupport hG hF x).union (isRkFinite_leastSupport hG hF y)
    refine ⟨_, hDRkFinite, fun σ hσ j => ?_⟩
    have key : ∀ d ∈ typeOrbit Γ A g, leastSupport Γ M d ⊆ leastSupport Γ M x ∪ leastSupport Γ M y → σ • d ∈ typeOrbit Γ B g' := by
      intro d hd hs
      rw [← eU]
      refine mem_typeOrbit_union_of_isIndepOver hG hF hA fB (mem_typeOrbit_trans (smul_mem_typeOrbit hσ hd) (mem_typeOrbit_symm hg)) i ?_
      rw [hG.leastSupport_smul]
      exact j.mono hE (hG.isRkFinite_smul σ hDRkFinite) fA fB (smul_set_mono hs) subset_rfl
    rw [smul_mul', smul_inv']
    exact mul_inv_mem_connectedSubgroup (key x hx subset_union_left) (key y hy subset_union_right)
  | one => exact ⟨∅, .empty M, fun σ _ _ => by rw [smul_one]; exact one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨D, hDRkFinite, hD⟩ := hx
    obtain ⟨D', fD', hD'⟩ := hy
    refine ⟨_, hDRkFinite.union fD', fun σ hσ j => ?_⟩
    have f := hG.isRkFinite_smul σ (hDRkFinite.union fD')
    rw [smul_mul']
    exact mul_mem (hD σ hσ (j.mono hE f fA fB (smul_set_mono subset_union_left) subset_rfl))
      (hD' σ hσ (j.mono hE f fA fB (smul_set_mono subset_union_right) subset_rfl))
  | inv x _ hx =>
    obtain ⟨D, hDRkFinite, hD⟩ := hx
    exact ⟨D, hDRkFinite, fun σ hσ j => by rw [smul_inv']; exact inv_mem (hD σ hσ j)⟩

end TypeStabilizer

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.TypeStabilizer

universe u v w

theorem genericsOfConnectedSubgroup : GenericsOfConnectedSubgroup.{u, v, w} := by
  intro κ Γ _ _ M hG G _ _ n hF A g hA
  have hE := hG.ground
  have fA := hA.isRkFinite
  obtain ⟨x₀, h0, hmax⟩ := exists_natRelRank_max hG hF fA (connectedSubgroup Γ A g)
  have hdim := genericDim_connectedSubgroup_eq hG hF hA h0 hmax
  refine ⟨by rw [hdim]; exact_mod_cast natRelRank_le hG hF fA x₀, fun B hB hAB => ?_⟩
  have fB := hB.isRkFinite
  have eU : A ∪ B = B := union_eq_self_of_subset_left hAB
  have gen : ∀ x, IsGenericOver Γ M B (connectedSubgroup Γ A g) x ↔
      x ∈ connectedSubgroup Γ A g ∧ natRelRank Γ M B x = natRelRank Γ M A x₀ := fun x => by
    rw [IsGenericOver, hdim, ← cast_natRelRank hG hF fB, Nat.cast_inj]
  have hle : ∀ h ∈ connectedSubgroup Γ A g, natRelRank Γ M B h ≤ natRelRank Γ M A x₀ := fun h hh =>
    (natRelRank_le_of_subset hG hF fB hAB h).trans (hmax h hh)
  have genA : ∀ x ∈ typeOrbit Γ A x₀, IsIndepOver M (leastSupport Γ M x) A B → IsGenericOver Γ M B (connectedSubgroup Γ A g) x :=
    fun x hx i => (gen x).2 ⟨typeOrbit_subset_connectedSubgroup subset_rfl h0 hx, by
      rw [← natRelRank_eq_of_mem_typeOrbit hG hx, ← (isIndepOver_leastSupport_iff_natRelRank_eq hG hF fA fB x).1 i, eU]⟩
  have genB : ∀ x, IsGenericOver Γ M B (connectedSubgroup Γ A g) x → ∀ y ∈ typeOrbit Γ B x, IsGenericOver Γ M B (connectedSubgroup Γ A g) y :=
    fun x hx y hy => (gen y).2 ⟨typeOrbit_subset_connectedSubgroup hAB hx.1 hy, by
      rw [natRelRank_eq_of_mem_typeOrbit hG hy, ((gen x).1 hx).2]⟩
  have split : ∀ x, IsGenericOver Γ M B (connectedSubgroup Γ A g) x → ∀ h ∈ connectedSubgroup Γ A g,
      ∃ y ∈ typeOrbit Γ B x, ∃ z ∈ typeOrbit Γ B x, h = y * z⁻¹ := by
    intro x hx h hh
    obtain ⟨z, hz, i⟩ := exists_mem_typeOrbit_isIndepOver hG hF fB (isRkFinite_leastSupport hG hF h) x
    have gz := (gen z).1 (genB x hx z hz)
    exact ⟨h * z, mem_typeOrbit_trans (mul_mem_typeOrbit hG hF hA fB hAB hmax hh gz.1 gz.2 i) hz, z, hz, by simp⟩
  have hconn : ∀ x, IsGenericOver Γ M B (connectedSubgroup Γ A g) x → connectedSubgroup Γ B x = connectedSubgroup Γ A g := fun x hx =>
    le_antisymm (connectedSubgroup_le_connectedSubgroup_of_subset hAB hx.1) fun h hh => by
      obtain ⟨y, hy, z, hz, rfl⟩ := split x hx h hh
      exact mul_inv_mem_connectedSubgroup hy hz
  obtain ⟨x₁, hx₁, i₁⟩ := exists_mem_typeOrbit_isIndepOver hG hF fA fB x₀
  have g₁ := genA x₁ hx₁ i₁
  refine ⟨⟨x₁, g₁⟩, fun h hh => ?_, fun x y hx hy => ?_, hconn, fun h hh => ?_,
    fun g' hg i => ?_⟩
  · rw [hdim, ← cast_natRelRank hG hF fB]
    exact_mod_cast hle h hh
  · obtain ⟨z, hz, i⟩ := exists_mem_typeOrbit_isIndepOver hG hF fB (isRkFinite_leastSupport hG hF y) x
    have gz := (gen z).1 (genB x hx z hz)
    have fz := isRkFinite_leastSupport hG hF z
    have hh : y * z⁻¹ ∈ connectedSubgroup Γ A g := mul_mem hy.1 (inv_mem gz.1)
    have j : IsIndepOver M (leastSupport Γ M (y * z⁻¹)) B (leastSupport Γ M z) := by
      rw [isIndepOver_leastSupport_iff_natRelRank_le hG hF fB fz, natRelRank_mul_right hG hF (fB.union fz)
        (by rw [leastSupport_inv]; exact subset_closure_of_subset hE subset_union_right),
        (isIndepOver_leastSupport_iff_natRelRank_eq hG hF fB fz y).1 i.symm, ((gen y).1 hy).2]
      exact hle _ hh
    have := mul_mem_typeOrbit hG hF hA fB hAB hmax hh gz.1 gz.2 j.symm
    rw [inv_mul_cancel_right] at this
    exact mem_typeOrbit_trans this hz
  · obtain ⟨y, hy, z, hz, e⟩ := split x₁ g₁ h hh
    exact ⟨y, z, genB _ g₁ y hy, genB _ g₁ z hz, e⟩
  · refine le_antisymm (connectedSubgroup_le_of_forall_mul_inv_mem fun x hx y hy => mul_inv_mem_connectedSubgroup
      (mem_typeOrbit_trans (typeOrbit_anti hAB _ hx) hg) (mem_typeOrbit_trans (typeOrbit_anti hAB _ hy) hg)) ?_
    obtain ⟨D, hDRkFinite, hD⟩ := exists_smul_mem_connectedSubgroup hG hF hA fB hAB hg i h0
    have f0 := hDRkFinite.union (isRkFinite_leastSupport hG hF x₀)
    obtain ⟨σ, hσ, j⟩ := hG.free A B _ fA fB f0
    have f1 := hG.isRkFinite_smul σ f0
    have m := hD σ hσ (j.mono hE f1 fA fB (smul_set_mono subset_union_left) subset_rfl)
    have g₂ := genA (σ • x₀) ⟨σ, hσ, rfl⟩ (by
      rw [hG.leastSupport_smul]
      exact j.mono hE f1 fA fB (smul_set_mono subset_union_right) subset_rfl)
    rw [← hconn _ g₂]
    exact connectedSubgroup_le_connectedSubgroup_of_subset subset_rfl m

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
