import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AbsorbingWordExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.FiberGroupAction

open Set Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid (algebraicMatroid)

namespace WordSupport
variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem k κ 𝒜 Y Ξ I N n)

def SupportsUnderStabilizer (y : Y) (D : Set κ) (z : Y) : Prop :=
  ∀ g : 𝒜, g • y = y → (∀ c ∈ D, S.res g c = c) → g • z = z

theorem supportsUnderStabilizer_smul {y z : Y} {D : Set κ} (h : SupportsUnderStabilizer S y D z) (g : 𝒜) :
    SupportsUnderStabilizer S (g • y) (S.res g '' D) (g • z) := by
  intro s hs hD
  have := h (g⁻¹ * s * g) (by rw [mul_smul, mul_smul, hs, inv_smul_smul]) fun c hc => by
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hD _ ⟨c, hc, rfl⟩,
      S.residueAction_inv_residueAction]
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this

def HasWordSupportOfRelRank (u : List (I × Bool)) (r : ℕ) (y : Y) (B : Set κ) : Prop :=
  (algebraicMatroid k κ).IsRkFinite B ∧ (S.L (S.xi y) : Set κ) ⊆ B ∧
    ∃ (a : Fin u.length → Fin N → κ) (T : Set κ), IsGenericBlock k B a ∧ (algebraicMatroid k κ).IsRkFinite T ∧
      SupportsUnderStabilizer S y (B ∪ T) (S.evalWord u a y) ∧ relativeRank (algebraicMatroid k κ) T B = r

theorem hasWordSupportOfRelRank_smul {u : List (I × Bool)} {r : ℕ} {y : Y} {B : Set κ} (h : HasWordSupportOfRelRank S u r y B) (g : 𝒜) :
    HasWordSupportOfRelRank S u r (g • y) (S.res g '' B) := by
  obtain ⟨fB, hL, a, T, ha, fT, hs, hr⟩ := h
  refine ⟨isRkFinite_image_algEquiv _ fB, by rw [S.residueField_grade_smul]; exact image_mono hL, _, S.res g '' T,
    ha.image fB (S.res g), isRkFinite_image_algEquiv _ fT, ?_, by rw [relativeRank_image_algEquiv, hr]⟩
  rw [← image_union, ← S.smul_evalWord g u a y (ha.of_subset fB hL)]
  exact supportsUnderStabilizer_smul S hs g

noncomputable def minWordSupportRelRank (u : List (I × Bool)) : ℕ := sInf {r | ∃ y B, HasWordSupportOfRelRank S u r y B}

theorem minWordSupportRelRank_le {u : List (I × Bool)} {r : ℕ} {y : Y} {B : Set κ} (h : HasWordSupportOfRelRank S u r y B) :
    minWordSupportRelRank S u ≤ r := Nat.sInf_le ⟨y, B, h⟩

theorem exists_hasWordSupportOfRelRank_le (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) (u : List (I × Bool)) (y : Y) :
    ∃ r ≤ n, HasWordSupportOfRelRank S u r y (S.L (S.xi y)) := by
  obtain ⟨a, ha⟩ := exists_isGenericBlock hinf (S.L_fin (S.xi y)) (Fin u.length) N
  obtain ⟨T, -, h2, h3⟩ := S.bound y (S.evalWord u a y) (blockRange a) (isRkFinite_blockRange _ a) fun g hg hc => by
    rw [S.smul_evalWord_of_residueAction_eq_self u ha fun i j => hc _ (mem_blockRange a i j), hg]
  have fT' : (algebraicMatroid (S.L (S.xi y)) κ).IsRkFinite T :=
    Matroid.eRk_lt_top_iff.1 (h2.trans_lt (ENat.natCast_lt_top n))
  have fT := (isRkFinite_intermediateField_iff (S.L_fin _)).1 fT'
  refine ⟨_, ?_, S.L_fin _, subset_rfl, a, T, ha, fT,
    fun g hg hc => h3 g hg fun c h => hc c (Or.inr h), rfl⟩
  rw [← cast_natRank fT', natRank_intermediateField_eq_relativeRank (S.L_fin _) fT] at h2
  exact_mod_cast h2

theorem exists_minWordSupportRelRank_max (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) (y : Y) :
    ∃ u, ∀ u', minWordSupportRelRank S u' ≤ minWordSupportRelRank S u := by
  have hb : BddAbove (range (minWordSupportRelRank S)) := ⟨n, by
    rintro _ ⟨u, rfl⟩
    obtain ⟨r, h1, h2⟩ := exists_hasWordSupportOfRelRank_le S hinf u y
    exact (minWordSupportRelRank_le S h2).trans h1⟩
  obtain ⟨u, hu⟩ := Nat.sSup_mem (range_nonempty (minWordSupportRelRank S)) hb
  exact ⟨u, fun u' => hu ▸ le_csSup hb ⟨u', rfl⟩⟩

theorem exists_hasWordSupportOfRelRank_isIndepOver [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ)
    (u : List (I × Bool)) (y : Y) {E : Set κ} (fE : (algebraicMatroid k κ).IsRkFinite E) :
    ∃ B, HasWordSupportOfRelRank S u (minWordSupportRelRank S u) y B ∧ IsIndepOver (algebraicMatroid k κ) B (S.L (S.xi y)) E := by
  obtain ⟨r, -, hr⟩ := exists_hasWordSupportOfRelRank_le S hinf u y
  obtain ⟨y₁, B₁, h₁⟩ : minWordSupportRelRank S u ∈ {r | ∃ y B, HasWordSupportOfRelRank S u r y B} := Nat.sInf_mem ⟨r, y, _, hr⟩
  obtain ⟨g, rfl⟩ := S.trans y₁ y
  have h₂ := hasWordSupportOfRelRank_smul S h₁ g
  obtain ⟨σ, h1, h2⟩ := (algebraicMatroidIsHomogeneous k κ hinf).free _ E _ (S.L_fin (S.xi (g • y₁))) fE h₂.1
  obtain ⟨s, hs, rfl⟩ := S.lift (g • y₁) σ (mem_fixingSubgroup_iff.1 h1)
  have h₃ := hasWordSupportOfRelRank_smul S h₂ s
  rw [hs] at h₃
  exact ⟨_, h₃, h2⟩

theorem exists_smul_evalWord_eq_of_isGenericBlock [IsAlgClosed κ] (u : List (I × Bool)) {y : Y} {B : Set κ}
    (fB : (algebraicMatroid k κ).IsRkFinite B) (hL : (S.L (S.xi y) : Set κ) ⊆ B)
    {α β : Fin u.length → Fin N → κ} (hα : IsGenericBlock k B α) (hβ : IsGenericBlock k B β) :
    ∃ g : 𝒜, g • y = y ∧ (∀ c ∈ (algebraicMatroid k κ).closure B, S.res g c = c) ∧
      g • S.evalWord u α y = S.evalWord u β y := by
  obtain ⟨τ, h1, h2⟩ := IsGenericBlock.exists_algEquiv_fixing_closure_map_eq fB hα hβ
  obtain ⟨g, hg, rfl⟩ := S.lift y τ fun c hc => h1 c (subset_closure_of_subset rfl hL hc)
  refine ⟨g, hg, h1, ?_⟩
  rw [S.smul_evalWord g u α y (hα.of_subset fB hL), hg]
  simp only [h2]

theorem supportsUnderStabilizer_image_residueAction {y z : Y} {B T : Set κ} (h : SupportsUnderStabilizer S y (B ∪ T) z) {g : 𝒜} (hg : g • y = y)
    (hB : ∀ c ∈ (algebraicMatroid k κ).closure B, S.res g c = c) :
    SupportsUnderStabilizer S y (B ∪ S.res g '' T) (g • z) ∧ relativeRank (algebraicMatroid k κ) (S.res g '' T) B = relativeRank (algebraicMatroid k κ) T B := by
  have e : S.res g '' B = B := by
    rw [image_congr fun c hc => hB c (subset_closure_of_subset rfl subset_rfl hc), image_id']
  have h1 := supportsUnderStabilizer_smul S h g
  have h2 := relativeRank_image_algEquiv (S.res g) T B
  rw [image_union, hg, e] at h1
  rw [e] at h2
  exact ⟨h1, h2⟩

theorem isGeneric_union_of_isIndepOver {J : Type*} [Finite J] {B₀ L₀ E A : Set κ} {x : J → κ}
    (f0 : (algebraicMatroid k κ).IsRkFinite B₀) (fL : (algebraicMatroid k κ).IsRkFinite L₀) (fE : (algebraicMatroid k κ).IsRkFinite E)
    (hi : IsIndepOver (algebraicMatroid k κ) B₀ L₀ E) (h1 : L₀ ⊆ (algebraicMatroid k κ).closure A)
    (h2 : A ⊆ (algebraicMatroid k κ).closure (L₀ ∪ E)) (h3 : range x ⊆ (algebraicMatroid k κ).closure (L₀ ∪ E))
    (hx : IsGeneric k A x) : IsGeneric k (A ∪ B₀) x := by
  have fA := isRkFinite_of_subset_closure (fL.union fE) h2
  refine hx.union_of_isIndepOver fA f0 (((hi.mono_base rfl f0 fL fE h1 h2).symm).mono_left rfl fE fA f0 ?_)
  exact subset_closure_trans h3 (union_subset (subset_closure_mono_right h1 subset_union_left)
    (subset_closure_of_subset rfl subset_union_right))

theorem smul_eq_self_of_smul_move_eq {g : 𝒜} (i : I) (b : Bool) {a : Fin N → κ} {y : Y} (h : S.IsLegal y a)
    (hg : ∀ j, S.res g (a j) = a j) (e : g • S.mv (i, b) a y = S.mv (i, b) a y) : g • y = y := by
  have := S.smul_move_of_residueAction_eq (i, !b) (h.move (i, b)) hg
  rwa [e, S.move_not_move_self i b h] at this

theorem exists_superset_smul_evalWord_eq_evalWord_move [IsAlgClosed κ] (hinf : ¬ (algebraicMatroid k κ).IsRkFinite univ) (hG : ∀ i, S.HasComposableMoves i)
    {u : List (I × Bool)} (hmax : ∀ u', minWordSupportRelRank S u' ≤ minWordSupportRelRank S u) (i : I) {y : Y} {c : Fin N → κ}
    {B : Set κ} (hc : S.IsLegal y c) (fB : (algebraicMatroid k κ).IsRkFinite B)
    (hL : (S.L (S.xi y) : Set κ) ⊆ B) (hcB : range c ⊆ B) {a₁ : Fin u.length → Fin N → κ}
    (ha₁ : IsGenericBlock k B a₁) :
    ∃ B₃, B ⊆ B₃ ∧ (algebraicMatroid k κ).IsRkFinite B₃ ∧ IsGenericBlock k B₃ a₁ ∧ ∀ a a', IsGenericBlock k B₃ a → IsGenericBlock k B₃ a' →
      ∃ g : 𝒜, g • y = y ∧ (∀ x ∈ B₃, S.res g x = x) ∧
        g • S.evalWord u a y = S.evalWord u a' (S.mv (i, true) c y) := by
  have fa₁ := isRkFinite_blockRange (algebraicMatroid k κ) a₁
  have fL := S.L_fin (S.xi y)
  obtain ⟨b, hb⟩ := exists_isGeneric hinf (fB.union fa₁) (Fin N)
  have fb := isRkFinite_range (algebraicMatroid k κ) b
  have lb : S.IsLegal y b := S.isLegal_iff_isGeneric.2 (hb.of_subset (fB.union fa₁) (hL.trans subset_union_left))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = S.mv (i, false) b y := ⟨_, rfl⟩
  have lb₀ : S.IsLegal y₀ b := hy₀ ▸ lb.move _
  have ey : S.mv (i, true) b y₀ = y := hy₀ ▸ S.move_not_move_self i false lb
  have fL₀ := S.L_fin (S.xi y₀)
  have hL₀ : (S.L (S.xi y₀) : Set κ) ⊆ (algebraicMatroid k κ).closure (S.L (S.xi y) ∪ range b) :=
    hy₀ ▸ S.residueField_move_subset_closure _ lb
  have hL₀' := subset_closure_mono_right hL₀ (union_subset_union_left (range b) hL)
  have gc : IsGeneric k (S.L (S.xi y) ∪ range b) c := IsGeneric.exchange fL (S.isLegal_iff_isGeneric.1 hc)
    (hb.of_subset (fB.union fa₁) ((union_subset hL hcB).trans subset_union_left))
  have gbc : IsGeneric k (S.L (S.xi y₀)) (Sum.elim b c) := (isGeneric_sumElim_iff fL₀).2 ⟨S.isLegal_iff_isGeneric.1 lb₀,
    gc.of_subset_closure (fL.union fb) (union_subset hL₀ (subset_closure_of_subset rfl subset_union_right))⟩
  obtain ⟨m, hm, gm, em⟩ := hG i y₀ b c ((isGeneric_intermediateField_iff_algebraicIndependent _).1 gbc)
  rw [ey] at em
  have gm' : IsGeneric k (S.L (S.xi y₀)) m :=
    ((isGeneric_intermediateField_iff_algebraicIndependent _).2 gm).comp Sum.inr Sum.inr_injective
  have hm' : range m ⊆ (algebraicMatroid k κ).closure (B ∪ range b) := by
    rintro _ ⟨j, rfl⟩
    exact subset_closure_trans (sup_adjoin_subset_closure_union _ _) (union_subset hL₀' (subset_closure_of_subset rfl
      (union_subset subset_union_right (hcB.trans subset_union_left)))) (hm j)
  have fE := (fB.union fb).union fa₁
  obtain ⟨B₀, ⟨f0, hB₀, a₀, T₀, ha₀, fT₀, s₀, r₀⟩, hi⟩ :=
    exists_hasWordSupportOfRelRank_isIndepOver S hinf ((i, true) :: u) y₀ fE
  have sE : B ∪ range b ⊆ S.L (S.xi y₀) ∪ (B ∪ range b ∪ blockRange a₁) :=
    subset_union_left.trans subset_union_right
  have g0 : ∀ x : Fin N → κ, IsGeneric k (S.L (S.xi y₀)) x →
      range x ⊆ (algebraicMatroid k κ).closure (B ∪ range b) → IsGeneric k B₀ x := fun x h1 h2 =>
    (isGeneric_union_of_isIndepOver f0 fL₀ fE hi (subset_closure_of_subset rfl subset_rfl) (subset_closure_of_subset rfl subset_union_left)
      (subset_closure_mono_right h2 sE) h1).of_subset (fL₀.union f0) subset_union_right
  have f3 := (fB.union fb).union f0
  refine ⟨B ∪ range b ∪ B₀, subset_union_left.trans subset_union_left, f3, ?_,
    fun a a' ha ha' => ?_⟩
  · exact isGeneric_union_of_isIndepOver f0 fL₀ fE hi hL₀' (subset_closure_of_subset rfl sE)
      (subset_closure_of_subset rfl (subset_union_right.trans subset_union_right)) (IsGeneric.exchange fB ha₁ hb)
  have cons : ∀ (x : Fin N → κ) (a : Fin u.length → Fin N → κ), IsGeneric k (S.L (S.xi y₀)) x →
      range x ⊆ (algebraicMatroid k κ).closure (B ∪ range b) → IsGenericBlock k (B ∪ range b ∪ B₀) a →
      IsGenericBlock k B₀ (Fin.cons x a : Fin (u.length + 1) → Fin N → κ) := fun x a h1 h2 h3 =>
    (isGenericBlock_succ_iff f0).2 ⟨g0 x h1 h2, h3.of_subset_closure f3 (union_subset (subset_closure_of_subset rfl subset_union_right)
      (subset_closure_mono_right h2 subset_union_left))⟩
  have hα := cons b a (S.isLegal_iff_isGeneric.1 lb₀) (subset_closure_of_subset rfl subset_union_right) ha
  have hβ := cons m a' gm' hm' ha'
  obtain ⟨g₀, y0, c0, e0⟩ := exists_smul_evalWord_eq_of_isGenericBlock S ((i, true) :: u) f0 hB₀ ha₀ hα
  obtain ⟨g₁, y1, c1, e1⟩ := exists_smul_evalWord_eq_of_isGenericBlock S ((i, true) :: u) f0 hB₀ hα hβ
  obtain ⟨s, r⟩ := supportsUnderStabilizer_image_residueAction S s₀ y0 c0
  have fT := isRkFinite_image_algEquiv (S.res g₀) fT₀
  rw [r₀] at r
  rw [e0] at s
  generalize S.res g₀ '' T₀ = T at s r fT
  obtain ⟨s', r'⟩ := supportsUnderStabilizer_image_residueAction S s y1 c1
  rw [e1] at s'
  have fT' := isRkFinite_image_algEquiv (S.res g₁) fT
  have z1 : S.evalWord ((i, true) :: u) (Fin.cons b a : Fin (u.length + 1) → Fin N → κ) y₀ =
      S.evalWord u a y := by rw [← ey]; rfl
  have z2 : S.evalWord ((i, true) :: u) (Fin.cons m a' : Fin (u.length + 1) → Fin N → κ) y₀ =
      S.evalWord u a' (S.mv (i, true) c y) := by rw [em]; rfl
  rw [z1] at s e1
  rw [z2] at s' e1
  have fixy₀ : ∀ g : 𝒜, g • y = y → (∀ x ∈ B ∪ range b ∪ B₀, S.res g x = x) → g • y₀ = y₀ :=
    fun g h1 h2 => smul_eq_self_of_smul_move_eq S i true lb₀ (fun j => h2 _ (Or.inl (Or.inr ⟨j, rfl⟩)))
      (by rwa [ey])
  have low : minWordSupportRelRank S u ≤ relativeRank (algebraicMatroid k κ) T (B ∪ range b ∪ B₀) := minWordSupportRelRank_le S (y := y)
    ⟨f3, hL.trans (subset_union_left.trans subset_union_left), a, T, ha, fT, fun g h1 h2 =>
      s g (fixy₀ g h1 fun x hx => h2 x (Or.inl hx)) fun x hx =>
        h2 x (hx.imp_left Or.inr), rfl⟩
  have sc : B ∪ range b ∪ B₀ ⊆ (algebraicMatroid k κ).closure (B ∪ range b ∪ B₀) := subset_closure_of_subset rfl subset_rfl
  have low' : minWordSupportRelRank S u ≤ relativeRank (algebraicMatroid k κ) (S.res g₁ '' T) (B ∪ range b ∪ B₀) := by
    rw [← relativeRank_closure_right]
    refine minWordSupportRelRank_le S (y := S.mv (i, true) c y) ⟨f3.closure, subset_closure_mono_right (S.residueField_move_subset_closure _ hc)
      ((union_subset hL hcB).trans (subset_union_left.trans subset_union_left)), a', _,
      ha'.of_subset_closure f3 subset_rfl, fT', fun g h1 h2 => ?_, rfl⟩
    have h3 := smul_eq_self_of_smul_move_eq S i true hc
      (fun j => h2 _ (Or.inl (sc (Or.inl (Or.inl (hcB ⟨j, rfl⟩)))))) h1
    exact s' g (fixy₀ g h3 fun x hx => h2 x (Or.inl (sc hx))) fun x hx =>
      h2 x (hx.imp_left fun h => sc (Or.inr h))
  have ind : ∀ T : Set κ, (algebraicMatroid k κ).IsRkFinite T → relativeRank (algebraicMatroid k κ) T B₀ = minWordSupportRelRank S ((i, true) :: u) →
      minWordSupportRelRank S u ≤ relativeRank (algebraicMatroid k κ) T (B ∪ range b ∪ B₀) →
      IsIndepOver (algebraicMatroid k κ) T ((algebraicMatroid k κ).closure B₀) (B ∪ range b ∪ B₀) := fun T h1 h2 h3 => by
    rw [isIndepOver_closure_base_iff, isIndepOver_iff_relativeRank_le rfl h1 f0 f3,
      union_eq_self_of_subset_left subset_union_right, h2]
    exact (hmax _).trans h3
  obtain ⟨τ, t1, t2⟩ := (algebraicMatroidIsHomogeneous k κ hinf).stat _ _ T (S.res g₁) (isFiniteRankFlat_closure f0) f3 fT
    (mem_fixingSubgroup_iff.2 c1) (ind T fT r low) (ind _ fT' (r'.trans r) low')
  have t3 : ∀ x ∈ B ∪ range b ∪ B₀, τ x = x := fun x hx => mem_fixingSubgroup_iff.1 t1 x (Or.inr hx)
  obtain ⟨g, hg, rfl⟩ := S.lift y τ fun x hx => t3 x (Or.inl (Or.inl (hL hx)))
  refine ⟨g, hg, t3, ?_⟩
  have := s (g₁⁻¹ * g) (by rw [mul_smul, fixy₀ g hg t3, inv_smul_eq_iff, y1]) (by
    intro x hx
    have : S.res g x = S.res g₁ x := by
      rcases hx with hx | hx
      · rw [t3 x (Or.inr hx), c1 x (subset_closure_of_subset rfl subset_rfl hx)]
      · exact t2 x hx
    rw [map_mul, AlgEquiv.mul_apply, this, S.residueAction_inv_residueAction])
  rwa [mul_smul, inv_smul_eq_iff, e1] at this

theorem evalWord_move_eq_of_grade_eq {u : List (I × Bool)} {l : I × Bool} {y : Y} {c : Fin N → κ} {B : Set κ}
    (hc : S.IsLegal y c) (fB : (algebraicMatroid k κ).IsRkFinite B) (hL : (S.L (S.xi y) : Set κ) ⊆ B)
    (hcB : range c ⊆ B) {a a' : Fin u.length → Fin N → κ} (ha : IsGenericBlock k B a) (ha' : IsGenericBlock k B a')
    (e : S.evalWord u a y = S.evalWord u a' (S.mv l c y)) (y' : Y) (h : S.xi y' = S.xi y) :
    S.evalWord u a y' = S.evalWord u a' (S.mv l c y') := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' h.symm
  rw [← S.smul_evalWord_of_mem_fiberGroup hg u (ha.of_subset fB hL), ← S.smul_move_of_mem_fiberGroup hg l hc, ← S.smul_evalWord_of_mem_fiberGroup hg u
    (ha'.of_subset_closure fB (subset_closure_mono_right (S.residueField_move_subset_closure l hc) (union_subset hL hcB))), e]

end WordSupport

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordSupport
universe u v w x

theorem existsAbsorbingWord : ExistsAbsorbingWord.{u, v, w, x} := by
  intro k κ 𝒜 Y Ξ I _ _ _ _ _ _ _ N n S hinf hG
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₁⟩⟩
  · exact ⟨[], fun _ y => hY.elim y⟩
  obtain ⟨u, hmax⟩ := exists_minWordSupportRelRank_max S hinf y₁
  refine ⟨u, fun i y c B hc fB hL hcB => ⟨fun a ha => ?_, fun a' ha' => ?_⟩⟩
  · obtain ⟨B₃, hB, f3, h1, h2⟩ := exists_superset_smul_evalWord_eq_evalWord_move S hinf hG hmax i hc fB hL hcB ha
    obtain ⟨g, g1, g2, g3⟩ := h2 a a h1 h1
    have g2' : ∀ x ∈ B, S.res g⁻¹ x = x := fun x hx => by
      conv_lhs => rw [← g2 x (hB hx)]
      exact S.residueAction_inv_residueAction g x
    have h3 := ha.map_of_forall_mem_eq_self fB _ g2'
    refine ⟨_, h3, evalWord_move_eq_of_grade_eq S hc fB hL hcB ha h3 ?_⟩
    have h4 := S.smul_evalWord g⁻¹ u a _
      (ha.of_subset_closure fB (subset_closure_mono_right (S.residueField_move_subset_closure (i, true) hc) (union_subset hL hcB)))
    rw [S.smul_move_of_residueAction_eq _ hc fun j => g2' _ (hcB ⟨j, rfl⟩), ← g3, inv_smul_smul,
      (inv_smul_eq_iff.2 g1.symm : g⁻¹ • y = y)] at h4
    exact h4
  · obtain ⟨B₃, hB, f3, h1, h2⟩ := exists_superset_smul_evalWord_eq_evalWord_move S hinf hG hmax i hc fB hL hcB ha'
    obtain ⟨g, g1, g2, g3⟩ := h2 a' a' h1 h1
    have h3 := ha'.map_of_forall_mem_eq_self fB _ fun x hx => g2 x (hB hx)
    refine ⟨_, h3, evalWord_move_eq_of_grade_eq S hc fB hL hcB h3 ha' ?_⟩
    rw [← g3, S.smul_evalWord g u a' y (ha'.of_subset fB hL), g1]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
