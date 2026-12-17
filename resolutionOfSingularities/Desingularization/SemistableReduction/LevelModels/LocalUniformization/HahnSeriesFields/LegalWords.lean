import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.MoveSystemFibers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GenericOverClosure

open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
universe v
variable {k : Type*} {κ : Type v} {𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem k κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}

abbrev Letter (I κ : Type*) (N : ℕ) := ((I × Bool) × (Fin N → κ)) ⊕ κ

def applyLetter (R : S.AdditiveFamily i₀ j₀) : Letter I κ N → Y → Y
  | .inl (l, c), y => S.mv l c y
  | .inr s, y => R.rho s y

def IsLegalLetter (S : MoveSystem k κ 𝒜 Y Ξ I N n) : Letter I κ N → Y → Prop
  | .inl (_, c), y => S.IsLegal y c
  | .inr _, _ => True

def runWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Y
  | [], y => y
  | t :: w, y => runWord R w (applyLetter R t y)

def IsLegalWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Prop
  | [], _ => True
  | t :: w, y => IsLegalLetter S t y ∧ IsLegalWord R w (applyLetter R t y)

def invLetter : Letter I κ N → Letter I κ N
  | .inl ((i, b), c) => .inl ((i, !b), c)
  | .inr s => .inr (-s)

def wordInv (w : List (Letter I κ N)) : List (Letter I κ N) := (w.map invLetter).reverse

def mapLetter (τ : κ ≃ₐ[k] κ) : Letter I κ N → Letter I κ N
  | .inl (l, c) => .inl (l, fun j => τ (c j))
  | .inr s => .inr (τ s)

variable {R : S.AdditiveFamily i₀ j₀} {w w' u : List (Letter I κ N)} {y y' y₀ : Y} {t : Letter I κ N} {x : Ξ}
  {γ γ' P : Equiv.Perm Y}

lemma runWord_append (w w' : List (Letter I κ N)) (y : Y) : runWord R (w ++ w') y = runWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons t w ih => exact ih _

lemma isLegalWord_append : IsLegalWord R (w ++ w') y ↔ IsLegalWord R w y ∧ IsLegalWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => simp [IsLegalWord, runWord]
  | cons t w ih => simp [IsLegalWord, runWord, ih, and_assoc]

lemma invLetter_invLetter (t : Letter I κ N) : invLetter (invLetter t) = t := by
  rcases t with ⟨⟨i, b⟩, c⟩ | s <;> simp [invLetter]

lemma wordInv_wordInv (w : List (Letter I κ N)) : wordInv (wordInv w) = w := by
  simp [wordInv, List.map_reverse, Function.comp_def, invLetter_invLetter]

lemma wordInv_cons (t : Letter I κ N) (w : List (Letter I κ N)) : wordInv (t :: w) = wordInv w ++ [invLetter t] := by
  simp [wordInv]

lemma mapLetter_invLetter (τ : κ ≃ₐ[k] κ) (t : Letter I κ N) : mapLetter τ (invLetter t) = invLetter (mapLetter τ t) := by
  rcases t with ⟨⟨i, b⟩, c⟩ | s <;> simp [invLetter, mapLetter]

lemma map_wordInv (τ : κ ≃ₐ[k] κ) (w : List (Letter I κ N)) :
    (wordInv w).map (mapLetter τ) = wordInv (w.map (mapLetter τ)) := by
  simp [wordInv, List.map_reverse, Function.comp_def, mapLetter_invLetter]

lemma mapLetter_one (t : Letter I κ N) : mapLetter (1 : κ ≃ₐ[k] κ) t = t := by
  rcases t with ⟨l, c⟩ | s <;> simp [mapLetter]

lemma residueField_smul_subset_image (S : MoveSystem k κ 𝒜 Y Ξ I N n) (g : 𝒜) (x : Ξ) :
    (S.L (g • x) : Set κ) ⊆ S.res g '' S.L x := by
  intro c hc
  have := S.L_smul g⁻¹ _ c hc
  rw [inv_smul_smul] at this
  refine ⟨_, this, ?_⟩
  rw [← AlgEquiv.mul_apply, ← map_mul]; simp

lemma isGenericOver_smul {ι : Type*} [Finite ι] {a : ι → κ} (g : 𝒜) (h : IsGenericOver k (S.L x : Set κ) a) :
    IsGenericOver k (S.L (g • x) : Set κ) fun j => S.res g (a j) := by
  refine (h.map (S.L_fin x) (S.res g)).of_subset_closure ?_ (subset_closure_of_subset rfl (residueField_smul_subset_image S g x))
  rw [← Matroid.eRk_ne_top_iff]
  exact (AlgebraicMatroid.eRk_image_of_injective (S.res g).toAlgHom (S.res g).injective _).trans_ne
    (S.L_fin x).eRk_lt_top.ne

lemma smul_applyLetter (g : 𝒜) (h : IsLegalLetter S t y) :
    IsLegalLetter S (mapLetter (S.res g) t) (g • y) ∧ g • applyLetter R t y = applyLetter R (mapLetter (S.res g) t) (g • y) := by
  rcases t with ⟨l, c⟩ | s
  · refine ⟨?_, S.mv_smul g l c y h⟩
    change AlgebraicIndependent _ _
    rw [S.xi_smul, ← isGenericOver_intermediateField_iff]
    exact isGenericOver_smul g ((isGenericOver_intermediateField_iff _ _).2 h)
  · exact ⟨trivial, R.rho_smul g s y⟩

lemma IsLegalWord.smul (g : 𝒜) (h : IsLegalWord R w y) : IsLegalWord R (w.map (mapLetter (S.res g))) (g • y) ∧
    g • runWord R w y = runWord R (w.map (mapLetter (S.res g))) (g • y) := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := smul_applyLetter (R := R) g h.1
    obtain ⟨h3, h4⟩ := ih h.2
    simp only [List.map_cons, IsLegalWord, runWord, ← h2]
    exact ⟨⟨h1, h3⟩, h4⟩

lemma IsLegalWord.smul_of_mem_fiberGroup {g : 𝒜} (hg : g ∈ S.Gp) (h : IsLegalWord R w y) : IsLegalWord R w (g • y) ∧
    g • runWord R w y = runWord R w (g • y) := by
  have := h.smul g
  rwa [S.Gp_res g hg, show mapLetter (1 : κ ≃ₐ[k] κ) = id from funext mapLetter_one, List.map_id] at this

lemma IsLegalWord.of_grade_eq (h : IsLegalWord R w y) (e : S.xi y' = S.xi y) :
    IsLegalWord R w y' ∧ S.xi (runWord R w y') = S.xi (runWord R w y) := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' e.symm
  obtain ⟨h1, h2⟩ := h.smul_of_mem_fiberGroup hg
  exact ⟨h1, by rw [← h2, S.xi_smul, S.Gp_xi g hg]⟩

lemma applyLetter_invLetter_applyLetter (h : IsLegalLetter S t y) :
    IsLegalLetter S (invLetter t) (applyLetter R t y) ∧ applyLetter R (invLetter t) (applyLetter R t y) = y := by
  rcases t with ⟨⟨i, b⟩, c⟩ | s
  · exact ⟨S.legal_mv _ c y h, S.mv_inv i b c y h⟩
  · refine ⟨trivial, ?_⟩
    change R.rho (-s) (R.rho s y) = y
    rw [← R.rho_add, neg_add_cancel, R.rho_zero]

lemma IsLegalWord.wordInv (h : IsLegalWord R w y) :
    IsLegalWord R (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.wordInv w) (runWord R w y) ∧ runWord R (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.wordInv w) (runWord R w y) = y := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := applyLetter_invLetter_applyLetter (R := R) h.1
    obtain ⟨h3, h4⟩ := ih h.2
    simp only [wordInv_cons, isLegalWord_append, runWord_append, IsLegalWord, runWord, h4]
    exact ⟨⟨h3, h1, trivial⟩, h2⟩

lemma IsLegalWord.wordInv_of_grade_eq (h : IsLegalWord R w y) (e : S.xi y' = S.xi (runWord R w y)) :
    IsLegalWord R (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.wordInv w) y' ∧ S.xi (runWord R (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.wordInv w) y') = S.xi y ∧
      runWord R w (runWord R (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.wordInv w) y') = y' := by
  obtain ⟨h1, h2⟩ := h.wordInv.1.of_grade_eq e
  have := h1.wordInv.2
  rw [wordInv_wordInv] at this
  exact ⟨h1, by rw [h2, h.wordInv.2], this⟩

def AgreesOnFiber (R : S.AdditiveFamily i₀ j₀) (w : List (Letter I κ N)) (y₀ : Y) (P : Equiv.Perm Y) : Prop :=
  ∀ y, S.xi y = S.xi y₀ → P y = runWord R w y

lemma exists_agreesOnFiber (h : IsLegalWord R w y₀) : ∃ P, AgreesOnFiber R w y₀ P ∧
    ∀ y, S.xi y ≠ S.xi y₀ → S.xi y ≠ S.xi (runWord R w y₀) → P y = y := by
  classical
  refine ⟨⟨fun y => if S.xi y = S.xi y₀ then runWord R w y else
      if S.xi y = S.xi (runWord R w y₀) then runWord R (wordInv w) y else y,
    fun y => if S.xi y = S.xi (runWord R w y₀) then runWord R (wordInv w) y else
      if S.xi y = S.xi y₀ then runWord R w y else y, fun y => ?_, fun y => ?_⟩,
    fun y e => if_pos e, fun y e e' => (if_neg e).trans (if_neg e')⟩
  · by_cases e : S.xi y = S.xi y₀
    · simp only [if_pos e, if_pos (h.of_grade_eq e).2, (h.of_grade_eq e).1.wordInv.2]
    · by_cases e' : S.xi y = S.xi (runWord R w y₀)
      · obtain ⟨-, h2, h3⟩ := h.wordInv_of_grade_eq e'
        have : ¬ S.xi (runWord R (wordInv w) y) = S.xi (runWord R w y₀) := fun q => e (by rw [e', ← q, h2])
        simp only [if_neg e, if_pos e', if_neg this, if_pos h2, h3]
      · simp only [if_neg e, if_neg e']
  · by_cases e' : S.xi y = S.xi (runWord R w y₀)
    · obtain ⟨-, h2, h3⟩ := h.wordInv_of_grade_eq e'
      simp only [if_pos e', if_pos h2, h3]
    · by_cases e : S.xi y = S.xi y₀
      · have : ¬ S.xi (runWord R w y) = S.xi y₀ := fun q => e' (by rw [e, ← q, (h.of_grade_eq e).2])
        simp only [if_neg e', if_pos e, if_neg this, if_pos (h.of_grade_eq e).2, (h.of_grade_eq e).1.wordInv.2]
      · simp only [if_neg e, if_neg e']

lemma AgreesOnFiber.wordInv (h : IsLegalWord R w y₀) (hP : AgreesOnFiber R w y₀ P) : AgreesOnFiber R (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup.wordInv w) (runWord R w y₀) P⁻¹ := by
  intro y e
  obtain ⟨-, h2, h3⟩ := h.wordInv_of_grade_eq e
  rw [Equiv.Perm.inv_eq_iff_eq, hP _ h2, h3]

def IsLegalLoop (R : S.AdditiveFamily i₀ j₀) (x : Ξ) (w : List (Letter I κ N)) (γ : Equiv.Perm Y) : Prop :=
  (∀ y, S.xi y = x → IsLegalWord R w y ∧ γ y = runWord R w y) ∧ ∀ y, S.xi y ≠ x → γ y = y

lemma IsLegalLoop.grade_apply_of_grade_eq (h : IsLegalLoop R x w γ) (e : S.xi y = x) : S.xi (γ y) = x := by
  by_contra q
  exact q (by rw [γ.injective (h.2 _ q), e])

lemma exists_isLegalLoop (h : IsLegalWord R w y₀) (e : S.xi (runWord R w y₀) = S.xi y₀) :
    ∃ γ, IsLegalLoop R (S.xi y₀) w γ := by
  obtain ⟨P, h1, h2⟩ := exists_agreesOnFiber h
  exact ⟨P, fun y q => ⟨(h.of_grade_eq q).1, h1 y q⟩, fun y q => h2 y q (e ▸ q)⟩

lemma IsLegalLoop.eq_of_runWord_eq_on_fiber (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ')
    (e : ∀ y, S.xi y = x → runWord R w y = runWord R w' y) : γ = γ' := by
  ext y
  by_cases q : S.xi y = x
  · rw [(h.1 y q).2, (h'.1 y q).2, e y q]
  · rw [h.2 y q, h'.2 y q]

lemma IsLegalLoop.append (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ') : IsLegalLoop R x (w ++ w') (γ' * γ) := by
  refine ⟨fun y q => ?_, fun y q => by rw [Equiv.Perm.mul_apply, h.2 y q, h'.2 y q]⟩
  obtain ⟨h1, h2⟩ := h.1 y q
  obtain ⟨h3, h4⟩ := h'.1 _ (h.grade_apply_of_grade_eq q)
  rw [isLegalWord_append, runWord_append, ← h2]
  exact ⟨⟨h1, h3⟩, h4⟩

lemma IsLegalLoop.inv (h : IsLegalLoop R x w γ) : IsLegalLoop R x (wordInv w) γ⁻¹ := by
  refine ⟨fun y q => ?_, fun y q => by rw [Equiv.Perm.inv_eq_iff_eq, h.2 y q]⟩
  obtain ⟨h1, h2⟩ := h.1 y q
  have e : S.xi y = S.xi (runWord R w y) := by rw [← h2, h.grade_apply_of_grade_eq q, q]
  refine ⟨(h1.wordInv_of_grade_eq e).1, AgreesOnFiber.wordInv h1 (fun z hz => (h.1 z (hz.trans q)).2) y e⟩

lemma IsLegalLoop.conj (hu : IsLegalWord R u y₀) (hP : AgreesOnFiber R u y₀ P) (h : IsLegalLoop R (S.xi (runWord R u y₀)) w γ) :
    IsLegalLoop R (S.xi y₀) (u ++ (w ++ wordInv u)) (P⁻¹ * γ * P) := by
  refine ⟨fun y q => ?_, fun y q => ?_⟩
  · obtain ⟨h1, h2⟩ := hu.of_grade_eq q
    obtain ⟨h3, h4⟩ := h.1 _ h2
    have h5 := h.grade_apply_of_grade_eq h2
    simp only [isLegalWord_append, runWord_append, Equiv.Perm.mul_apply, hP y q, ← h4]
    exact ⟨⟨h1, h3, (hu.wordInv_of_grade_eq h5).1⟩, hP.wordInv hu _ h5⟩
  · have : S.xi (P y) ≠ S.xi (runWord R u y₀) := fun e => q (by
      have := hP.wordInv hu _ e
      simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
      rw [this, (hu.wordInv_of_grade_eq e).2.1])
    simp [h.2 _ this]

def conjByActing (g : 𝒜) : Equiv.Perm Y ≃* Equiv.Perm Y := MulAut.conj (MulAction.toPermHom 𝒜 Y g)

lemma conjByActing_apply (g : 𝒜) (γ : Equiv.Perm Y) (y : Y) : conjByActing g γ y = g • γ (g⁻¹ • y) := rfl

lemma conjByActing_conjByActing_inv (g : 𝒜) (γ : Equiv.Perm Y) : conjByActing g (conjByActing g⁻¹ γ) = γ := by
  ext y; simp [conjByActing_apply]

lemma IsLegalLoop.eq_of_runWord_eq_at_point (h : IsLegalLoop R (S.xi y₀) w γ) (h' : IsLegalLoop R (S.xi y₀) w' γ')
    (e : runWord R w y₀ = runWord R w' y₀) : γ = γ' := by
  refine h.eq_of_runWord_eq_on_fiber h' fun y q => ?_
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y₀ y q.symm
  rw [← ((h.1 y₀ rfl).1.smul_of_mem_fiberGroup hg).2, ← ((h'.1 y₀ rfl).1.smul_of_mem_fiberGroup hg).2, e]

lemma IsLegalLoop.smul (g : 𝒜) (h : IsLegalLoop R x w γ) : IsLegalLoop R (g • x) (w.map (mapLetter (S.res g)))
    (conjByActing g γ) := by
  have e : ∀ y : Y, conjByActing g γ y = g • γ (g⁻¹ • y) := fun y => rfl
  refine ⟨fun y q => ?_, fun y q => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 (g⁻¹ • y) (by rw [S.xi_smul, q, inv_smul_smul])
    have := h1.smul g
    rw [smul_inv_smul] at this
    rw [e, h2]
    exact this
  · rw [e, h.2, smul_inv_smul]
    intro q'
    exact q (by rw [← q', ← S.xi_smul, smul_inv_smul])

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
