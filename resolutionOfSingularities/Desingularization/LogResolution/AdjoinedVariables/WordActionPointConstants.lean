import Desingularization.LogResolution.HahnFieldEmbeddings.GenericValuesSubgroup
open Set

namespace Desingularization.LogResolution.AdditiveActions.WordActions
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.FiberGroupWords

variable {k κ 𝒜 Y Ξ I : Type*} [Field k] [Field κ] [Algebra k κ] [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Desingularization.AbsorbingWords.MoveSystem k κ 𝒜 Y Ξ I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

variable (h) in
def wordActWithPointConstants : (m : ℕ) → (Y → Fin m → Fin (M * N) → κ) → (Fin m → κ) → Y → Y
  | 0, _, _, w => w
  | m + 1, c, s, w =>
    wordAtBasePoint h (c (wordActWithPointConstants m (fun y j => c y j.succ) (fun j => s j.succ) w) 0) (s 0)
      (wordActWithPointConstants m (fun y j => c y j.succ) (fun j => s j.succ) w)

theorem valueWord_apply_eq_wordActWithPointConstants (E : ExtendsToOpenParameters S R sh u h) : ∀ (m : ℕ) (c : Y → Fin m → Fin (M * N) → κ)
    (s : Fin m → κ) {y₀ : Y}, (∀ y, S.xi y = S.xi y₀ → c y = c y₀) →
    (∀ j, MvPolynomial.aeval (c y₀ j) (u y₀) ≠ 0) → ∀ y : S.Fiber y₀,
    ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (c y₀) s).1 y).1 = wordActWithPointConstants h m c s y.1
  | 0, c, s, y₀, _, _, y => rfl
  | m + 1, c, s, y₀, hcf, hu, y => by
    have ih := valueWord_apply_eq_wordActWithPointConstants E m (fun y j => c y j.succ) (fun j => s j.succ)
      (fun y hy => by rw [hcf y hy]) (fun j => hu j.succ) y
    rw [valueWord_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, family_apply_eq_wordAtBasePoint E (hu 0)]
    change wordAtBasePoint h (c y₀ 0) (s 0) ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (fun j => c y₀ j.succ)
      (fun j => s j.succ)).1 y).1 = _
    have hz := ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (fun j => c y₀ j.succ)
      (fun j => s j.succ)).1 y).2
    rw [ih] at hz ⊢
    rw [wordActWithPointConstants, hcf _ hz]

theorem wordActWithPointConstants_smul (E : ExtendsToOpenParameters S R sh u h) (g : 𝒜) : ∀ (m : ℕ) (c : Y → Fin m → Fin (M * N) → κ)
    (s : Fin m → κ) (w : Y), (∀ y j i, S.res g (c y j i) = c (g • y) j i) →
    (∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0) →
    wordActWithPointConstants h m c (fun j => S.res g (s j)) (g • w) = g • wordActWithPointConstants h m c s w
  | 0, c, s, w, _, _ => rfl
  | m + 1, c, s, w, hc, hu => by
    have ih := wordActWithPointConstants_smul E g m (fun y j => c y j.succ) (fun j => s j.succ) w
      (fun y j => hc y j.succ) (fun j w => hu j.succ w)
    set w' := wordActWithPointConstants h m (fun y j => c y j.succ) (fun j => s j.succ) w with hw'
    have h1 := wordAtBasePoint_toAut_smul E g (c w' 0) (s 0) (hu 0 w')
    have e1 : (fun i => S.res g (c w' 0 i)) = c (g • w') 0 := funext fun i => hc w' 0 i
    rw [e1] at h1
    change wordAtBasePoint h (c (wordActWithPointConstants h m (fun y j => c y j.succ) (fun j => S.res g (s j.succ)) (g • w)) 0)
      (S.res g (s 0)) (wordActWithPointConstants h m (fun y j => c y j.succ) (fun j => S.res g (s j.succ)) (g • w)) = _
    rw [ih, h1]
    rfl

theorem smul_toFiberGroupOver_valueWord_of_equivariant (E : ExtendsToOpenParameters S R sh u h) {w : Y} {L' : IntermediateField k κ}
    (hL : S.L (S.xi w) ≤ L') (σ : κ ≃ₐ[L'] κ) {e : ℕ} (c : Y → Fin e → Fin (M * N) → κ)
    (hcf : ∀ y y', S.xi y = S.xi y' → c y = c y')
    (hc : ∀ (g : 𝒜) y j i, S.res g (c y j i) = c (g • y) j i)
    (hu : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0) (s : Fin e → κ) :
    σ • toFiberGroupOver hL (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (c w) s) =
      toFiberGroupOver hL (Desingularization.AbsorbingWords.valueWord (h w) (fun _ => 1) (c w) fun i => σ (s i)) := by
  apply ofFiberGroupOver_injective
  apply Desingularization.AbsorbingWords.MoveSystem.finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S
  apply Subtype.ext
  rw [ofFiberGroupOver_smul_apply_fiberBasePoint]
  simp only [ofFiberGroupOver_toFiberGroupOver]
  rw [valueWord_apply_eq_wordActWithPointConstants E e c s (fun y hy => hcf y w hy) (fun j => hu j w),
    valueWord_apply_eq_wordActWithPointConstants E e c _ (fun y hy => hcf y w hy) (fun j => hu j w)]
  have h1 := wordActWithPointConstants_smul E (stabilizerLift hL σ).val e c s w (hc _) hu
  rw [Desingularization.AbsorbingWords.MoveSystem.Stabilizer.val_smul_eq] at h1
  simp only [← Desingularization.AbsorbingWords.MoveSystem.Stabilizer.smul_def, stabilizerLift_smul] at h1
  exact h1.symm

theorem wordActWithPointConstants_move_comm_of_preservesIndex (p : ℕ) (E : ExtendsToOpenParameters S R sh u h)
    (hgr : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver k (S.L (S.xi y)) α → ∀ i b s, S.MovePreservesIndex i → S.IsLegal y b →
      S.evalShape R sh α s (S.mv (i, true) b y) = S.mv (i, true) b (S.evalShape R sh α s y))
    {e : ℕ} (c : Y → Fin e → Fin (M * N) → κ) (hcf : ∀ y y', S.xi y = S.xi y' → c y = c y')
    (hu : ∀ j w, MvPolynomial.aeval (c w j) (u w) ≠ 0)
    {y : Y} (hF : Desingularization.AbsorbingWords.IsAdditiveCover p (S.L (S.xi y)) (h y) (fun s => Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s))
    (i : I) {b : Fin N → κ} (s : Fin e → κ) (hi : S.MovePreservesIndex i) (hb : S.IsLegal y b) :
    wordActWithPointConstants h e c s (S.mv (i, true) b y) = S.mv (i, true) b (wordActWithPointConstants h e c s y) := by
  let mvF : S.Fiber y → S.Fiber y := fun z =>
    ⟨S.mv (i, true) b z.1, (hi z.1 b (hb.of_index_eq z.2)).trans z.2⟩
  let Q : S.finiteRankSupportSubgroup y → Prop := fun γ => ∀ z, γ.1 (mvF z) = mvF (γ.1 z)
  have hQ : ∀ γ ∈ Desingularization.AbsorbingWords.genericValuesSubgroup (S.L (S.xi y)) (h y), Q γ := by
    intro γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨β, t, hβ, rfl⟩ := hx
      have hβ' := (isGenericTupleOver_empty_iff _).1 hβ
      intro z
      have hz : AlgebraicIndependent (S.L (S.xi z.1)) β := by rw [z.2]; exact hβ'
      have hmz : AlgebraicIndependent (S.L (S.xi (mvF z).1)) β := by rw [(mvF z).2]; exact hβ'
      apply Subtype.ext
      change ((h y β t).1 (mvF z)).1 = S.mv (i, true) b ((h y β t).1 z).1
      simp only [family_apply_eq_wordAtBasePoint E (aeval_ne_zero_of_algebraicIndependent hβ' (E.ne y))]
      change wordAtBasePoint h β t (S.mv (i, true) b z.1) = S.mv (i, true) b (wordAtBasePoint h β t z.1)
      rw [wordAtBasePoint_eq_evalShape E hmz, wordAtBasePoint_eq_evalShape E hz]
      exact hgr z.1 _ ((isGenericFamilyOver_curry_iff_algebraicIndependent _ β).2 hz) i b t hi (hb.of_index_eq z.2)
    | one => intro z; rfl
    | mul x y' _ _ hx hy =>
      intro z
      rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hx]
    | inv x _ hx =>
      intro z
      have h1 := hx (x.1⁻¹ z)
      have e1 : x.1 (x.1⁻¹ z) = z := by simp
      rw [e1] at h1
      rw [Subgroup.coe_inv, ← h1]
      simp
  have hmem : Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s ∈ Desingularization.AbsorbingWords.genericValuesSubgroup (S.L (S.xi y)) (h y) := by
    rw [← SetLike.mem_coe, ← hF.onto]; exact ⟨s, rfl⟩
  have h1 := congrArg Subtype.val (hQ _ hmem (S.fiberBasePoint y))
  rw [valueWord_apply_eq_wordActWithPointConstants E e c s (fun y' hy => hcf y' y hy) (fun j => hu j y) (mvF (S.fiberBasePoint y))] at h1
  change wordActWithPointConstants h e c s (S.mv (i, true) b y) =
    S.mv (i, true) b ((Desingularization.AbsorbingWords.valueWord (h y) (fun _ => 1) (c y) s).1 (S.fiberBasePoint y)).1 at h1
  rw [valueWord_apply_eq_wordActWithPointConstants E e c s (fun y' hy => hcf y' y hy) (fun j => hu j y)] at h1
  exact h1

end Desingularization.LogResolution.AdditiveActions.WordActions
