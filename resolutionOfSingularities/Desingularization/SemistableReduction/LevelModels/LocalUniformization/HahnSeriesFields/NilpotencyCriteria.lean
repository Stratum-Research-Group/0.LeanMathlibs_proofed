import Mathlib

open Set
open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup

lemma top_le_of_le_sup_range_nilpotent {V : Type*} [AddCommGroup V] {s : Set (Module.End ℤ V)} (hs : s.Finite)
    (hc : ∀ S ∈ s, ∀ T ∈ s, Commute S T) (hn : ∀ T ∈ s, IsNilpotent T) (W : Submodule ℤ V)
    (hW : ∀ T ∈ s, W.map T ≤ W) (h : ⊤ ≤ W ⊔ ⨆ T ∈ s, LinearMap.range T) : ⊤ ≤ W := by
  induction s, hs using Set.Finite.induction_on generalizing W with
  | empty => simpa using h
  | @insert T s _ _ ih =>
    have h1 : ⊤ ≤ W ⊔ LinearMap.range T := by
      refine ih (fun S hS T hT => hc S (mem_insert_of_mem _ hS) T (mem_insert_of_mem _ hT))
        (fun T hT => hn T (mem_insert_of_mem _ hT)) _ (fun S hS => ?_)
        (by rwa [iSup_insert, ← sup_assoc] at h)
      rw [Submodule.map_sup]
      refine sup_le_sup (hW S (mem_insert_of_mem _ hS)) ?_
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨S a, LinearMap.congr_fun (hc T (mem_insert _ _) S (mem_insert_of_mem _ hS)).eq a⟩
    have h2 : ∀ k : ℕ, ∀ a : V, ∃ w ∈ W, ∃ b, a = w + (T ^ k) b := by
      intro k
      induction k with
      | zero => exact fun a => ⟨0, zero_mem _, a, by simp⟩
      | succ k ihk =>
        intro a
        obtain ⟨w, hw, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h1 (Submodule.mem_top (x := a)))
        obtain ⟨w', hw', c, rfl⟩ := ihk b
        refine ⟨w + T w', add_mem hw (hW T (mem_insert _ _) ⟨w', hw', rfl⟩), c, ?_⟩
        rw [pow_succ', map_add, add_assoc, Module.End.mul_apply]
    obtain ⟨k, hk⟩ := hn T (mem_insert _ _)
    intro a _
    obtain ⟨w, hw, b, rfl⟩ := h2 k a
    simpa [hk] using hw

lemma isNilpotent_sub_one_of_pow_prime_pow_eq_one {R : Type*} [Ring R] {p m : ℕ} (hp : p.Prime) (h0 : (p : R) ^ m = 0)
    {b : R} (hb : b ^ p ^ m = 1) : IsNilpotent (b - 1) := by
  obtain ⟨r, hr⟩ := (Commute.one_right (b - 1)).exists_add_pow_prime_pow_eq hp m
  rw [sub_add_cancel, hb, one_pow, mul_one] at hr
  have e : (b - 1) ^ p ^ m = (p : R) * -((b - 1) * r) := by
    rw [mul_neg, ← mul_assoc, eq_neg_iff_add_eq_zero]
    rw [add_right_comm] at hr
    exact (add_eq_right.1 hr.symm)
  refine ⟨p ^ m * m, ?_⟩
  rw [pow_mul, e, (Nat.cast_commute p _).mul_pow, h0, zero_mul]

lemma eq_bot_of_abelian_le_closure_commutators {Q : Type*} [Group Q] {p m : ℕ} (hp : p.Prime) (hexp : ∀ q : Q, q ^ p ^ m = 1)
    (A : Subgroup Q) [A.Normal] (hA : ⁅A, A⁆ = ⊥) {s : Set Q} (hs : s.Finite)
    (hc : ∀ b ∈ s, ∀ c ∈ s, ∀ a ∈ A, ⁅a, ⁅b, c⁆⁆ = 1)
    (h : A ≤ Subgroup.closure {z | ∃ a ∈ A, ∃ b ∈ s, z = ⁅a, b⁆}) : A = ⊥ := by
  letI : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1
      (Subgroup.mem_bot.1 (hA ▸ Subgroup.commutator_mem_commutator a.2 b.2))) }
  let φ : Q →* Module.End ℤ (Additive A) :=
    { toFun := fun q => (MonoidHom.toAdditive (MulAut.conjNormal q : MulAut A).toMonoidHom
        ).toIntLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  have hφ : ∀ (q : Q) (a : Additive A), ((φ q a).toMul : Q) = q * (a.toMul : Q) * q⁻¹ :=
    fun q a => rfl
  have h0 : ((p : ℕ) : Module.End ℤ (Additive A)) ^ m = 0 := by
    rw [← Nat.cast_pow]
    refine LinearMap.ext fun a => ?_
    rw [Module.End.natCast_apply, LinearMap.zero_apply]
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    exact Subtype.ext (hexp _)
  have key := top_le_of_le_sup_range_nilpotent (s := (fun b => φ b - 1) '' s) (hs.image _) ?_ ?_ ⊥
    (fun T _ => by simp) ?_
  · refine le_bot_iff.1 fun a ha => ?_
    have := key (Submodule.mem_top (x := Additive.ofMul (⟨a, ha⟩ : A)))
    exact congrArg (fun x : Additive A => (x.toMul : Q)) ((Submodule.mem_bot ℤ).1 this)
  · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc', rfl⟩
    have e1 : φ ⁅b, c⁆ = 1 := by
      refine LinearMap.ext fun a => Additive.toMul.injective (Subtype.ext ?_)
      rw [hφ, ← commutatorElement_eq_one_iff_mul_comm.1 (hc b hb c hc' _ a.toMul.2),
        mul_inv_cancel_right]
      rfl
    have e2 : Commute (φ b) (φ c) := by
      have : b * c = ⁅b, c⁆ * (c * b) := by rw [commutatorElement_def]; group
      rw [Commute, SemiconjBy, ← map_mul, this, map_mul, e1, one_mul, map_mul]
    exact (e2.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  · rintro _ ⟨b, -, rfl⟩
    exact isNilpotent_sub_one_of_pow_prime_pow_eq_one hp h0 (by rw [← map_pow, hexp, map_one])
  · rw [bot_sup_eq]
    set W := ⨆ T ∈ (fun b => φ b - 1) '' s, LinearMap.range T
    have : ∀ x ∈ Subgroup.closure {z | ∃ a ∈ A, ∃ b ∈ s, z = ⁅a, b⁆},
        ∃ y ∈ W, (y.toMul : Q) = x := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem z hz =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        refine ⟨(φ b - 1) (Additive.ofMul ⟨a⁻¹, inv_mem ha⟩),
          le_iSup₂_of_le (f := fun T (_ : T ∈ (fun b => φ b - 1) '' s) => LinearMap.range T)
            (φ b - 1) ⟨b, hb, rfl⟩ le_rfl ⟨_, rfl⟩, ?_⟩
        rw [LinearMap.sub_apply, sub_eq_neg_add, toMul_add, Subgroup.coe_mul, hφ]
        simp [commutatorElement_def, mul_assoc]
      | one => exact ⟨0, zero_mem _, rfl⟩
      | mul x y _ _ hx hy =>
        obtain ⟨x, hx, rfl⟩ := hx
        obtain ⟨y, hy, rfl⟩ := hy
        exact ⟨x + y, add_mem hx hy, rfl⟩
      | inv x _ hx =>
        obtain ⟨x, hx, rfl⟩ := hx
        exact ⟨-x, neg_mem hx, rfl⟩
    intro a _
    obtain ⟨y, hy, e⟩ := this _ (h a.toMul.2)
    rwa [← Additive.toMul.injective (Subtype.ext e)]

lemma eq_bot_of_le_commutator_top_of_exponent {K : Type*} [Group K] [hK : Group.IsSolvable K] {p m : ℕ} (hp : p.Prime)
    (hexp : ∀ q : K, q ^ p ^ m = 1) (N : Subgroup K) [N.Normal] (hN : N ≤ ⁅N, ⊤⁆)
    (hfin : ∀ D : Subgroup K, ∃ s : Set K, s.Finite ∧ s ⊆ D ∧
      ⁅N, D⁆ ≤ Subgroup.closure {z | ∃ a ∈ N, ∃ b ∈ s, z = ⁅a, b⁆}) : N = ⊥ := by
  have key : ∀ i, N ≤ ⁅N, Subgroup.derivedSeries K i⁆ ⊔ ⁅N, N⁆ := by
    intro i
    induction i with
    | zero => exact hN.trans le_sup_left
    | succ i ih =>
      have : (Subgroup.derivedSeries K (i + 1)).Normal := Subgroup.derivedSeries_normal K _
      set M := ⁅N, Subgroup.derivedSeries K (i + 1)⁆ ⊔ ⁅N, N⁆ with hM
      haveI : M.Normal := by rw [hM]; infer_instance
      obtain ⟨s, fs, hs, hle⟩ := hfin (Subgroup.derivedSeries K i)
      let f := QuotientGroup.mk' M
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective M
      have hk : f.ker = M := QuotientGroup.ker_mk' M
      haveI : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
      have hNN : (⁅N, N⁆ : Subgroup K).map f = ⊥ := by
        rw [Subgroup.map_eq_bot_iff, hk]; exact le_sup_right
      rw [← hk, ← Subgroup.map_eq_bot_iff]
      refine eq_bot_of_abelian_le_closure_commutators (m := m) hp (fun q => ?_) (N.map f) (by rw [← Subgroup.map_commutator, hNN])
        (fs.image f) ?_ ?_
      · obtain ⟨q, rfl⟩ := hf q
        rw [← map_pow, hexp, map_one]
      · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨a, ha, rfl⟩
        rw [← map_commutatorElement, ← map_commutatorElement, ← MonoidHom.mem_ker, hk]
        exact Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator ha
          (Subgroup.commutator_mem_commutator (hs hb) (hs hc)))
      · refine (Subgroup.map_mono ih).trans ?_
        rw [Subgroup.map_sup, hNN, sup_bot_eq]
        refine (Subgroup.map_mono hle).trans ?_
        rw [MonoidHom.map_closure]
        refine Subgroup.closure_mono ?_
        rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, map_commutatorElement f a b⟩
  obtain ⟨k, hk⟩ := hK.solvable
  have := key k
  rw [hk, Subgroup.commutator_bot_right, bot_sup_eq] at this
  by_contra hne
  exact (Group.IsSolvable.commutator_lt_of_ne_bot hne).not_ge this

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
