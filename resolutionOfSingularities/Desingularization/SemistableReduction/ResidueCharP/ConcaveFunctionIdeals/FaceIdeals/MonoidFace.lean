import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundedSaturatedMonoidAlgebra
import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedMonoidAlgebraNormal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonoidTermAlgebraNormality
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.FacePrimeQuotient
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ}

def unitMonomial (τ : Fin r → kˣ) (a : Fin r → ℤ) : kˣ := ∏ i, τ i ^ a i
theorem unitMonomial_add (τ : Fin r → kˣ) (a b : Fin r → ℤ) : unitMonomial τ (a + b) = unitMonomial τ a * unitMonomial τ b := by
  simp [unitMonomial, zpow_add, Finset.prod_mul_distrib]
theorem unitMonomial_zero (τ : Fin r → kˣ) : unitMonomial τ 0 = 1 := by simp [unitMonomial]
theorem unitMonomial_nsmul (τ : Fin r → kˣ) (a : Fin r → ℤ) (j : ℕ) : unitMonomial τ (j • a) = unitMonomial τ a ^ j := by
  induction j with
  | zero => rw [zero_smul, unitMonomial_zero, pow_zero]
  | succ j ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

def valuationAt (vk : Valuation k NNReal) (τ : Fin r → kˣ) (q : k × (Fin r → ℤ)) : NNReal := vk (q.1 * (unitMonomial τ q.2 : k))
theorem valuationAt_mul (τ : Fin r → kˣ) (a b : k × (Fin r → ℤ)) : valuationAt vk τ (a.1 * b.1, a.2 + b.2) = valuationAt vk τ a * valuationAt vk τ b := by
  simp only [valuationAt, unitMonomial_add, Units.val_mul, ← map_mul]; congr 1; ring
theorem valuationAt_pow (τ : Fin r → kˣ) (q : k × (Fin r → ℤ)) (N : ℕ) : valuationAt vk τ (q.1 ^ N, N • q.2) = valuationAt vk τ q ^ N := by
  simp only [valuationAt, unitMonomial_nsmul, Units.val_pow_eq_pow_val, ← map_pow, mul_pow]
theorem valuationAt_pos (τ : Fin r → kˣ) (q : k × (Fin r → ℤ)) (h : q.1 ≠ 0) : 0 < valuationAt vk τ q :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero h (Units.ne_zero _)))

structure IsFace (vk : Valuation k NNReal) (t : Fin m → Fin r → kˣ) (F : Set (k × (Fin r → ℤ))) : Prop where
  sub : F ⊆ polytopeMonoid vk t
  one : ((1 : k), (0 : Fin r → ℤ)) ∈ F
  mul : ∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F
  face : ∀ a ∈ polytopeMonoid vk t, ∀ b ∈ polytopeMonoid vk t, (a.1 * b.1, a.2 + b.2) ∈ F → a ∈ F

structure IsVerticalFace (vk : Valuation k NNReal) (t : Fin m → Fin r → kˣ) (s₀ : Fin m) (F : Set (k × (Fin r → ℤ))) : Prop extends IsFace vk t F where
  unit : ∀ q ∈ F, valuationAt vk (t s₀) q = 1

theorem IsFace.pow_mem {t : Fin m → Fin r → kˣ} {F : Set (k × (Fin r → ℤ))} (h : IsFace vk t F) {q : k × (Fin r → ℤ)} (hq : q ∈ F) (N : ℕ) :
    (q.1 ^ N, N • q.2) ∈ F := by
  induction N with
  | zero => rw [pow_zero, zero_smul]; exact h.one
  | succ N ih => rw [pow_succ, succ_nsmul]; exact h.mul _ ih _ hq

theorem IsFace.forall_mem_or_exists_isVerticalFace {t : Fin m → Fin r → kˣ} {F : Set (k × (Fin r → ℤ))} (h : IsFace vk t F) :
    (∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → q ∈ F) ∨ ∃ s₀, IsVerticalFace vk t s₀ F := by
  classical
  by_cases h1 : ∃ s₀, ∀ q ∈ F, valuationAt vk (t s₀) q = 1
  · obtain ⟨s₀, hs⟩ := h1; exact Or.inr ⟨s₀, h, hs⟩
  left
  push_neg at h1
  have h2 : ∀ S : Finset (Fin m), ∃ q ∈ F, ∀ s ∈ S, valuationAt vk (t s) q < 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨_, h.one, fun s hs => absurd hs (Finset.notMem_empty s)⟩
    | insert s S _ ih =>
      obtain ⟨q, hq, hqS⟩ := ih
      obtain ⟨q', hq', hne⟩ := h1 s
      refine ⟨_, h.mul q hq q' hq', fun s' hs' => ?_⟩
      rw [valuationAt_mul]
      rcases Finset.mem_insert.1 hs' with rfl | hs'
      · exact lt_of_le_of_lt (mul_le_of_le_one_left' (h.sub hq s')) (lt_of_le_of_ne (h.sub hq' s') hne)
      · exact lt_of_le_of_lt (mul_le_of_le_one_right' (h.sub hq' s')) (hqS s' hs')
  obtain ⟨q, hq, hlt⟩ := h2 Finset.univ
  intro q' hq' hne
  have h3 : ∀ s, ∃ n : ℕ, valuationAt vk (t s) q ^ n < valuationAt vk (t s) q' := fun s =>
    exists_pow_lt_of_lt_one (valuationAt_pos _ _ hne) (hlt s (Finset.mem_univ s))
  choose n hn using h3
  set N := ∑ s, n s with hN
  have h4 : ∀ s, valuationAt vk (t s) q ^ N ≤ valuationAt vk (t s) q' := fun s =>
    (pow_le_pow_of_le_one zero_le' (h.sub hq s) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))).trans (hn s).le
  have h5 : (q'.1 * (q.1 ^ N / q'.1), q'.2 + (N • q.2 - q'.2)) = (q.1 ^ N, N • q.2) := by
    rw [mul_div_cancel₀ _ hne, add_sub_cancel]
  refine h.face q' hq' (q.1 ^ N / q'.1, N • q.2 - q'.2) (fun s => ?_) (h5 ▸ h.pow_mem hq N)
  have h6 := valuationAt_mul (vk := vk) (t s) q' (q.1 ^ N / q'.1, N • q.2 - q'.2)
  rw [h5, valuationAt_pow] at h6
  have h7 := h4 s
  rw [h6] at h7
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (valuationAt_pos (vk := vk) (t s) q' hne)

section
variable {t : Fin m → Fin r → kˣ} {s₀ : Fin m} {F : Set (k × (Fin r → ℤ))}

theorem IsVerticalFace.const_mem_of_valuation_eq_one (h : IsVerticalFace vk t s₀ F) {w : k} (hw : vk w = 1) : (w, (0 : Fin r → ℤ)) ∈ F := by
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff vk).1 (by rw [hw]; exact one_ne_zero)
  refine h.face (w, 0) (fun s => ?_) (w⁻¹, 0) (fun s => ?_) ?_
  · show vk (w * (unitMonomial (t s) 0 : k)) ≤ 1
    rw [unitMonomial_zero, Units.val_one, mul_one, hw]
  · show vk (w⁻¹ * (unitMonomial (t s) 0 : k)) ≤ 1
    rw [unitMonomial_zero, Units.val_one, mul_one, map_inv₀, hw, inv_one]
  · show (w * w⁻¹, (0 : Fin r → ℤ) + 0) ∈ F
    rw [mul_inv_cancel₀ hw0, add_zero]; exact h.one

theorem IsVerticalFace.mem_of_valuationAt_eq_one (h : IsVerticalFace vk t s₀ F) {c c' : k} {a : Fin r → ℤ} (hc : (c, a) ∈ F) (hc' : valuationAt vk (t s₀) (c', a) = 1) : (c', a) ∈ F := by
  have h1 : vk (c * (unitMonomial (t s₀) a : k)) = 1 := h.unit _ hc
  have h2 : vk (c' * (unitMonomial (t s₀) a : k)) = 1 := hc'
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul, map_zero] at h1; exact zero_ne_one h1
  have hw : vk (c' / c) = 1 := by
    rw [map_mul] at h1 h2
    have hu : vk (unitMonomial (t s₀) a : k) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
    have : vk c' = vk c := mul_right_cancel₀ hu (h2.trans h1.symm)
    rw [map_div₀, this, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have := h.mul _ hc _ (h.const_mem_of_valuation_eq_one hw)
  simpa [mul_div_cancel₀ _ hc0] using this

def unitFaceExponents (vk : Valuation k NNReal) (t : Fin m → Fin r → kˣ) (s₀ : Fin m) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ((((unitMonomial (t s₀) a)⁻¹ : kˣ) : k), a) ∈ polytopeMonoid vk t}
  zero_mem' := by
    intro s
    show vk ((((unitMonomial (t s₀) 0)⁻¹ : kˣ) : k) * (unitMonomial (t s) 0 : k)) ≤ 1
    simp [unitMonomial_zero]
  add_mem' := by
    intro a b ha hb s
    have := valuationAt_mul (vk := vk) (t s) ((((unitMonomial (t s₀) a)⁻¹ : kˣ) : k), a) ((((unitMonomial (t s₀) b)⁻¹ : kˣ) : k), b)
    show valuationAt vk (t s) ((((unitMonomial (t s₀) (a + b))⁻¹ : kˣ) : k), a + b) ≤ 1
    rw [unitMonomial_add, mul_inv, Units.val_mul, this]
    exact mul_le_one' (ha s) (hb s)

def faceExponents (h : IsVerticalFace vk t s₀ F) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ((((unitMonomial (t s₀) a)⁻¹ : kˣ) : k), a) ∈ F}
  zero_mem' := by
    show ((((unitMonomial (t s₀) 0)⁻¹ : kˣ) : k), (0 : Fin r → ℤ)) ∈ F
    rw [unitMonomial_zero, inv_one, Units.val_one]; exact h.one
  add_mem' := by
    intro a b ha hb
    show ((((unitMonomial (t s₀) (a + b))⁻¹ : kˣ) : k), a + b) ∈ F
    rw [unitMonomial_add, mul_inv, Units.val_mul]
    exact h.mul _ ha _ hb

theorem valuationAt_inv_unitMonomial (τ : Fin r → kˣ) (a : Fin r → ℤ) : valuationAt vk τ ((((unitMonomial τ a)⁻¹ : kˣ) : k), a) = 1 := by
  show vk ((((unitMonomial τ a)⁻¹ : kˣ) : k) * (unitMonomial τ a : k)) = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

theorem IsVerticalFace.mem_iff (h : IsVerticalFace vk t s₀ F) (c : k) (a : Fin r → ℤ) : (c, a) ∈ F ↔ a ∈ faceExponents h ∧ valuationAt vk (t s₀) (c, a) = 1 :=
  ⟨fun hc => ⟨h.mem_of_valuationAt_eq_one hc (valuationAt_inv_unitMonomial _ _), h.unit _ hc⟩, fun hc => h.mem_of_valuationAt_eq_one hc.1 hc.2⟩

theorem faceExponents_le_unitFaceExponents (h : IsVerticalFace vk t s₀ F) : faceExponents h ≤ unitFaceExponents vk t s₀ := fun _ ha => h.sub ha

theorem mem_faceExponents_of_add_mem (h : IsVerticalFace vk t s₀ F) {a b : Fin r → ℤ} (ha : a ∈ unitFaceExponents vk t s₀) (hb : b ∈ unitFaceExponents vk t s₀) (hab : a + b ∈ faceExponents h) : a ∈ faceExponents h := by
  refine h.face _ ha _ hb ?_
  have : ((((unitMonomial (t s₀) (a + b))⁻¹ : kˣ) : k), a + b) ∈ F := hab
  rwa [unitMonomial_add, mul_inv, Units.val_mul] at this

theorem mem_unitFaceExponents_of_forall_nsmul_eq_add {a : Fin r → ℤ} (Fs : Finset (Fin r → ℤ)) (hj : ∀ j : ℕ, ∃ b ∈ unitFaceExponents vk t s₀, ∃ f ∈ Fs, j • a = b + f) : a ∈ unitFaceExponents vk t s₀ := by
  classical
  intro s
  set ρ : (Fin r → ℤ) → NNReal := fun a => valuationAt vk (t s) ((((unitMonomial (t s₀) a)⁻¹ : kˣ) : k), a) with hρ
  have hadd : ∀ a b, ρ (a + b) = ρ a * ρ b := by
    intro a b
    have := valuationAt_mul (vk := vk) (t s) ((((unitMonomial (t s₀) a)⁻¹ : kˣ) : k), a) ((((unitMonomial (t s₀) b)⁻¹ : kˣ) : k), b)
    simp only [hρ]
    rw [unitMonomial_add, mul_inv, Units.val_mul, this]
  have hpow : ∀ j : ℕ, ρ (j • a) = ρ a ^ j := by
    intro j
    induction j with
    | zero =>
      rw [zero_smul, pow_zero]
      show vk ((((unitMonomial (t s₀) 0)⁻¹ : kˣ) : k) * (unitMonomial (t s) 0 : k)) = 1
      simp [unitMonomial_zero]
    | succ j ih => rw [succ_nsmul, hadd, ih, pow_succ]
  obtain ⟨C, hC⟩ := (Fs.image ρ).exists_le
  show ρ a ≤ 1
  by_contra hlt
  obtain ⟨j, hjC⟩ := pow_unbounded_of_one_lt C (not_le.1 hlt)
  obtain ⟨b, hb, f, hf, he⟩ := hj j
  have h1 : ρ a ^ j ≤ C := by
    rw [← hpow, he, hadd]
    exact (mul_le_of_le_one_left' (hb s)).trans (hC _ (Finset.mem_image_of_mem _ hf))
  exact absurd hjC (not_lt.2 h1)

theorem mem_faceExponents_of_forall_nsmul_eq_add (h : IsVerticalFace vk t s₀ F) {a : Fin r → ℤ} (Fs : Finset (Fin r → ℤ)) (hj : ∀ j : ℕ, ∃ b ∈ faceExponents h, ∃ f ∈ Fs, j • a = b + f) :
    a ∈ faceExponents h := by
  classical
  have ha0 : a ∈ unitFaceExponents vk t s₀ := mem_unitFaceExponents_of_forall_nsmul_eq_add Fs fun j => by
    obtain ⟨b, hb, f, hf, he⟩ := hj j; exact ⟨b, faceExponents_le_unitFaceExponents h hb, f, hf, he⟩
  choose b hb f hf he using hj
  obtain ⟨i, j, hij, hfe⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : ℕ => (⟨f j, hf j⟩ : Fs))
  have hfe' : f i = f j := congrArg Subtype.val hfe
  have key : ∀ i j : ℕ, i < j → f i = f j → a ∈ faceExponents h := by
    intro i j hlt hfe
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : (n + 1) • a + b i = b (i + n + 1) := by
      have e1 := he i; have e2 := he (i + n + 1)
      rw [← hfe] at e2
      have : (i + n + 1) • a = (n + 1) • a + i • a := by rw [← add_smul]; congr 1; omega
      rw [this, e1, ← add_assoc] at e2
      exact add_right_cancel e2
    have h2 : (n + 1) • a ∈ faceExponents h :=
      mem_faceExponents_of_add_mem h (AddSubmonoid.nsmul_mem _ ha0 _) (faceExponents_le_unitFaceExponents h (hb i)) (h1 ▸ hb _)
    rw [succ_nsmul'] at h2
    exact mem_faceExponents_of_add_mem h ha0 (AddSubmonoid.nsmul_mem _ ha0 _) h2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hfe'
  · exact key j i hlt hfe'.symm

theorem isBoundedSaturated_productMonoidImage (c d : ℕ) (h : IsVerticalFace vk t s₀ F) : IsBoundedSaturated (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.productMonoidImage c d (faceExponents h)) := by
  classical
  intro g Fs hj
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.mem_productMonoidImage_iff]
  constructor
  · refine mem_faceExponents_of_forall_nsmul_eq_add h (Fs.image fun f => fun i => f (Sum.inl i)) fun j => ?_
    obtain ⟨b, hb, f, hf, he⟩ := hj j
    refine ⟨_, ((Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.mem_productMonoidImage_iff _ _).1 hb).1, _, Finset.mem_image_of_mem _ hf, ?_⟩
    funext i
    exact congrFun he (Sum.inl i)
  · intro i
    obtain ⟨C, hC⟩ := (Fs.image fun f => - f (Sum.inr i)).exists_le
    by_contra hlt
    obtain ⟨b, hb, f, hf, he⟩ := hj (C.toNat + 1)
    have h1 := ((Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.mem_productMonoidImage_iff _ _).1 hb).2 i
    have h2 := hC _ (Finset.mem_image_of_mem _ hf)
    have h3 : ((C.toNat + 1 : ℕ) : ℤ) * g (Sum.inr i) = b (Sum.inr i) + f (Sum.inr i) := by
      have := congrFun he (Sum.inr i)
      simpa using this
    have h4 : C ≤ C.toNat := Int.self_le_toNat C
    push_cast at h3
    nlinarith [not_le.1 hlt]
end
end Desingularization.SemistableReduction.LevelIdeals.FacePrimeQuotient
