import Foliation.AllRanks.Local.SplittingOperator.SylvesterRightInverse

universe u

namespace Foliation.AllRanks.Local.SplittingOperator

open Curves.Local.Derivations Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_twistedSylvester_solution_mod_pow {d₁ d₂ : Type} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (RJ : Subalgebra k Ω) (κ : IntermediateField k Ω) (hκ : (κ : Set Ω) ⊆ RJ)
    (hRle : ∀ h ∈ RJ, ‖h‖ ≤ 1) (Vf : Ω → Ω)
    (hVadd : ∀ a ∈ RJ, ∀ b ∈ RJ, Vf (a + b) = Vf a + Vf b)
    (hVmul : ∀ a ∈ RJ, ∀ b ∈ RJ, Vf (a * b) = a * Vf b + b * Vf a)
    (hVR : ∀ a ∈ RJ, Vf a ∈ RJ) {w : Ω} (hwR : w ∈ RJ) (hVw : ∃ g ∈ RJ, Vf w = w * g)
    (a₁ : Matrix d₁ d₁ Ω) (a₂ : Matrix d₂ d₂ Ω) (ha₁ : ∀ i j, a₁ i j ∈ κ) (ha₂ : ∀ i j, a₂ i j ∈ κ)
    (hinj : ∀ C : Matrix d₂ d₁ Ω, C * a₁ - a₂ * C = 0 → C = 0)
    (Bf : Matrix d₂ d₁ Ω) (hBf : ∀ i j, Bf i j ∈ RJ) (N : ℕ) :
    ∃ C : Matrix d₂ d₁ Ω, (∀ i j, C i j ∈ RJ) ∧
      EntrywiseNormLE (w • C.map Vf + (C * a₁ - a₂ * C) - Bf) (‖w‖ ^ (N + 1)) := by
  classical
  obtain ⟨g, hgR, hg⟩ := hVw

  have hV0 : Vf 0 = 0 := by
    have := hVadd 0 RJ.zero_mem 0 RJ.zero_mem; rw [add_zero] at this
    have h2 := congrArg (fun x => x - Vf 0) this; simpa using h2.symm
  have hVneg : ∀ a ∈ RJ, Vf (-a) = -Vf a := by
    intro a ha
    have := hVadd a ha (-a) (RJ.neg_mem ha)
    rw [add_neg_cancel, hV0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hV1 : Vf 1 = 0 := by
    have := hVmul 1 RJ.one_mem 1 RJ.one_mem
    rw [one_mul, one_mul] at this
    have h2 := congrArg (fun x => x - Vf 1) this; simp at h2; exact h2.symm
  have hVpow : ∀ n : ℕ, Vf (w ^ n) = w ^ n * ((n : Ω) * g) := by
    intro n; induction n with
    | zero => simp [hV1]
    | succ n ih =>
      rw [pow_succ, hVmul _ (RJ.pow_mem hwR n) _ hwR, ih, hg]; push_cast; ring

  let In : ℕ → Ω → Prop := fun n h => ∃ r ∈ RJ, h = w ^ n * r
  have In_R : ∀ n h, In n h → h ∈ RJ := by
    rintro n h ⟨r, hr, rfl⟩; exact RJ.mul_mem (RJ.pow_mem hwR n) hr
  have In_norm : ∀ n h, In n h → ‖h‖ ≤ ‖w‖ ^ n := by
    rintro n h ⟨r, hr, rfl⟩
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) (hRle r hr)
  have In_zero : ∀ n, In n 0 := fun n => ⟨0, RJ.zero_mem, by simp⟩
  have In_add : ∀ n x y, In n x → In n y → In n (x + y) := by
    rintro n _ _ ⟨r, hr, rfl⟩ ⟨r', hr', rfl⟩; exact ⟨r + r', RJ.add_mem hr hr', by ring⟩
  have In_neg : ∀ n x, In n x → In n (-x) := by
    rintro n _ ⟨r, hr, rfl⟩; exact ⟨-r, RJ.neg_mem hr, by ring⟩
  have In_mul : ∀ n x y, In n x → y ∈ RJ → In n (x * y) := by
    rintro n _ y ⟨r, hr, rfl⟩ hy; exact ⟨r * y, RJ.mul_mem hr hy, by ring⟩
  have In_V : ∀ n x, In n x → In (n + 1) (w * Vf x) := by
    rintro n _ ⟨r, hr, rfl⟩
    refine ⟨Vf r + r * ((n : Ω) * g), RJ.add_mem (hVR r hr) (RJ.mul_mem hr
      (RJ.mul_mem (RJ.natCast_mem n) hgR)), ?_⟩
    rw [hVmul _ (RJ.pow_mem hwR n) _ hr, hVpow]; ring
  have In0 : ∀ h ∈ RJ, In 0 h := fun h hh => ⟨h, hh, by simp⟩

  obtain ⟨G, hGκ, hG⟩ := exists_sylvesterRightInv_coeffs κ a₁ a₂ ha₁ ha₂ hinj
  have hLm : ∀ n (X : Matrix d₂ d₁ Ω), (∀ i j, In n (X i j)) → ∀ i j, In n (sylvesterRightInv G X i j) :=
    fun n X hX => sylvesterRightInv_mem G (In n) (In_zero n) (In_add n)
      (fun x i j a b hx => In_mul n x _ hx (hκ (hGκ i j a b))) X hX

  let Vm : Matrix d₂ d₁ Ω → Matrix d₂ d₁ Ω := fun X => X.map Vf
  let E : ℕ → Matrix d₂ d₁ Ω := fun n => Nat.rec (sylvesterRightInv G Bf) (fun _ X => -sylvesterRightInv G (w • Vm X)) n
  have hE0 : E 0 = sylvesterRightInv G Bf := rfl
  have hES : ∀ n, E (n + 1) = -sylvesterRightInv G (w • Vm (E n)) := fun n => rfl
  have hEIn : ∀ n i j, In n (E n i j) := by
    intro n; induction n with
    | zero => exact hLm 0 Bf fun i j => In0 _ (hBf i j)
    | succ n ih =>
      intro i j
      rw [hES]
      simp only [Matrix.neg_apply]
      refine In_neg _ _ (hLm (n + 1) _ (fun a b => ?_) i j)
      simp only [Vm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact In_V n _ (ih a b)
  let LL0 : Matrix d₂ d₁ Ω → Matrix d₂ d₁ Ω := fun X => X * a₁ - a₂ * X
  have hLL0add : ∀ X Y, LL0 (X + Y) = LL0 X + LL0 Y := by
    intro X Y; simp only [LL0, Matrix.add_mul, Matrix.mul_add]; abel
  have hLL0neg : ∀ X, LL0 (-X) = -LL0 X := by
    intro X; simp only [LL0, Matrix.neg_mul, Matrix.mul_neg]; abel
  have hVmadd : ∀ X Y : Matrix d₂ d₁ Ω, (∀ i j, X i j ∈ RJ) → (∀ i j, Y i j ∈ RJ) →
      Vm (X + Y) = Vm X + Vm Y := by
    intro X Y hX hY; ext i j
    simp only [Vm, Matrix.map_apply, Matrix.add_apply]; exact hVadd _ (hX i j) _ (hY i j)
  let S : ℕ → Matrix d₂ d₁ Ω := fun N => ∑ n ∈ Finset.range (N + 1), E n
  have hSR : ∀ N i j, S N i j ∈ RJ := by
    intro N i j
    simp only [S, Matrix.sum_apply]
    exact Subalgebra.sum_mem _ fun n _ => In_R n _ (hEIn n i j)
  have key : ∀ N, w • Vm (S N) + LL0 (S N) = Bf + w • Vm (E N) := by
    intro N; induction N with
    | zero =>
      simp only [S, zero_add, Finset.range_one, Finset.sum_singleton, LL0, hE0, sylvesterRightInv_spec hG]
      abel
    | succ N ih =>
      have eS : S (N + 1) = S N + E (N + 1) := by
        simp only [S]; rw [Finset.sum_range_succ]
      rw [eS, hLL0add, hVmadd _ _ (hSR N) (fun i j => In_R _ _ (hEIn (N + 1) i j)), smul_add]
      have h1 : LL0 (E (N + 1)) = -(w • Vm (E N)) := by
        rw [hES, hLL0neg]; simp only [LL0, sylvesterRightInv_spec hG]
      rw [h1]
      calc w • Vm (S N) + w • Vm (E (N + 1)) + (LL0 (S N) + -(w • Vm (E N)))
          = (w • Vm (S N) + LL0 (S N)) + w • Vm (E (N + 1)) - w • Vm (E N) := by abel
        _ = Bf + w • Vm (E (N + 1)) := by rw [ih]; abel
  refine ⟨S N, hSR N, ?_⟩
  have e : w • (S N).map Vf + (S N * a₁ - a₂ * S N) - Bf = w • Vm (E N) := by
    have := key N
    simp only [LL0, Vm] at this ⊢
    rw [this]; abel
  rw [e]
  intro i j
  simp only [Vm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact In_norm _ _ (In_V N _ (hEIn N i j))

end Foliation.AllRanks.Local.SplittingOperator
