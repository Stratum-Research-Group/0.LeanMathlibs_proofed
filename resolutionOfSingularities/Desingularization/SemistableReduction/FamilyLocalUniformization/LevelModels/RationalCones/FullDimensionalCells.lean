import Desingularization.SemistableReduction.LevelModels.RationalCones.UnimodularTriangulation
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.RamifiedLevelTriangulation
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace PolyhedralStrata

def toRat (r : ℕ) : (Fin r → ℤ) →+ (Fin r → ℚ) := (Int.castAddHom ℚ).compLeft (Fin r)

@[simp] theorem toRat_apply {r : ℕ} (x : Fin r → ℤ) (i : Fin r) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat r x i = (x i : ℚ) := rfl

theorem isFullDimensional_of_forall_eq_zero {r : ℕ} (V : Finset (Fin r → ℤ))
    (h : ∀ φ : (Fin r → ℤ) →+ ℤ, (∀ v ∈ V, φ v = 0) → φ = 0) : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.IsFullDimensional V := by
  classical
  set W : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat r '' (V : Set (Fin r → ℤ))) with hW
  have htop : W = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfW⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hne)
    set q : Fin r → ℚ := fun i => f (fun j => if i = j then 1 else 0) with hq
    have hfx : ∀ x : Fin r → ℚ, f x = ∑ i, x i * q i := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      rfl
    set c : Fin r → ℤ := fun i => (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ) with hc
    set D : ℕ := ∏ j, (q j).den with hD
    have hD0 : (D : ℚ) ≠ 0 := by
      rw [hD, Nat.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast (q j).den_nz
    have hcq : ∀ i, (c i : ℚ) = D * q i := by
      intro i
      rw [hc, hD, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ (fun j => ((q j).den : ℚ)) (Finset.mem_univ i)]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    let φ : (Fin r → ℤ) →+ ℤ :=
      { toFun := fun x => ∑ i, c i * x i
        map_zero' := by simp
        map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib] }
    have hφ : ∀ x, (φ x : ℚ) = D * f (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat r x) := by
      intro x
      show ((∑ i, c i * x i : ℤ) : ℚ) = _
      rw [hfx, Finset.mul_sum]; push_cast
      exact Finset.sum_congr rfl fun i _ => by rw [hcq i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat_apply]; ring
    have hV : ∀ v ∈ V, φ v = 0 := by
      intro v hv
      have hm : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat r v ∈ W := Submodule.subset_span ⟨v, hv, rfl⟩
      have : f (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat r v) = 0 := hfW hm
      exact_mod_cast (show (φ v : ℚ) = 0 by rw [hφ, this, mul_zero])
    have h0 := h φ hV
    apply hf0
    have hq0 : ∀ i, q i = 0 := by
      intro i
      have e : φ (Pi.single i 1) = 0 := by rw [h0]; rfl
      have e2 : (φ (Pi.single i 1) : ℚ) = D * q i := by
        rw [hφ, hfx]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [e] at e2
      exact (mul_eq_zero.1 e2.symm).resolve_left hD0
    ext x
    simp [hfx, hq0]
  intro x
  have hx : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat r x ∈ W := by rw [htop]; trivial
  have key : ∀ y ∈ W, ∃ a : ℤ, a ≠ 0 ∧ ∃ z ∈ Submodule.span ℤ (V : Set (Fin r → ℤ)),
      ∀ i, (a : ℚ) * y i = (z i : ℚ) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨1, one_ne_zero, v, Submodule.subset_span hv, fun i => by simp⟩
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, fun i => by simp⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, ha₁, z₁, hz₁, e₁⟩ := h₁
      obtain ⟨a₂, ha₂, z₂, hz₂, e₂⟩ := h₂
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, a₂ • z₁ + a₁ • z₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hz₁) (Submodule.smul_mem _ _ hz₂), fun i => ?_⟩
      have := e₁ i; have := e₂ i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
      linear_combination (a₂ : ℚ) * e₁ i + (a₁ : ℚ) * e₂ i
    | smul b y _ h₁ =>
      obtain ⟨a, ha, z, hz, e⟩ := h₁
      refine ⟨a * b.den, mul_ne_zero ha (by exact_mod_cast b.den_nz), b.num • z, Submodule.smul_mem _ _ hz,
        fun i => ?_⟩
      have hb := Rat.mul_den_eq_num b
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [← hb]
      linear_combination (b * b.den) * e i
  obtain ⟨a, ha, z, hz, e⟩ := key _ hx
  refine ⟨a, ha, ?_⟩
  have : a • x = z := by
    funext i
    have := e i
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.toRat_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast this
  rw [this]; exact hz

end PolyhedralStrata
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
namespace PolyhedralStrata

universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem mul_mem_levelMonomials {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {R : Subalgebra g.vE.integer K} {m m' : K}
    (hm : m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R) (hm' : m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R) : m * m' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R := by
  obtain ⟨⟨hmR, hm0, hmr⟩, y, rfl⟩ := hm
  obtain ⟨⟨hmR', hm0', hmr'⟩, y', rfl⟩ := hm'
  refine ⟨⟨R.mul_mem hmR hmR', mul_ne_zero hm0 hm0', fun f hf => ?_⟩, y * y', map_mul _ _ _⟩
  obtain ⟨hfR, n, hn⟩ := hmr hf
  obtain ⟨_, n', hn'⟩ := hmr' hf
  refine ⟨hfR, n + n', ?_⟩
  rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, SetLike.mem_coe, Submodule.mem_span_singleton] at hn hn' ⊢
  obtain ⟨a, ha⟩ := hn
  obtain ⟨a', ha'⟩ := hn'
  refine ⟨a * a', ?_⟩
  rw [pow_add, ← ha, ← ha']
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
  ring

theorem one_mem_levelMonomials {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {R : Subalgebra g.vE.integer K} {m : K}
    (hm : m ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R) : (1 : K) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L R := by
  obtain ⟨⟨_, _, hmr⟩, _⟩ := hm
  refine ⟨⟨R.one_mem, one_ne_zero, fun f hf => ⟨(hmr hf).1, 1, ?_⟩⟩, 1, map_one _⟩
  rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨f, (hmr hf).1⟩, by rw [pow_one, Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem isFullDimensional_cellAt_of_isVertical {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)}
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) (i : Fin h) (R : Subalgebra g.vE.integer (K i))
    (hR : R ∈ V i) (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.IsFullDimensional (Vc (cellAt i R)) := by
  obtain ⟨_, _, _, _, _, h6, _, _⟩ := hS
  obtain ⟨hev, -, hcone, -⟩ := h6 i R hR hv
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.isFullDimensional_of_forall_eq_zero
  intro φ hφ
  obtain ⟨m, hm, hmφ⟩ := (hcone φ).1 (fun w hw => (hφ w hw).ge)
  obtain ⟨m', hm', hm'φ⟩ := (hcone (-φ)).1 (fun w hw => by simp [hφ w hw])
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.one_mem_levelMonomials hm
  have hmm := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.mul_mem_levelMonomials hm hm'
  have e1 : ev i (cellAt i R) 1 = 0 := by
    have e := (hev 1 h1 1 h1).1
    rw [mul_one] at e
    have e' : ev i (cellAt i R) 1 + ev i (cellAt i R) 1 = ev i (cellAt i R) 1 + 0 := by
      rw [add_zero]; exact e.symm
    exact add_left_cancel e'
  have e2 : ev i (cellAt i R) (m * m') = ev i (cellAt i R) 1 := by
    rw [(hev m hm m' hm').1, hmφ, hm'φ, e1, add_neg_cancel]
  have hu := ((hev _ hmm 1 h1).2).1 e2
  rw [div_one] at hu
  obtain ⟨⟨hmS, hm0, _⟩, _⟩ := hm
  obtain ⟨⟨hmS', hm0', _⟩, _⟩ := hm'
  obtain ⟨_, _, hinv⟩ := hu
  have hmu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (m / 1) := by
    rw [div_one]
    refine ⟨hmS, hm0, ?_⟩
    have e3 : m⁻¹ = m' * (m * m')⁻¹ := by
      rw [mul_inv, mul_comm m⁻¹ m'⁻¹, ← mul_assoc, mul_inv_cancel₀ hm0', one_mul]
    rw [e3]; exact Subalgebra.mul_mem _ hmS' hinv
  have e4 := ((hev m ⟨⟨hmS, hm0, by assumption⟩, by assumption⟩ 1 h1).2).2 hmu
  rw [← hmφ, e4, e1]

theorem isFullDimensional_of_isStrataComplex {h : ℕ} {K : Fin h → Type u} [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    {V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)} {L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)} {n : ℕ} {r : Fin n → ℕ}
    {Vc : (j : Fin n) → Finset (Fin (r j) → ℤ)} {ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ} {le : Fin n → Fin n → Prop}
    {gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ)}
    {cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n} {idx : Fin n → Fin h}
    {ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)}
    (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev) : ∀ j, Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.IsFullDimensional (Vc j) := by
  intro j
  obtain ⟨R, hR, hv, hc⟩ := hS.2.2.2.2.1 j
  exact hc ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata.isFullDimensional_cellAt_of_isVertical hS (idx j) R hR hv

end

end PolyhedralStrata
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
