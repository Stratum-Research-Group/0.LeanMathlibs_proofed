import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

def levelFormHom {r m : ℕ} (τ : Fin m → Fin r → ℤ) (s : Fin m) : (Fin (r + 1) → ℤ) →+ ℤ where
  toFun := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s
  map_zero' := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm]
  map_add' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_add τ s

theorem exists_levelMonoid_map_addEquiv {r m R' : ℕ} (τ : Fin m → Fin r → ℤ) (φ : (Fin (r + 1) → ℤ) →+ (Fin R' → ℤ)) (hφs : Function.Surjective φ)
    (hker : ∀ a, φ a = 0 → a ∈ AddSubgroup.closure {b | b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ ∧ φ b = 0})
    (hε : ¬ ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, φ a = 0 ∧ a - Pi.single (Fin.last r) 1 ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) :
    Nonempty (Fin m) ∧ ∃ (ρ : ℕ) (Ψ : (Fin (ρ + 1) → ℤ) ≃+ (Fin R' → ℤ)) (τ' : Fin m → Fin ρ → ℤ),
      Ψ (Pi.single (Fin.last ρ) 1) = φ (Pi.single (Fin.last r) 1) ∧ ∀ a, a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ' ↔ Ψ a ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ).map φ := by
  classical
  set ε : Fin (r + 1) → ℤ := Pi.single (Fin.last r) 1 with hεd
  let Sg : Set (Fin m) := {s | ∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, φ a = 0 → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a = 0}
  have hout : ∀ s, s ∉ Sg → ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ, φ a = 0 ∧ 1 ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a := by
    intro s hs
    simp only [Sg, Set.mem_ofPred_eq, not_forall] at hs
    obtain ⟨a, ha, h0, hne⟩ := hs
    have := ha s
    exact ⟨a, ha, h0, by omega⟩
  choose! au hauQ hau0 hau1 using hout
  have hs0 : ∃ s₀, s₀ ∈ Sg := by
    by_contra hno
    push_neg at hno
    apply hε
    refine ⟨∑ s, au s, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ).sum_mem fun s _ => hauQ s (hno s), by
      rw [map_sum]; exact Finset.sum_eq_zero fun s _ => hau0 s (hno s), fun s => ?_⟩
    have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (∑ s', au s') = ∑ s', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s') := map_sum (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHom τ s) _ _
    have h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s) ≤ ∑ s', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s') :=
      Finset.single_le_sum (f := fun s' => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s')) (fun s' _ => hauQ s' (hno s') s) (Finset.mem_univ s)
    have h3 := hau1 s (hno s)
    rw [sub_eq_add_neg, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_add, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_neg, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_single_last, h1]; omega
  obtain ⟨s₀, hs₀⟩ := hs0
  have hkerS : ∀ s ∈ Sg, φ.ker ≤ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHom τ s).ker := by
    intro s hs a ha
    have h1 := hker a ha
    have h2 : AddSubgroup.closure {b | b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ ∧ φ b = 0} ≤ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHom τ s).ker := by
      rw [AddSubgroup.closure_le]
      rintro b ⟨hb, hb0⟩
      exact hs b hb hb0
    exact h2 h1
  let sg : Fin m → Fin m := fun s => if s ∈ Sg then s else s₀
  have hsg : ∀ s, sg s ∈ Sg := fun s => by
    by_cases h : s ∈ Sg
    · simp only [sg, if_pos h]; exact h
    · simp only [sg, if_neg h]; exact hs₀
  let lam : Fin m → ((Fin R' → ℤ) →+ ℤ) := fun s => φ.liftOfSurjective hφs ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHom τ (sg s), hkerS _ (hsg s)⟩
  have hlam : ∀ s a, lam s (φ a) = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ (sg s) a := fun s a =>
    AddMonoidHom.liftOfRightInverse_comp_apply φ _ _ ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHom τ (sg s), hkerS _ (hsg s)⟩ a
  have hlamε : ∀ s, lam s (φ ε) = 1 := fun s => by rw [hlam, hεd, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_single_last]
  have hQ : ∀ b, b ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ).map φ ↔ ∀ s, 0 ≤ lam s b := by
    intro b
    constructor
    · rintro ⟨a, ha, rfl⟩ s
      rw [hlam]; exact ha _
    · intro hb
      obtain ⟨a, rfl⟩ := hφs b
      let a' := a + ∑ s ∈ Finset.univ.filter (fun s => s ∉ Sg), (-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a)).toNat • au s
      have hφa' : φ a' = φ a := by
        simp only [a', map_add, map_sum, map_nsmul]
        rw [Finset.sum_eq_zero, add_zero]
        intro s hs
        rw [hau0 s (Finset.mem_filter.1 hs).2, smul_zero]
      refine ⟨a', fun s => ?_, hφa'⟩
      have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a' = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a + ∑ s' ∈ Finset.univ.filter (fun s => s ∉ Sg),
          ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s' a)).toNat : ℤ) * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s') := by
        have h0 := map_add (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHom τ s) a (∑ s ∈ Finset.univ.filter (fun s => s ∉ Sg), (-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a)).toNat • au s)
        rw [map_sum] at h0
        have h00 : ∀ s' : Fin m, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFormHom τ s) ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s' a)).toNat • au s') =
            ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s' a)).toNat : ℤ) * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s') := fun s' => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm_nsmul τ s _ _
        simp only [h00] at h0
        exact h0
      rw [h1]
      have hnn : ∀ s' ∈ Finset.univ.filter (fun s => s ∉ Sg), 0 ≤ ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s' a)).toNat : ℤ) * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s') :=
        fun s' hs' => mul_nonneg (Int.natCast_nonneg _) (hauQ s' (Finset.mem_filter.1 hs').2 s)
      by_cases hsS : s ∈ Sg
      · have h2 := hb s
        rw [hlam] at h2
        simp only [sg, if_pos hsS] at h2
        have := Finset.sum_nonneg hnn
        omega
      · have h2 : ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a)).toNat : ℤ) * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s) ≤ ∑ s' ∈ Finset.univ.filter (fun s => s ∉ Sg),
            ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s' a)).toNat : ℤ) * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s') :=
          Finset.single_le_sum (f := fun s' => ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s' a)).toNat : ℤ) * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s')) hnn
            (Finset.mem_filter.2 ⟨Finset.mem_univ s, hsS⟩)
        have h3 := hau1 s hsS
        have h4 := Int.self_le_toNat (-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a))
        have h5 : ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a)).toNat : ℤ) ≤ ((-(Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s a)).toNat : ℤ) * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelForm τ s (au s) :=
          le_mul_of_one_le_right (Int.natCast_nonneg _) h3
        omega
  let N : Submodule ℤ (Fin R' → ℤ) := LinearMap.ker (lam s₀).toIntLinearMap
  obtain ⟨ρ, bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin R')) N
  have hbasN : ∀ i, lam s₀ (bas i : Fin R' → ℤ) = 0 := fun i => (bas i).2
  let Ψ0 : (Fin (ρ + 1) → ℤ) →+ (Fin R' → ℤ) :=
    { toFun := fun a => (∑ i, a (Fin.castSucc i) • (bas i : Fin R' → ℤ)) + a (Fin.last ρ) • φ ε
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel }
  have hΨlam : ∀ s a, lam s (Ψ0 a) = a (Fin.last ρ) + ∑ i, a (Fin.castSucc i) * lam s (bas i : Fin R' → ℤ) := by
    intro s a
    show lam s ((∑ i, a (Fin.castSucc i) • (bas i : Fin R' → ℤ)) + a (Fin.last ρ) • φ ε) = _
    rw [map_add, map_sum, map_zsmul, hlamε]
    simp only [map_zsmul, smul_eq_mul, mul_one]; ring
  have hinj : Function.Injective Ψ0 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 := hΨlam s₀ a
    rw [ha, map_zero] at h1
    simp only [hbasN, mul_zero, Finset.sum_const_zero, add_zero] at h1
    have h2 : (∑ i, a (Fin.castSucc i) • (bas i : Fin R' → ℤ)) = 0 := by
      have : (∑ i, a (Fin.castSucc i) • (bas i : Fin R' → ℤ)) + a (Fin.last ρ) • φ ε = 0 := ha
      rwa [← h1, zero_smul, add_zero] at this
    have h3 : ∑ i, a (Fin.castSucc i) • bas i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]; simpa using h2
    have h4 := Fintype.linearIndependent_iff.1 bas.linearIndependent _ h3
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact h1.symm
    · exact h4 i
  have hsurj : Function.Surjective Ψ0 := by
    intro x
    have hxN : x - lam s₀ x • φ ε ∈ N := by
      show lam s₀ (x - lam s₀ x • φ ε) = 0
      rw [map_sub, map_zsmul, hlamε]; simp
    refine ⟨Fin.snoc (α := fun _ => ℤ) (fun i => bas.repr ⟨_, hxN⟩ i) (lam s₀ x), ?_⟩
    show (∑ i, _ • (bas i : Fin R' → ℤ)) + _ • φ ε = x
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h1 := congrArg (fun z : N => (z : Fin R' → ℤ)) (bas.sum_repr ⟨_, hxN⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [h1]; abel
  refine ⟨⟨s₀⟩, ρ, AddEquiv.ofBijective Ψ0 ⟨hinj, hsurj⟩, fun s i => lam s (bas i : Fin R' → ℤ), ?_, fun a => ?_⟩
  · show (∑ i, _ • (bas i : Fin R' → ℤ)) + _ • φ ε = φ ε
    simp [Fin.castSucc_ne_last]
  · show _ ↔ Ψ0 a ∈ _
    rw [hQ, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelMonoid_iff]
    refine forall_congr' fun s => ?_
    rw [hΨlam]; rfl

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
