import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CellChart
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isCellChart_of_monomial_valuations (L₂ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {r₀ m r : ℕ} (e : Fin r₀ → Kˣ) (he₂ : ∀ i, (e i : K) ∈ Set.range L₂.incl)
    (τ₂ : Fin m → Fin r₀ → ℤ) (Vc : Finset (Fin r → ℤ)) (ℓ : (Fin r → ℤ) →+ ℤ) (evj : K → ((Fin r → ℤ) →+ ℤ))
    (ξ : Subalgebra g.vE.integer K)
    (hQ : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ e he₂ i ^ b i : L₂.formFieldˣ) : L₂.formField) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ)
    (hA : ∀ x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ, ∀ x' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ, evj (x * x') = evj x + evj x' ∧ (evj x = evj x' ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (x / x')))
    (hB : ∀ φ : (Fin r → ℤ) →+ ℤ, ∃ x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ, ∃ x' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ, φ = evj x - evj x')
    (hC : ∀ φ : (Fin r → ℤ) →+ ℤ, (∀ w ∈ Vc, 0 ≤ φ w) ↔ ∃ x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ, evj x = φ)
    (hD : ℓ = evj (L₂.incl L₂.formUniformizer))
    (hM1 : ∀ x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ, ∃ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (x / L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ e he₂ i ^ b i : L₂.formFieldˣ) : L₂.formField)))
    (hM2 : ∀ x : Fin (r₀ + 1) → ℤ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ e he₂ i ^ x i : L₂.formFieldˣ) : L₂.formField)) → x = 0) :
    ∃ E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsCellChart L₂ e he₂ τ₂ Vc ℓ evj E := by
  classical
  set ε : Fin (r₀ + 1) → ℤ := Pi.single (Fin.last r₀) 1 with hε
  let mo : (Fin (r₀ + 1) → ℤ) → K := fun b => L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ e he₂ i ^ b i : L₂.formFieldˣ) : L₂.formField)
  have mo_add : ∀ a b, mo (a + b) = mo a * mo b := fun a b => by
    show L₂.incl _ = L₂.incl _ * L₂.incl _
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_add, map_mul]
  have mo_ne : ∀ a, mo a ≠ 0 := fun a => (map_ne_zero L₂.incl).2 (Units.ne_zero _)
  have mo_eps : mo ε = L₂.incl L₂.formUniformizer := by
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates_prod_zpow_single_last L₂ e he₂ 1
    rw [one_smul, pow_one] at h1
    show L₂.incl _ = _
    rw [h1]
  have hεQ : ε ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.single_last_mem_levelMonoid τ₂
  have ev_add : ∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, evj (mo (a + b)) = evj (mo a) + evj (mo b) := fun a ha b hb => by
    rw [mo_add]; exact (hA _ (hQ a ha) _ (hQ b hb)).1
  have ev_zero : evj (mo 0) = 0 := by
    have := ev_add 0 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).zero_mem 0 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).zero_mem
    rw [add_zero] at this
    exact left_eq_add.mp this
  have ev_eps : ∀ n : ℕ, evj (mo (n • ε)) = n • ℓ := by
    intro n
    induction n with
    | zero => rw [zero_smul, zero_smul]; exact ev_zero
    | succ n ih =>
      rw [succ_nsmul, ev_add _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).nsmul_mem hεQ n) _ hεQ, ih, succ_nsmul, mo_eps, ← hD]
  have hdom : ∀ x : Fin (r₀ + 1) → ℤ, ∃ n : ℕ, x + n • ε ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ := fun x => by
    obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_nsmul_single_last_sub_mem_levelMonoid τ₂ (-x)
    have h1 : x + n • ε = n • ε - -x := by abel
    exact ⟨n, by rw [h1]; exact hn⟩
  choose nn hnn using hdom
  let D0 : (Fin (r₀ + 1) → ℤ) → ((Fin r → ℤ) →+ ℤ) := fun x => evj (mo (x + nn x • ε)) - nn x • ℓ
  have key : ∀ x (n : ℕ), x + n • ε ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂ → evj (mo (x + n • ε)) - n • ℓ = D0 x := by
    intro x n hn
    have h1 := ev_add _ hn _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).nsmul_mem hεQ (nn x))
    have h2 := ev_add _ (hnn x) _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).nsmul_mem hεQ n)
    have h3 : x + n • ε + nn x • ε = x + nn x • ε + n • ε := by abel
    rw [h3, h2, ev_eps, ev_eps] at h1
    show _ = evj (mo (x + nn x • ε)) - nn x • ℓ
    have h4 : evj (mo (x + n • ε)) = evj (mo (x + nn x • ε)) + n • ℓ - nn x • ℓ := by rw [h1]; abel
    rw [h4]; abel
  have D0_Q : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, D0 b = evj (mo b) := fun b hb => by
    have := key b 0 (by rw [zero_smul, add_zero]; exact hb)
    rw [zero_smul, add_zero, zero_smul, sub_zero] at this
    exact this.symm
  let D : (Fin (r₀ + 1) → ℤ) →+ ((Fin r → ℤ) →+ ℤ) :=
    { toFun := D0
      map_zero' := by rw [D0_Q 0 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).zero_mem]; exact ev_zero
      map_add' := by
        intro x y
        have hxy : x + y + (nn x + nn y) • ε = (x + nn x • ε) + (y + nn y • ε) := by rw [add_smul]; abel
        have h1 := key (x + y) (nn x + nn y) (by rw [hxy]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).add_mem (hnn x) (hnn y))
        rw [← h1, hxy, ev_add _ (hnn x) _ (hnn y), add_smul]
        show _ = (evj (mo (x + nn x • ε)) - nn x • ℓ) + (evj (mo (y + nn y • ε)) - nn y • ℓ)
        abel }
  have hDQ : ∀ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, D b = evj (mo b) := D0_Q
  have hinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hM2
    have h1 : evj (mo (x + nn x • ε)) = evj (mo (nn x • ε)) := by
      have : evj (mo (x + nn x • ε)) - nn x • ℓ = 0 := hx
      rw [ev_eps]; exact sub_eq_zero.1 this
    have h2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (mo (x + nn x • ε) / mo (nn x • ε)) :=
      (hA _ (hQ _ (hnn x)) _ (hQ _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂).nsmul_mem hεQ (nn x)))).2.1 h1
    rw [mo_add, mul_div_cancel_right₀ _ (mo_ne _)] at h2
    exact h2
  have hcl : ∀ x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ ξ, ∃ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂, evj x = D b := fun x hx => by
    obtain ⟨b, hb, hU⟩ := hM1 x hx
    exact ⟨b, hb, by rw [hDQ b hb]; exact (hA x hx _ (hQ b hb)).2.2 hU⟩
  have hsurj : Function.Surjective D := by
    intro φ
    obtain ⟨x, hx, x', hx', rfl⟩ := hB φ
    obtain ⟨b, -, hb⟩ := hcl x hx
    obtain ⟨b', -, hb'⟩ := hcl x' hx'
    exact ⟨b - b', by rw [map_sub, hb, hb']⟩
  refine ⟨AddEquiv.ofBijective D ⟨hinj, hsurj⟩, ?_, fun b hb => (hDQ b hb).symm, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · show D ε = ℓ
    rw [hDQ ε hεQ, mo_eps, hD]
  · exact (hC _).2 ⟨mo b, hQ b hb, (hDQ b hb).symm⟩
  · obtain ⟨x, hx, hxe⟩ := (hC _).1 hb
    obtain ⟨q, hq, hqe⟩ := hcl x hx
    have : D b = D q := by rw [← hqe, hxe]; rfl
    rw [hinj this]; exact hq
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
