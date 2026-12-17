import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ValuationSubalgebraComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers MvPowerSeries
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

lemma ringHom_eq_of_eq_on_torusGrading {K L : Type u} [Field K] [Algebra k K] [CommRing L] {j : ℕ} (G : TorusGrading vk K j)
    (φ ψ : K →+* L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : ∀ x, φ x = ψ x := by
  have hsum : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := by
    intro x hx
    exact Submodule.iSup_induction (motive := fun x => φ x = ψ x) G.pc hx (fun l x hx => h l x hx)
      (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hinv : φ b⁻¹ = ψ b⁻¹ := by
    have h1 : φ b * φ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
    have h2 : ψ b * ψ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
    rw [hsum b hb] at h1
    calc φ b⁻¹ = φ b⁻¹ * (ψ b * ψ b⁻¹) := by rw [h2, mul_one]
      _ = (ψ b * φ b⁻¹) * ψ b⁻¹ := by ring
      _ = ψ b⁻¹ := by rw [h1, one_mul]
  rw [div_eq_mul_inv, map_mul, map_mul, hsum a ha, hinv]

lemma killCompl_prod_one_add_X_pow {L : Type u} [Field L] {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq τ] (κ : σ ↪ τ)
    (nB : τ → ℕ) (nA : σ → ℕ) (h1 : ∀ a, nB (κ a) = nA a) (h0 : ∀ b, b ∉ Set.range κ → nB b = 0) :
    killCompl (R := L) κ (∏ b, (1 + X b) ^ (nB b)) = ∏ a, (1 + X a) ^ (nA a) := by
  rw [map_prod]
  have e1 : ∏ b, killCompl (R := L) κ ((1 + X b) ^ nB b) =
      ∏ b ∈ Finset.univ.map κ, killCompl (R := L) κ ((1 + X b) ^ nB b) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro b _ hb
    have : b ∉ Set.range κ := by
      rintro ⟨a, rfl⟩; exact hb (Finset.mem_map_of_mem κ (Finset.mem_univ a))
    rw [h0 b this, pow_zero, map_one]
  rw [e1, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro a _
  rw [map_pow, map_add, map_one, killCompl_X, h1]

lemma prod_one_add_X_pow_ne_zero {L : Type u} [Field L] {σ : Type} [Fintype σ] (n : σ → ℕ) :
    (∏ a, (1 + X a) ^ (n a) : MvPowerSeries σ L) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma exists_embedding_killCompl_torusPresentation {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i μ N) :
    ∃ κ : Fin A.c.tor.N ↪ Fin B.c.tor.N, ∀ f : A.K,
      killCompl (R := B.K) κ (B.c.tor.τ (i f)) = MvPowerSeries.map i.toRingHom (A.c.tor.τ f) := by
  classical
  obtain ⟨-, -, hA, htA⟩ := A.c.isTor
  obtain ⟨-, -, hB, htB⟩ := B.c.isTor
  obtain ⟨σ, hσ⟩ := hc.wt
  let κf : Fin A.c.tor.N → Fin B.c.tor.N := fun a => Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a)))
  have hκi : Function.Injective κf := by
    intro a a' h
    simp only [κf, Fin.cast_inj, Equiv.apply_eq_iff_eq, Sum.inl.injEq] at h
    exact h
  let κ : Fin A.c.tor.N ↪ Fin B.c.tor.N := ⟨κf, hκi⟩
  have hκσ : ∀ a, σ (Fin.cast hB (κ a)) = Sum.inl (Fin.cast hA a) := by
    intro a; simp [κ, κf]
  have hrest : ∀ b, b ∉ Set.range κ → σ (Fin.cast hB b) = Sum.inr () := by
    intro b hb
    rcases h : σ (Fin.cast hB b) with x | u
    · exfalso; apply hb
      refine ⟨Fin.cast hA.symm x, ?_⟩
      show Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA (Fin.cast hA.symm x)))) = b
      have : Fin.cast hA (Fin.cast hA.symm x) = x := by ext; simp
      rw [this, ← h, Equiv.symm_apply_apply]; ext; simp
    · rfl
  refine ⟨κ, ?_⟩
  have hhom : ∀ l, ∀ f ∈ A.F.G.pc l, killCompl (R := B.K) κ (B.c.tor.τ (i f)) =
      MvPowerSeries.map i.toRingHom (A.c.tor.τ f) := by
    intro l f hf
    let l' : Fin B.j → ℤ := fun b => Sum.elim l (fun _ : Unit => (0 : ℤ)) (σ b)
    have hf' : i f ∈ B.F.G.pc l' := by
      have := hσ l (fun _ => 0) f hf
      simpa using this
    have eB := htB l' (i f) hf'
    have eA := congrArg (MvPowerSeries.map i.toRingHom) (htA l f hf)
    have eB' := congrArg (killCompl (R := B.K) κ) eB
    have pk : ∀ s : ℤ → ℤ, s 0 = 0 →
        killCompl (R := B.K) κ (∏ b : Fin B.c.tor.N, (1 + X b) ^ (s (l' (Fin.cast hB b))).toNat) =
        ∏ a : Fin A.c.tor.N, (1 + X a) ^ (s (l (Fin.cast hA a))).toNat := by
      intro s hs
      apply killCompl_prod_one_add_X_pow
      · intro a; simp only [l', hκσ a, Sum.elim_inl]
      · intro b hb; simp only [l', hrest b hb, Sum.elim_inr, hs, Int.toNat_zero]
    have pkn := pk (fun x => -x) (by simp)
    have pkp := pk id rfl
    simp only [id] at pkp pkn
    rw [map_mul, map_mul, pkn, pkp, killCompl_C] at eB'
    simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C] at eA
    have eA' : MvPowerSeries.map i.toRingHom (A.c.tor.τ f) *
        ∏ a : Fin A.c.tor.N, (1 + X a) ^ (-(l (Fin.cast hA a))).toNat =
        C (i f) * ∏ a : Fin A.c.tor.N, (1 + X a) ^ (l (Fin.cast hA a)).toNat := by
      simpa using eA
    have eB'' : killCompl (R := B.K) κ (B.c.tor.τ (i f)) *
        ∏ a : Fin A.c.tor.N, (1 + X a) ^ (-(l (Fin.cast hA a))).toNat =
        C (i f) * ∏ a : Fin A.c.tor.N, (1 + X a) ^ (l (Fin.cast hA a)).toNat := by
      simpa using eB'
    exact mul_right_cancel₀ (prod_one_add_X_pow_ne_zero _) (eB''.trans eA'.symm)
  intro f
  exact ringHom_eq_of_eq_on_torusGrading A.F.G
    ((killCompl (R := B.K) κ).toRingHom.comp (B.c.tor.τ.toRingHom.comp i.toRingHom))
    ((MvPowerSeries.map i.toRingHom).comp A.c.tor.τ.toRingHom) hhom f

lemma torusPresentation_coeff_map {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i μ N) :
    ∀ f : A.K, ∀ d, ∃ d', coeff d' (B.c.tor.τ (i f)) = i (coeff d (A.c.tor.τ f)) := by
  obtain ⟨κ, hκ⟩ := exists_embedding_killCompl_torusPresentation hc
  intro f d
  refine ⟨Finsupp.embDomain κ d, ?_⟩
  have := congrArg (coeff d) (hκ f)
  rw [coeff_killCompl, MvPowerSeries.coeff_map] at this
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallValuationRings
