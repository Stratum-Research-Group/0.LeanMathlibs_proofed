import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusPresentation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

lemma isUnit_prod_one_add_X_pow (L : Type*) [Field L] {n : ℕ} (a : Fin n → ℕ) :
    IsUnit (∏ b : Fin n, ((1 : MvPowerSeries (Fin n) L) + X b) ^ a b) := by
  apply isUnit_iff_constantCoeff.mpr
  simp [map_prod]

lemma rename_map_prod_one_add_X_pow {L L' : Type*} [Field L] [Field L'] (i : L →+* L') {n m : ℕ} {e : Fin n → Fin m}
    (he : Function.Injective e) (a : Fin n → ℕ) (a' : Fin m → ℕ) (h1 : ∀ c, a' (e c) = a c)
    (h0 : ∀ b ∉ Set.range e, a' b = 0) :
    haveI := Filter.tendstoCofinite_of_injective he
    MvPowerSeries.rename e (map i (∏ b : Fin n, ((1 : MvPowerSeries (Fin n) L) + X b) ^ a b)) =
      ∏ b : Fin m, ((1 : MvPowerSeries (Fin m) L') + X b) ^ a' b := by
  have := Filter.tendstoCofinite_of_injective he
  simp only [map_prod, map_pow, map_add, map_one, map_X, rename_X]
  exact Fintype.prod_of_injective e he _ _ (fun b hb => by rw [h0 b hb, pow_zero]) (fun c => by rw [h1])

lemma ringHom_ext_of_eq_on_component {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {L : Type*} [CommRing L] {j : ℕ}
    (G : TorusGrading vk K j) (φ ψ : K →+* L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : φ = ψ := by
  have hS : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := fun x hx =>
    Submodule.iSup_induction _ (motive := fun x => φ x = ψ x) hx h (by simp)
      (fun x y hx hy => by simp [hx, hy])
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have h1 : φ b⁻¹ * φ b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
  have h2 : φ b * ψ b⁻¹ = 1 := by rw [hS b hb, ← map_mul, mul_inv_cancel₀ hb0, map_one]
  have h3 : φ b⁻¹ = ψ b⁻¹ := left_inv_eq_right_inv h1 h2
  rw [div_eq_mul_inv, map_mul, map_mul, h3, hS a ha]

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_torusPresentation_expansion_of_isCube (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ)
    (hc : IsCube A B i v N) :
    ∃ (e₀ : Fin A.c.tor.N → Fin B.c.tor.N) (s : ι → Fin B.c.tor.N), Function.Injective e₀ ∧
      Function.Injective s ∧ (∀ x a, e₀ x ≠ s a) ∧
      (∀ f, B.c.tor.τ (i f) = rename e₀ (map i.toRingHom (A.c.tor.τ f))) ∧
      ∀ a, B.c.tor.τ (v a) = C (v a) * (1 + X (s a)) := by
  classical
  obtain ⟨σ, hwt⟩ := hc.wt
  obtain ⟨-, -, hA, hτA⟩ := A.c.isTor
  obtain ⟨-, -, hB, hτB⟩ := B.c.isTor
  let e₀ : Fin A.c.tor.N → Fin B.c.tor.N := fun c => Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA c)))
  let s : ι → Fin B.c.tor.N := fun a => Fin.cast hB.symm (σ.symm (Sum.inr a))
  have he₀ : Function.Injective e₀ := fun x y h =>
    Fin.cast_injective _ (Sum.inl_injective (σ.symm.injective (Fin.cast_injective _ h)))
  have hs : Function.Injective s := fun x y h =>
    Sum.inr_injective (σ.symm.injective (Fin.cast_injective _ h))
  have hdis : ∀ x a, e₀ x ≠ s a := fun x a h =>
    Sum.inl_ne_inr (σ.symm.injective (Fin.cast_injective _ h))
  have hσ : ∀ b : Fin B.c.tor.N, (∃ c, σ (Fin.cast hB b) = Sum.inl c ∧ b = e₀ (Fin.cast hA.symm c)) ∨
      ∃ a, σ (Fin.cast hB b) = Sum.inr a ∧ b = s a := by
    intro b
    rcases h : σ (Fin.cast hB b) with c | a
    · left
      have : σ.symm (Sum.inl c) = Fin.cast hB b := by rw [← h, Equiv.symm_apply_apply]
      refine ⟨c, rfl, ?_⟩
      simp [e₀, this]
    · right
      have : σ.symm (Sum.inr a) = Fin.cast hB b := by rw [← h, Equiv.symm_apply_apply]
      refine ⟨a, rfl, ?_⟩
      simp [s, this]
  have := Filter.tendstoCofinite_of_injective he₀
  have key : ∀ l, ∀ f ∈ A.F.G.pc l, B.c.tor.τ (i f) = MvPowerSeries.rename e₀ (map i.toRingHom (A.c.tor.τ f)) := by
    intro l f hf
    have hw : i f ∈ B.F.G.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) := by
      have := hwt l 0 f hf
      rwa [show ∏ a, v a ^ (0 : ι → ℤ) a = 1 by simp, mul_one] at this
    have h1 := hτB _ (i f) hw
    have h2 := congrArg (fun F => MvPowerSeries.rename e₀ (map i.toRingHom F)) (hτA l f hf)
    simp only [map_mul, map_C, MvPowerSeries.rename_C] at h2
    have hex : ∀ (g : ℤ → ℕ), g 0 = 0 →
        MvPowerSeries.rename e₀ (map i.toRingHom (∏ c : Fin A.c.tor.N,
          ((1 : MvPowerSeries (Fin A.c.tor.N) A.K) + X c) ^ g (l (Fin.cast hA c)))) =
          ∏ b : Fin B.c.tor.N, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) + X b) ^
            g (Sum.elim l (0 : ι → ℤ) (σ (Fin.cast hB b))) := by
      intro g hg
      apply rename_map_prod_one_add_X_pow i.toRingHom he₀
      · intro c
        simp [e₀]
      · intro b hb
        rcases hσ b with ⟨c, -, rfl⟩ | ⟨a, ha, -⟩
        · exact absurd ⟨_, rfl⟩ hb
        · rw [ha]; simpa using hg
    rw [hex (fun z => (-z).toNat) (by simp), hex (fun z => z.toNat) (by simp)] at h2
    exact (isUnit_prod_one_add_X_pow _ _).mul_right_cancel (h1.trans h2.symm)
  have hall : B.c.tor.τ.toRingHom.comp i.toRingHom =
      (MvPowerSeries.rename (R := B.K) e₀).toRingHom.comp ((map i.toRingHom).comp A.c.tor.τ.toRingHom) :=
    ringHom_ext_of_eq_on_component A.F.G _ _ (fun l f hf => key l f hf)
  refine ⟨e₀, s, he₀, hs, hdis, fun f => ?_, fun a => ?_⟩
  · rw [rename_eq_mvPowerSeriesRename he₀]
    exact congrArg (fun φ : A.K →+* MvPowerSeries (Fin B.c.tor.N) B.K => φ f) hall
  · have hw : v a ∈ B.F.G.pc (fun b => Sum.elim (0 : Fin A.j → ℤ) (Pi.single a 1 : ι → ℤ) (σ b)) := by
      have := hwt 0 (Pi.single a 1) 1 A.F.G.one
      rwa [map_one, one_mul, Fintype.prod_eq_single a (fun b hb => by simp [Pi.single_apply, hb]),
        Pi.single_eq_same, zpow_one] at this
    have h1 := hτB _ (v a) hw
    have hE : ∀ b, Sum.elim (0 : Fin A.j → ℤ) (Pi.single a 1 : ι → ℤ) (σ (Fin.cast hB b)) =
        if b = s a then 1 else 0 := by
      intro b
      rcases hσ b with ⟨c, hc', rfl⟩ | ⟨a', ha', rfl⟩
      · rw [hc', if_neg (hdis _ a)]; rfl
      · rw [ha']
        by_cases haa : a' = a
        · subst haa; simp
        · rw [if_neg (fun h => haa (hs h))]; simp [Pi.single_apply, haa]
    simp only [hE] at h1
    have p0 : ∏ b : Fin B.c.tor.N, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) + X b) ^
        (-(if b = s a then (1 : ℤ) else 0)).toNat = 1 :=
      Finset.prod_eq_one (fun b _ => by split_ifs <;> simp)
    have p1 : ∏ b : Fin B.c.tor.N, ((1 : MvPowerSeries (Fin B.c.tor.N) B.K) + X b) ^
        (if b = s a then (1 : ℤ) else 0).toNat = 1 + X (s a) := by
      rw [Fintype.prod_eq_single (s a) (fun b hb => by simp [hb])]
      simp
    rw [p0, p1, mul_one] at h1
    exact h1

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusPresentation
