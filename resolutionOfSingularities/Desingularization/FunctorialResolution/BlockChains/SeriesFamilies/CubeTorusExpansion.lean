import Desingularization.SemistableReduction.SeriesFamilies.CubeTorusExpansion
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeWords
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeWords.exists_torus_expand_of_isCube (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (N : ι → ℕ)
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) :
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
    ringHom_ext_of_grading A.F.G _ _ (fun l f hf => key l f hf)
  refine ⟨e₀, s, he₀, hs, hdis, fun f => ?_, fun a => ?_⟩
  · rw [rename_eq_mvPowerSeries_rename he₀]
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
end Desingularization.SemistableReduction.BallFamilies.CubeWords
