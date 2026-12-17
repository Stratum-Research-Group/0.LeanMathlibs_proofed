import Desingularization.SemistableReduction.SeriesFamilies.ExpandEmbedding
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.WeightZeroIdealDefs
namespace Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes MvPowerSeries
universe u
variable {k : Type u} [Field k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.exists_embedding_killCompl_expand_eq_map {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) :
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
  exact ringHom_ext_of_grading A.F.G
    ((killCompl (R := B.K) κ).toRingHom.comp (B.c.tor.τ.toRingHom.comp i.toRingHom))
    ((MvPowerSeries.map i.toRingHom).comp A.c.tor.τ.toRingHom) hhom f

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.exists_coeff_expand_algHom_eq_map_coeff {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) :
    ∀ f : A.K, ∀ d, ∃ d', coeff d' (B.c.tor.τ (i f)) = i (coeff d (A.c.tor.τ f)) := by
  obtain ⟨κ, hκ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IntegralClosurePowers.exists_embedding_killCompl_expand_eq_map hc
  intro f d
  refine ⟨Finsupp.embDomain κ d, ?_⟩
  have := congrArg (coeff d) (hκ f)
  rw [coeff_killCompl, MvPowerSeries.coeff_map] at this
  exact this

end Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
