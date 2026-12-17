import Desingularization.SemistableReduction.Patching.PrincipalityFromIdealNorm
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupModel
namespace Desingularization.SemistableReduction.Cubes.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isPoint_of_mem (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {W : Desingularization.LogRegularModels.Model k K} (hv : Desingularization.LogRegularModels.IsNormalVariety W) {R} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := L.var.pt hv hR; exact ⟨A, hA, hRA⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isPrincipalAt_of_idealNorm_pow_mul_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a R} {N : ℕ} {m₁ m₂ : K} (hs : F.IsAdmissibleIdeal F.X s)
    (ha : F.IsAdmissibleIdeal F.X a) (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) (hN : 0 < N) (hm₁ : m₁ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R)
    (hm₂ : m₂ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R)
    (hn : ∀ w ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w ^ N * w.v m₂ = w.v m₁) : IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X a) R := by
  have hmv := L.model.var (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalizedBlowupModel_normalizedBlowup L F hs)
  have hv := hmv.1
  have hqa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isAdmissibleIdeal_pullback_normalizedBlowup L F hs ha
  obtain ⟨hsub, -, T, hTf, ⟨f0, hf0T, hf00⟩, hT⟩ := L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L hv) hqa.1 hR
  have hTR : T ⊆ R := fun t ht => hsub (by rw [hT]; exact Submodule.subset_span ht)
  have hpt := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isPoint_of_mem L hv hR
  have hP := L.base.pt hpt
  have h1 : m₁ ≠ 0 := hm₁.2.1
  have h2 : m₂ ≠ 0 := hm₂.2.1
  have key : ∀ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ → w.HasCenter R → (∃ t ∈ T, Desingularization.LogRegularModels.idealNorm F.X a w = w.v t) ∧
      (∀ t ∈ T, w.v t ≤ Desingularization.LogRegularModels.idealNorm F.X a w) ∧ Desingularization.LogRegularModels.idealNorm F.X a w ^ N * w.v m₂ = w.v m₁ := by
    intro w hw c
    have e := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 ha.1 ⟨R, hR, c⟩
    obtain ⟨k1, k2⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
    rw [e] at k1 k2
    exact ⟨k1, fun t ht => k2 t (by rw [hT]; exact Submodule.subset_span ht), hn w (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.mem_tube_of_ring_eq_top L F hw c)⟩
  have hT'R : ∀ t ∈ T, ∀ t' ∈ T, t * t' ^ (N - 1) * m₂ / m₁ ∈ R := by
    intro t ht t' ht'
    refine (L.valTest.mem hpt).2 fun w hw c => ?_
    obtain ⟨-, hle, he⟩ := key w hw c
    rw [toFun_div hw h1, toFun_mul hw, toFun_mul hw, toFun_pow hw, div_le_one (toFun_pos hw h1), ← he]
    have hM := (w.nonneg t).trans (hle t ht)
    have : w.v t * w.v t' ^ (N - 1) ≤ Desingularization.LogRegularModels.idealNorm F.X a w ^ N := by
      calc w.v t * w.v t' ^ (N - 1) ≤ Desingularization.LogRegularModels.idealNorm F.X a w * Desingularization.LogRegularModels.idealNorm F.X a w ^ (N - 1) :=
            mul_le_mul (hle t ht) (pow_le_pow_left₀ (w.nonneg t') (hle t' ht') _) (pow_nonneg (w.nonneg _) _) hM
        _ = Desingularization.LogRegularModels.idealNorm F.X a w ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
    exact mul_le_mul_of_nonneg_right this (w.nonneg _)
  let T' := (fun p : K × K => p.1 * p.2 ^ (N - 1) * m₂ / m₁) '' (T ×ˢ T)
  have hT'sub : T' ⊆ R := by rintro _ ⟨⟨t, t'⟩, ⟨ht, ht'⟩, rfl⟩; exact hT'R t ht t' ht'
  have hT'f : T'.Finite := (hTf.prod hTf).image _
  have hT'0 : ∃ g ∈ T', g ≠ 0 := ⟨_, ⟨(f0, f0), ⟨hf0T, hf0T⟩, rfl⟩, by simp [hf00, h1, h2]⟩
  have hicl : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal R T' := (L.valTest.test hpt hT'f hT'0).2 fun w hw c => by
    obtain ⟨⟨t, ht, hte⟩, -, he⟩ := key w hw c
    refine ⟨_, ⟨(t, t), ⟨ht, ht⟩, rfl⟩, ?_⟩
    show w.v 1 ≤ w.v (t * t ^ (N - 1) * m₂ / m₁)
    rw [toFun_div hw h1, toFun_mul hw, toFun_mul hw, toFun_pow hw, ← hte, ← pow_succ', Nat.sub_add_cancel hN, he, w.one,
      div_self (toFun_pos hw h1).ne']
  obtain ⟨-, n, hn1⟩ := L.icl.sub hP.2.1 hT'sub hicl
  rw [one_pow] at hn1
  have hu : ∃ t ∈ T, ∃ t' ∈ T, Desingularization.LogRegularModels.IsUnitIn R (t * t' ^ (N - 1) * m₂ / m₁) := by
    by_contra hc
    push Not at hc
    have hsub' : T' ⊆ Desingularization.LogRegularModels.nonUnits R := by
      rintro _ ⟨⟨t, t'⟩, ⟨ht, ht'⟩, rfl⟩; exact ⟨hT'R t ht t' ht', hc t ht t' ht'⟩
    have h1N : (1 : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [← L.base.nonU_add hP.1]
      exact Submodule.span_mono hsub' hn1
    exact h1N.2 ⟨one_mem _, one_ne_zero, by simp [one_mem]⟩
  obtain ⟨t0, ht0, t1, ht1, hu⟩ := hu
  refine ⟨t0, Set.Subset.antisymm ?_ ?_⟩
  · rw [hT]
    refine Submodule.span_le.2 fun t ht => ?_
    have hc : t * t1 ^ (N - 1) * m₂ / m₁ * (t0 * t1 ^ (N - 1) * m₂ / m₁)⁻¹ ∈ R :=
      mul_mem (hT'R t ht t1 ht1) hu.2.2
    have h := Submodule.smul_mem (Submodule.span R {t0}) (⟨_, hc⟩ : R) (Submodule.mem_span_singleton_self t0)
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    have e : t = t * t1 ^ (N - 1) * m₂ / m₁ * (t0 * t1 ^ (N - 1) * m₂ / m₁)⁻¹ * t0 := by
      calc t = t * (t0 * t1 ^ (N - 1) * m₂ / m₁) * (t0 * t1 ^ (N - 1) * m₂ / m₁)⁻¹ := by
            rw [mul_inv_cancel_right₀ hu.2.1]
        _ = _ := by ring
    rw [e]; exact h
  · rw [hT]
    exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ht0))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.pullback_eq_of_idealNorm_le_of_eq (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s a b R w} (hs : F.IsAdmissibleIdeal F.X s) (ha : F.IsAdmissibleIdeal F.X a)
    (hb : F.IsAdmissibleIdeal F.X b) (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) (hpb : IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X b) R)
    (hle : ∀ w' ∈ F.tube {R}, Desingularization.LogRegularModels.idealNorm F.X a w' ≤ Desingularization.LogRegularModels.idealNorm F.X b w') (hw : w ∈ F.tube {R})
    (heq : Desingularization.LogRegularModels.idealNorm F.X a w = Desingularization.LogRegularModels.idealNorm F.X b w) : Desingularization.LogRegularModels.pullback F.X a R = Desingularization.LogRegularModels.pullback F.X b R := by
  have hW := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isNormalizedBlowupModel_normalizedBlowup L F hs
  have hmv := L.model.var hW
  have hv := hmv.1
  have hqa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isAdmissibleIdeal_pullback_normalizedBlowup L F hs ha
  have hqb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isAdmissibleIdeal_pullback_normalizedBlowup L F hs hb
  obtain ⟨hsuba, hspana, T, hTf, ⟨f0, hf0T, -⟩, hT⟩ := L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L hv) hqa.1 hR
  obtain ⟨hsubb, -, Tb, -, ⟨f1, hf1T, hf10⟩, hTb⟩ := L.idls.at_pt (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L hv) hqb.1 hR
  obtain ⟨g, hg⟩ := hpb
  have hgR : g ∈ Desingularization.LogRegularModels.pullback F.X b R := by rw [hg]; exact Submodule.subset_span rfl
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h : f1 ∈ Desingularization.LogRegularModels.pullback F.X b R := by rw [hTb]; exact Submodule.subset_span hf1T
    rw [hg] at h
    have h' : f1 ∈ Submodule.span R ({0} : Set K) := h
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at h'
    exact hf10 h'
  have hTR : T ⊆ R := fun t ht => hsuba (by rw [hT]; exact Submodule.subset_span ht)
  have hpt := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isPoint_of_mem L hv hR
  have hgR' : g ∈ R := hsubb hgR
  have hnorm : ∀ w' : Desingularization.LogRegularModels.SeminormPoint k K, w'.HasCenter R → (∀ f ∈ Desingularization.LogRegularModels.pullback F.X a R, w'.v f ≤ Desingularization.LogRegularModels.idealNorm F.X a w') ∧
      (∃ t ∈ T, Desingularization.LogRegularModels.idealNorm F.X a w' = w'.v t) ∧ Desingularization.LogRegularModels.idealNorm F.X b w' = w'.v g := by
    intro w' c
    have ea := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 ha.1 ⟨R, hR, c⟩
    have eb := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 hb.1 ⟨R, hR, c⟩
    obtain ⟨k1, k2⟩ := L.valuation_point.norm hv hR c hTf ⟨f0, hf0T⟩ hTR hT
    obtain ⟨⟨g', hg', k3⟩, -⟩ := L.valuation_point.norm hv hR c (Set.finite_singleton g) ⟨g, rfl⟩
      (Set.singleton_subset_iff.2 hgR') hg
    rw [ea] at k1 k2
    rw [eb, Set.mem_singleton_iff.1 hg'] at k3
    exact ⟨k2, k1, k3⟩
  have hdiv : ∀ f ∈ Desingularization.LogRegularModels.pullback F.X a R, f / g ∈ R := by
    intro f hf
    refine (L.valTest.mem hpt).2 fun w' hw' c => ?_
    obtain ⟨k1, -, k3⟩ := hnorm w' c
    rw [toFun_div hw' hg0, div_le_one (toFun_pos hw' hg0), ← k3]
    exact (k1 f hf).trans (hle w' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.mem_tube_of_ring_eq_top L F hw' c))
  refine Set.Subset.antisymm ?_ ?_
  · intro f hf
    rw [hg]
    have h := Submodule.smul_mem (Submodule.span R {g}) (⟨_, hdiv f hf⟩ : R) (Submodule.mem_span_singleton_self g)
    rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ f hg0] at h
    exact h
  · obtain ⟨hw1, hw2, R', hR', c⟩ := hw
    rw [Set.mem_singleton_iff] at hR'
    rw [hR'] at c
    have hwW : w ∈ F.tube (Desingularization.LogRegularModels.normalizedBlowup F.X s) := ⟨hw1, hw2, R, hR, c⟩
    have eb := L.valuation_point.norm_pull F.var hv hmv.2.2.1.1 hb.1 ⟨R, hR, c⟩
    obtain ⟨-, ⟨t0, ht0, hte⟩, hb'⟩ := hnorm w c
    have hpos : 0 < w.v g := by
      rw [← hb', ← eb]; exact L.model.pos hW (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormalizedBlowup.isOpenSubspace_self L hv) hqb.1 hqb.2.2 hwW
    have ht0a : t0 ∈ Desingularization.LogRegularModels.pullback F.X a R := by rw [hT]; exact Submodule.subset_span ht0
    have hq := hdiv t0 ht0a
    have hv1 : w.v (t0 / g) = 1 := by
      have e1 : w.v t0 = w.v (t0 / g) * w.v g := by
        rw [← w.mul _ (c.1 hq) _ (c.1 hgR'), div_mul_cancel₀ t0 hg0]
      rw [← hte, heq, hb'] at e1
      exact mul_right_cancel₀ hpos.ne' (e1.symm.trans (one_mul _).symm)
    have hU : Desingularization.LogRegularModels.IsUnitIn R (t0 / g) := by
      by_contra hnu
      have := (c.2 _ hq).2.2 hnu
      linarith
    have ht00 : t0 ≠ 0 := fun h => hU.2.1 (by rw [h, zero_div])
    have hga : g ∈ Submodule.span R (Desingularization.LogRegularModels.pullback F.X a R) := by
      have h := Submodule.smul_mem (Submodule.span R (Desingularization.LogRegularModels.pullback F.X a R)) (⟨_, hU.2.2⟩ : R)
        (Submodule.subset_span ht0a)
      rw [Subalgebra.smul_def, smul_eq_mul] at h
      have e : (t0 / g)⁻¹ * t0 = g := by rw [inv_div, div_mul_cancel₀ g ht00]
      exact e ▸ h
    rw [hg]
    intro x hx
    rw [← hspana]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hga) hx

end Desingularization.SemistableReduction.Cubes.NormalizedBlowup
