import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.LocalizedFrames.MonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.exists_monoid_superset_pow_term_mem (hCut : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.SaturationAdjoinIsPolytopeMonoid vk) {r m : ℕ} (e : Fin r → Kˣ) (t : Fin m → Fin r → kˣ) (hm : 0 < m)
    {D : Set (k × (Fin r → ℤ))} (hDf : D.Finite) (hD0 : ∀ d ∈ D, d.1 ≠ 0) {B : Subalgebra vk.integer K}
    (hQB : ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ B) (hDB : ∀ d ∈ D, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e d ∈ B)
    (hnc : ∀ c : k, algebraMap k K c ∈ B → vk c ≤ 1) :
    ∃ Q' : Set (k × (Fin r → ℤ)), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsPolytopeMonoid vk Q' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t ⊆ Q' ∧ D ⊆ Q' ∧ ∀ q ∈ Q', ∃ n : ℕ, 0 < n ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ^ n ∈ B := by
  classical
  have hgen : ∀ q, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByPolytopeMonoidAnd vk t hDf.toFinset q → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ B := by
    intro q hq
    obtain ⟨n, p, hp, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.exists_monomialTerm_eq_mul_prod_pow e hq
    rw [h]
    exact B.mul_mem (hQB p hp) (Subalgebra.prod_mem _ fun s hs => B.pow_mem (hDB s (hDf.mem_toFinset.1 hs)) _)
  obtain ⟨m', t', hm', hiff⟩ := hCut r m t hDf.toFinset hm (fun s hs => hD0 s (hDf.mem_toFinset.1 hs))
    (fun c hc => hnc c (by have := hgen _ hc; rwa [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_const] at this))
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t', ⟨m', t', fun h => absurd h hm'.ne', rfl⟩, ?_, ?_, ?_⟩
  · intro q hq
    exact (hiff q).2 ⟨1, one_pos, fun _ => 0, q, hq, by simp, by simp⟩
  · intro d hd
    have hdS : d ∈ hDf.toFinset := hDf.mem_toFinset.2 hd
    refine (hiff d).2 ⟨1, one_pos, fun s => if s = d then 1 else 0, (1, 0), Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, ?_, ?_⟩
    · show d.1 ^ 1 = 1 * ∏ s ∈ hDf.toFinset, s.1 ^ (if s = d then 1 else 0)
      rw [pow_one, one_mul, Finset.prod_eq_single d (fun b _ hb => by rw [if_neg hb, pow_zero])
        (fun h => absurd hdS h), if_pos rfl, pow_one]
    · show 1 • d.2 = 0 + ∑ s ∈ hDf.toFinset, (if s = d then 1 else 0) • s.2
      rw [one_smul, zero_add, Finset.sum_eq_single d (fun b _ hb => by rw [if_neg hb, zero_smul])
        (fun h => absurd hdS h), if_pos rfl, one_smul]
  · intro q hq
    obtain ⟨n, hn, hg⟩ := (hiff q).1 hq
    exact ⟨n, hn, by rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_pow]; exact hgen _ hg⟩

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.algebraMap_mem_of_one_lt_valuation {y : Subalgebra vk.integer K} {c₀ : k} (hc₀ : 1 < vk c₀) (hy : algebraMap k K c₀ ∈ y) (d : k) :
    algebraMap k K d ∈ y := by
  by_cases hd : d = 0
  · rw [hd, map_zero]; exact y.zero_mem
  have hc0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc₀
    exact absurd hc₀ (not_lt.2 zero_le_one)
  have hci : vk c₀⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc₀
  have hvd : vk d ≠ 0 := (Valuation.ne_zero_iff vk).2 hd
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (vk d)⁻¹ from inv_pos.2 (pos_iff_ne_zero.2 hvd)) hci
  have h1 : vk (d * c₀⁻¹ ^ n) ≤ 1 := by
    rw [map_mul, map_pow]
    calc vk d * vk c₀⁻¹ ^ n ≤ vk d * (vk d)⁻¹ := mul_le_mul_right hn.le _
      _ = 1 := mul_inv_cancel₀ hvd
  have h2 : algebraMap k K d = algebraMap k K (d * c₀⁻¹ ^ n) * algebraMap k K c₀ ^ n := by
    rw [← map_pow, ← map_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hc0, one_pow, mul_one]
  rw [h2]
  exact y.mul_mem (y.algebraMap_mem (⟨_, h1⟩ : vk.integer)) (y.pow_mem hy n)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.exists_monomials_isLocalizationOf_of_isPointOfLogBlowup (L : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk) {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {A3 y' R' : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {yy : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A3) (hπy' : π y' ⊆ y') (hLogBlowupPoint : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.IsPointOfLogBlowup π y' R') :
    ∃ Q'' : Set (k × (Fin r → ℤ)), Q ⊆ Q'' ∧
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf (Algebra.adjoin vk.integer ((A3 : Set K) ∪ {f | ∃ q ∈ Q'', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q})) R' ∧
      ∀ q ∈ Q'', q.1 ≠ 0 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ R' ∧ ∀ f ∈ π y', f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R' {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q} := by
  classical
  have hB := L.base
  have hA3y' : A3 ≤ y' := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.le_of_mem_spec hB hy'
  obtain ⟨hdom, E, hEf, hE, hR'⟩ := hLogBlowupPoint
  have hform := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.exists_term_isUnitIn_div_of_mem_monomials L hLC hy'
  have hch := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.term_mem_and_mem_radical_term hB hLC hy' hπy'
  have hA3R' : A3 ≤ R' := hA3y'.trans hdom.1
  have hE' : ∀ x ∈ E, ∃ q : k × (Fin r → ℤ), q.1 ≠ 0 ∧ ∃ w, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y' w ∧ x = w * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hE x hx
    obtain ⟨q, hq, hq0, hqu⟩ := hform a ha
    obtain ⟨q', hq', hq'0, hq'u⟩ := hform b hb
    refine ⟨(q.1 / q'.1, q.2 - q'.2), div_ne_zero hq0 hq'0, (a / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) / (b / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q'), ?_, ?_⟩
    · rw [div_eq_mul_inv]; exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_mul hqu (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_inv hq'u)
    · have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hq0; have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hq'0; have := hb.2.1
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_div e q q' hq'0]; field_simp
  choose! qd hqd0 w hw hxw using hE'
  let E' : Set K := (fun x => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (qd x)) '' E
  have hadj : Algebra.adjoin vk.integer ((y' : Set K) ∪ E) = Algebra.adjoin vk.integer ((y' : Set K) ∪ E') := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · rw [hxw x hx]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hw x hx).1))
          (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨x0, hx0, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · have h := hxw x0 hx0
        have hw0 := (hw x0 hx0).2.1
        have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (qd x0) = (w x0)⁻¹ * x0 := by
          rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hw0]; exact h
        show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (qd x0) ∈ _
        rw [this]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hw x0 hx0).2.2))
          (Algebra.subset_adjoin (Or.inr hx0))
  obtain ⟨m, t, -, rfl⟩ := hLC.2.1
  let Q'' : Set (k × (Fin r → ℤ)) := {q | monomialTerm e q ∈ R'}
  have hQQ'' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t ⊆ Q'' := fun q hq => hA3R' (hch.1 q hq)
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf A3 y' := (hB.spec_iff.1 hy').2
  have h3 := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_normalize hB L.icl (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_adjoin_union h1 E')
  have hLocNormalization : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((y' : Set K) ∪ E))) R' := (hB.spec_iff.1 hR').2
  have hR'N : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R' := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normal_of_isLocalizationOf hB L.icl hLocNormalization (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normal_normalize hB _)
  have h4 := hLocNormalization
  rw [hadj] at h4
  have h5 := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_trans h3 h4
  set D'' := Algebra.adjoin vk.integer ((A3 : Set K) ∪ {f | ∃ q ∈ Q'', f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q}) with hD''
  have hE'R' : ∀ x ∈ E, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (qd x) ∈ R' := fun x hx =>
    h4.1 (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hD''R : D'' ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact hA3R' hx
    · exact hq
  have hprop : ∀ q ∈ Q'', q.1 ≠ 0 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ R' ∧ ∀ f ∈ π y', f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R' {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q} := by
    intro q hq hq0
    refine ⟨hq, fun f hf => ?_⟩
    obtain ⟨c', hc0, hc1, hcq⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) t (q.1⁻¹, -q.2)
    have hcQ : (c', (0 : Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc1
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_of_eq_mul (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_of_le hdom.1 (hch.2 _ hcQ hc0 f hf)) (hA3R' (hch.1 _ hcq)) ?_
    have h := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_mul e (c' * q.1⁻¹, -q.2) q
    dsimp only at h
    rw [← h, neg_add_cancel, mul_assoc, inv_mul_cancel₀ hq0, mul_one]
  refine ⟨Q'', hQQ'', ?_, hprop⟩
  by_cases hH : ∀ c : k, algebraMap k K c ∈ R' → vk c ≤ 1
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exfalso
        subst h
        have h2 : ((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, (0 : Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t := by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoid_eq_univ_of_fin_zero]; trivial
        have h3 := hH _ (by have := hA3R' (hch.1 _ h2); rwa [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_const] at this)
        rw [map_inv₀] at h3
        have hp : 0 < vk (DiscretelyValuedBaseSubfield.ϖ₀ vk) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 (DiscretelyValuedBaseSubfield.ne (vk := vk)))
        exact absurd h3 (not_le.2 ((one_lt_inv₀ hp).2 (DiscretelyValuedBaseSubfield.lt (vk := vk))))
      · exact h
    obtain ⟨Qc, hOM, hQQc, hDQc, hint⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.exists_monoid_superset_pow_term_mem L.cut e t hm (hEf.image qd)
      (by rintro _ ⟨x, hx, rfl⟩; exact hqd0 x hx) (B := R') (fun q hq => hA3R' (hch.1 q hq))
      (by rintro _ ⟨x, hx, rfl⟩; exact hE'R' x hx) hH
    obtain ⟨hN, -⟩ := L.chartSat K π (fun _ => {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e a₀}) A3 r c d e (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) Qc yy W a₀ hLC hQQc hOM
      (fun _ _ => rfl)
    have hle1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((A3 : Set K) ∪ E')) ≤ D'' := by
      refine (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normalize_le hB (Algebra.adjoin_le ?_) hN).trans (Algebra.adjoin_le ?_)
      · rintro x (hx | ⟨x0, hx0, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hx)
        · exact Algebra.subset_adjoin (Or.inr ⟨qd x0, hDQc ⟨x0, hx0, rfl⟩, rfl⟩)
      · rintro x (hx | ⟨q, hq, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hx)
        · obtain ⟨n, hn, hqn⟩ := hint q hq
          exact Algebra.subset_adjoin (Or.inr ⟨q, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_of_pow_mem_of_isNormal hR'N hn hqn, rfl⟩)
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isLocalizationOf_of_le h5 hle1 hD''R
  · push Not at hH
    obtain ⟨c₀, hc₀R, hc₀⟩ := hH
    have hc0 : c₀ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc₀
      exact absurd hc₀ (not_lt.2 zero_le_one)
    have hci : vk c₀⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc₀
    have hciy : algebraMap k K c₀⁻¹ ∈ y' := y'.algebraMap_mem (⟨c₀⁻¹, hci.le⟩ : vk.integer)
    have hcu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y' (algebraMap k K c₀⁻¹) := by
      by_contra hn
      have h2 := hdom.2 (show algebraMap k K c₀⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn y' from ⟨hciy, hn⟩)
      exact h2.2 ⟨h2.1, by rw [map_inv₀]; exact inv_ne_zero ((map_ne_zero _).2 hc0), by
        rw [map_inv₀, inv_inv]; exact hc₀R⟩
    have hc₀y : algebraMap k K c₀ ∈ y' := by have := hcu.2.2; rwa [map_inv₀, inv_inv] at this
    have hall : ∀ q : k × (Fin r → ℤ), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ y' := by
      intro q
      obtain ⟨c', hc0', -, hcq⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) t q
      have h2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (c' * q.1, q.2) ∈ y' := hA3y' (hch.1 _ hcq)
      have h3 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = algebraMap k K c'⁻¹ * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (c' * q.1, q.2) := by
        have := (map_ne_zero (algebraMap k K)).2 hc0'
        simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, map_mul, map_inv₀]
        field_simp
      rw [h3]
      exact y'.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.algebraMap_mem_of_one_lt_valuation hc₀ hc₀y _) h2
    have hEy : ∀ x ∈ E, x ∈ y' := fun x hx => by rw [hxw x hx]; exact y'.mul_mem (hw x hx).1 (hall _)
    have hNy : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal y' := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normal_of_isLocalizationOf hB L.icl h1 hLC.1.2.2
    have hny : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((y' : Set K) ∪ E)) = y' :=
      le_antisymm (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.normalize_le hB (Algebra.adjoin_le (by rintro x (hx | hx); exacts [hx, hEy x hx])) hNy)
        (fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.le_normalize _ (Algebra.subset_adjoin (Or.inl hx)))
    rw [hny] at hLocNormalization
    have hD''y : D'' ≤ y' := by
      apply Algebra.adjoin_le
      rintro x (hx | ⟨q, -, rfl⟩)
      · exact hA3y' hx
      · exact hall q
    exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isLocalizationOf_trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.isLocalizationOf_of_le h1 (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hD''y) hLocNormalization

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
