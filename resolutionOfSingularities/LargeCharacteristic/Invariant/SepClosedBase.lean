import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.PBasis
import LargeCharacteristic.Invariant.Jets
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Foundations.SeparablePoint

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal
open Filter Topology

universe u

variable {p N : ℕ} [Fact p.Prime] {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem sepBase_finite_weight_lt {w : σ → ℝ} {e : ℝ} (he : 0 < e) (hw : ∀ s, e ≤ w s)
    (a : ℝ) : {b : σ →₀ ℕ | exponentWeight w b < a}.Finite := by
  refine (Finsupp.finite_of_degree_lt (σ := σ) ⌈a / e⌉₊).subset ?_
  intro b hb
  change exponentWeight w b < a at hb
  change b.degree < ⌈a / e⌉₊
  have h1 : e * (b.degree : ℝ) ≤ exponentWeight w b := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hw s) (Nat.cast_nonneg _)
  have h2 : (b.degree : ℝ) < a / e := by
    rw [lt_div_iff₀ he]
    linarith
  exact Nat.cast_lt.1 (h2.trans_le (Nat.le_ceil _))

theorem sepBase_inv_le_inv_map [IsSepClosed k] [Finite ι] {k' : Type u} [Field k'] [CharP k' p]
    (j : k →+* k') (hj : IsPSeparable p j) (g : Gauge N) (hσ : Fintype.card σ ≤ N) :
    F.inv g ≤ (F.map (MvPowerSeries.map (σ := σ) j)).inv g := by
  classical
  let _ : Algebra k k' := j.toAlgebra
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c', C', hadm, hψ⟩ : ∃ (c' : ι → MvPowerSeries σ k') (C' : Centre σ k'),
      (F.map (MvPowerSeries.map (σ := σ) j)).Admissible c' C' ∧
        ENNReal.ofReal (g.psi C'.w) < F.inv g := by
    simp only [MonicSystem.inv, iInf_lt_iff] at hlt
    obtain ⟨c', C', h, hlt'⟩ := hlt
    exact ⟨c', C', h, hlt'⟩
  have hcont : Continuous (fun t : ℝ => ENNReal.ofReal (g.psi (fun s => max (C'.w s) t))) :=
    ENNReal.continuous_ofReal.comp
      (g.psi_continuous.comp (continuous_pi fun s => continuous_const.max continuous_id))
  have h0 : ENNReal.ofReal (g.psi (fun s => max (C'.w s) 0)) < F.inv g := by
    have hw0 : (fun s => max (C'.w s) 0) = C'.w := funext fun s => max_eq_left (C'.nonneg s)
    rw [hw0]
    exact hψ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ENNReal.ofReal (g.psi (fun s => max (C'.w s) t)) < F.inv g :=
    hcont.continuousAt.eventually_lt continuousAt_const h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set e : ℝ := min (ε / 2) 1 with he
  have he0 : 0 < e := lt_min (half_pos hε) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hψe : ENNReal.ofReal (g.psi (fun s => max (C'.w s) e)) < F.inv g := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos he0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  set w'' : σ → ℝ := fun s => max (C'.w s) e with hw''
  obtain ⟨ρ', hρ'0, hiff'⟩ := jets_exists_point F (k' := k') c' C'.Y C'.isParameters
  have hJ' : JetAdmissible F ρ' C'.w := (hiff' C' rfl).1 hadm
  let E : Set (JetRing σ ι k) := {jetDetEquation} ∪
    {P | ∃ i l b, 1 ≤ l ∧ l ≤ F.deg ∧ exponentWeight w'' b < l ∧ jetEquation F i l b = P}
  have hEfin : E.Finite := by
    refine (Set.finite_singleton _).union ?_
    have hB := sepBase_finite_weight_lt he0 (fun s => le_max_right (C'.w s) e) (F.deg : ℝ)
    refine (((Set.finite_univ (α := ι)).prod ((Set.finite_Icc 1 F.deg).prod hB)).image
      (fun x => jetEquation F x.1 x.2.1 x.2.2)).subset ?_
    rintro P ⟨i, l, b, hl, hlμ, hb, rfl⟩
    refine ⟨(i, l, b), ⟨Set.mem_univ _, ⟨hl, hlμ⟩, ?_⟩, rfl⟩
    show exponentWeight w'' b < F.deg
    exact hb.trans_le (by exact_mod_cast hlμ)
  have hρ'E : ∀ P ∈ E, ρ' P = 0 := by
    rintro P (hP | ⟨i, l, b, hl, hlμ, hb, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hP]
      exact hρ'0
    · refine hJ'.2 i l b hl hlμ (lt_of_le_of_lt ?_ hb)
      exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
  let T : Finset (JetVar σ ι) := hEfin.toFinset.biUnion fun P => P.vars
  have hvars : ∀ P ∈ E, (P.vars : Set (JetVar σ ι)) ⊆ Set.range (Subtype.val : T → JetVar σ ι) := by
    intro P hP v hv
    exact ⟨⟨v, Finset.mem_biUnion.2 ⟨P, hEfin.mem_toFinset.2 hP, hv⟩⟩, rfl⟩
  let S : Set (MvPolynomial T k) := {q | MvPolynomial.rename Subtype.val q ∈ E}
  have hk' : ∃ z : T → k', ∀ q ∈ S, MvPolynomial.eval₂ j z q = 0 := by
    refine ⟨fun t => ρ' (MvPolynomial.X t.1), fun q hq => ?_⟩
    have h := hρ'E _ hq
    rw [MvPolynomial.aeval_unique ρ', MvPolynomial.aeval_rename, MvPolynomial.aeval_def] at h
    exact h
  obtain ⟨z, hz⟩ := separable_exists_common_zero j hj S hk'
  let ρ₀ : JetRing σ ι k →ₐ[k] k :=
    MvPolynomial.aeval fun v => if h : v ∈ T then z ⟨v, h⟩ else 0
  have hρ₀E : ∀ P ∈ E, ρ₀ P = 0 := by
    intro P hP
    obtain ⟨q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P Subtype.val
      Subtype.val_injective (hvars P hP)
    have hq := hz q hP
    have hcomp : ((fun v => if h : v ∈ T then z ⟨v, h⟩ else 0) ∘ Subtype.val : T → k) = z :=
      funext fun t => by simp only [Function.comp_apply, dif_pos t.2, Subtype.coe_eta]
    rw [MvPolynomial.aeval_rename, hcomp]
    exact hq
  obtain ⟨c, Y, hY, hiff⟩ := jets_exists_pair F (k' := k) ρ₀ (hρ₀E _ (Or.inl rfl))
  let v : Centre σ k := ⟨Y, w'', hY, fun s => he0.le.trans (le_max_right _ _)⟩
  have hadmv : F.Admissible c v := by
    have h := (hiff v rfl).2 ⟨fun s => ⟨he0.le.trans (le_max_right _ _), max_le (hadm.1 s) he1⟩,
      fun i l b hl hlμ hb => hρ₀E _ (Or.inr ⟨i, l, b, hl, hlμ, hb, rfl⟩)⟩
    rwa [show algebraMap k k = RingHom.id k from rfl, MvPowerSeries.map_id, map_id] at h
  exact absurd ((F.inv_le g hadmv).trans_lt hψe) (lt_irrefl _)

end MonicSystem

end LargeCharacteristic

end
