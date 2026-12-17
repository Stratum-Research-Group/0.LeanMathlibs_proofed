import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.SaturatedField
import LargeCharacteristic.Invariant.Jets
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal
open Filter Topology

variable {p N : ℕ} [Fact p.Prime] {σ k ι : Type*} [Fintype σ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem attain_map_id : F.map (MvPowerSeries.map (σ := σ) (algebraMap k k)) = F := by
  rw [show algebraMap k k = RingHom.id k from rfl, MvPowerSeries.map_id, map_id]

private theorem attain_eval_rename {J : Type*} (ρ : MvPolynomial J k →ₐ[k] k) {f : J → ℕ}
    (x : ℕ → k) (hx : ∀ v, x (f v) = ρ (MvPolynomial.X v)) (P : MvPolynomial J k) :
    MvPolynomial.eval x (MvPolynomial.rename f P) = ρ P := by
  rw [MvPolynomial.eval_rename]
  conv_rhs => rw [MvPolynomial.aeval_unique ρ]
  show MvPolynomial.eval (x ∘ f) P = MvPolynomial.eval (ρ ∘ MvPolynomial.X) P
  rw [show (x ∘ f) = (ρ ∘ MvPolynomial.X) from funext hx]

theorem attain_exists_isOptimal [Finite ι] (hk : IsSaturatedField k) (g : Gauge N)
    (hσ : Fintype.card σ ≤ N) (hinv : F.inv g ≠ ⊤) :
    ∃ (c : ι → MvPowerSeries σ k) (v : Centre σ k), F.IsOptimal g c v := by
  classical
  have hFid := attain_map_id F
  set r := (F.inv g).toReal with hrdef
  have hr : F.inv g = ENNReal.ofReal r := (ENNReal.ofReal_toReal hinv).symm
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hseq : ∀ n : ℕ, ∃ (c : ι → MvPowerSeries σ k) (C : Centre σ k),
      F.Admissible c C ∧ g.psi C.w < r + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : F.inv g < ENNReal.ofReal (r + 1 / ((n : ℝ) + 1)) := by
      rw [hr]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    simp only [MonicSystem.inv, iInf_lt_iff] at hlt
    obtain ⟨c, C, hC, hlt'⟩ := hlt
    exact ⟨c, C, hC, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hlt'⟩
  choose cs Cs hadm hlt using hseq
  have hge : ∀ n, r ≤ g.psi (Cs n).w := fun n => by
    have h := F.inv_le g (hadm n)
    rw [hr] at h
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg (Cs n).nonneg)).1 h
  have hK : IsCompact (Set.pi Set.univ fun _ : σ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, (Cs n).w ∈ Set.pi Set.univ fun _ : σ => Set.Icc (0 : ℝ) 1 :=
    fun n s _ => ⟨(Cs n).nonneg s, (hadm n).1 s⟩
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hw01 : ∀ s, 0 ≤ w s ∧ w s ≤ 1 := fun s => hw s (Set.mem_univ s)
  have hψ : g.psi w = r := by
    have ht : Tendsto (fun n => g.psi (Cs (φ n)).w) atTop (𝓝 (g.psi w)) :=
      (g.psi_continuous.tendsto w).comp hlim
    have hup : Tendsto (fun n => r + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 r) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using h0.const_add r
    exact tendsto_nhds_unique ht (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => hge (φ n)) (fun n => (hlt (φ n)).le))
  have hpt : ∀ n, ∃ ρ : JetRing σ ι k →ₐ[k] k, ρ jetDetEquation = 0 ∧
      JetAdmissible F ρ (Cs n).w := by
    intro n
    obtain ⟨ρ, h0, hiff⟩ := jets_exists_point F (k' := k) (cs n) (Cs n).Y (Cs n).isParameters
    refine ⟨ρ, h0, (hiff (Cs n) rfl).1 ?_⟩
    rw [hFid]
    exact hadm n
  choose ρs hρ0 hρadm using hpt
  obtain ⟨f, hf⟩ := exists_injective_nat (JetVar σ ι)
  let xs : ℕ → ℕ → k := fun n => Function.extend f (fun v => ρs n (MvPolynomial.X v)) 0
  have hxs : ∀ n v, xs n (f v) = ρs n (MvPolynomial.X v) := fun n v => hf.extend_apply _ _ v
  let E : Set (JetRing σ ι k) := {jetDetEquation} ∪
    {P | ∃ i l b, 1 ≤ l ∧ l ≤ F.deg ∧ exponentWeight w b < l ∧ jetEquation F i l b = P}
  let S : Set (MvPolynomial ℕ k) := MvPolynomial.rename f '' E
  have hS : S.Countable := by
    refine Set.Countable.image ?_ _
    refine (Set.countable_singleton _).union ((Set.countable_range
      (fun x : ι × ℕ × (σ →₀ ℕ) => jetEquation F x.1 x.2.1 x.2.2)).mono ?_)
    rintro P ⟨i, l, b, -, -, -, rfl⟩
    exact ⟨(i, l, b), rfl⟩
  have hev : ∀ P ∈ S, ∀ᶠ n in atTop, MvPolynomial.eval (xs (φ n)) P = 0 := by
    rintro _ ⟨P, hP, rfl⟩
    rcases hP with hP | ⟨i, l, b, hl, hlμ, hb, rfl⟩
    · rw [Set.mem_singleton_iff.1 hP]
      exact Eventually.of_forall fun n => by
        rw [attain_eval_rename (ρs (φ n)) _ (hxs (φ n)), hρ0]
    · have hc : Continuous (fun u : σ → ℝ => exponentWeight u b) := by
        unfold exponentWeight
        fun_prop
      have hcont : Tendsto (fun n => exponentWeight (Cs (φ n)).w b) atTop
          (𝓝 (exponentWeight w b)) := (hc.tendsto w).comp hlim
      filter_upwards [hcont (Iio_mem_nhds hb)] with n hn
      rw [attain_eval_rename (ρs (φ n)) _ (hxs (φ n))]
      exact (hρadm (φ n)).2 i l b hl hlμ hn
  obtain ⟨x, hx⟩ := hk.exists_common_zero S hS (fun Fs hFs => by
    have h := (Filter.eventually_all_finset Fs).2 (fun P hP => hev P (hFs hP))
    obtain ⟨n, hn⟩ := h.exists
    exact ⟨xs (φ n), hn⟩)
  let ρ : JetRing σ ι k →ₐ[k] k := MvPolynomial.aeval (x ∘ f)
  have hρE : ∀ P ∈ E, ρ P = 0 := by
    intro P hP
    have h := hx _ ⟨P, hP, rfl⟩
    rwa [attain_eval_rename ρ x (fun v => by simp [ρ])] at h
  obtain ⟨c, Y, hY, hiff⟩ := jets_exists_pair F (k' := k) ρ (hρE _ (Or.inl rfl))
  let v : Centre σ k := ⟨Y, w, hY, fun s => (hw01 s).1⟩
  have hadmv : F.Admissible c v := by
    have h := (hiff v rfl).2 ⟨hw01, fun i l b hl hlμ hb =>
      hρE _ (Or.inr ⟨i, l, b, hl, hlμ, hb, rfl⟩)⟩
    rwa [hFid] at h
  exact ⟨c, v, hadmv, by rw [hr]; exact congrArg ENNReal.ofReal hψ⟩

theorem attain_weights_rational (g : Gauge N) (hσ : Fintype.card σ ≤ N)
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (h : F.IsOptimal g c v) (s : σ) :
    ∃ q : ℚ, v.w s = q := by
  classical
  obtain ⟨φ, hφ⟩ := FormalInverseFunction.isStraightenable_of_isParameters v.isParameters
  let EE : Set ((σ →₀ ℕ) × ℕ) := {x | 1 ≤ x.2 ∧ x.2 ≤ F.deg ∧ ∃ i,
    MvPowerSeries.coeff x.1 (φ ((Polynomial.taylor (c i) (F.f i)).coeff (F.deg - x.2))) ≠ 0}
  have hw : v.w ∈ gaugePolytope EE := by
    refine ⟨fun s => ⟨v.nonneg s, h.1.1 s⟩, ?_⟩
    rintro ⟨b, l⟩ ⟨hl, hlμ, i, hb⟩
    exact (v.mem_ideal_iff hφ l _).1 (h.1.2 i l hl hlμ) b hb
  have hmin : ∀ w' ∈ gaugePolytope EE, g.psi v.w ≤ g.psi w' := by
    intro w' hw'
    let C' : Centre σ k := ⟨v.Y, w', v.isParameters, fun s => (hw'.1 s).1⟩
    have hC' : F.Admissible c C' := by
      refine ⟨fun s => (hw'.1 s).2, fun i l hl hlμ => ?_⟩
      exact (C'.mem_ideal_iff hφ l _).2 fun b hb => hw'.2 (b, l) ⟨hl, hlμ, i, hb⟩
    have h1 := F.inv_le g hC'
    rw [← h.2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg fun s => (hw'.1 s).1)).1 h1
  exact g.rational_of_isMinOn_gaugePolytope hσ (EE := EE) ⟨F.deg, by intro x hx; exact hx.2.1⟩ hw hmin s

end MonicSystem

end LargeCharacteristic

end
