import Desingularization.LogResolution.ThickLocalUniformization.BoundedCoeffSeries
import Desingularization.LogResolution.ThickLocalUniformization.CoeffsToSumMap
open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
variable {K Ω : Type u} [Field K] [NormedField Ω] [IsUltrametricDist Ω] {P : K →+* Ω} {σ τ : Type} {b : σ → Ω}
  {F : MvPowerSeries σ K} {z : Ω}

noncomputable abbrev coeRingHom (σ : Type) (K : Type u) [Field K] : MvPolynomial σ K →+* MvPowerSeries σ K :=
  MvPolynomial.coeToMvPowerSeries.ringHom

theorem coeRingHom_apply (Q : MvPolynomial σ K) : coeRingHom σ K Q = (Q : MvPowerSeries σ K) := rfl

theorem constantCoeff_coe_mvPolynomial {Q : MvPolynomial σ K} : constantCoeff (Q : MvPowerSeries σ K) = Q.coeff 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]

theorem hasValueAt_of_approx_quotients (hb : ∀ i, ‖b i‖ ≤ 1) (hF : ∃ t, CoeffsBoundedBy P F t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (G H : MvPowerSeries σ K) (γ η : Ω), HasValueAt P b G γ ∧ HasValueAt P b H η ∧ CoeffsBoundedBy P G 1 ∧
      constantCoeff G = 1 ∧ CoeffsBoundedBy P (F * G - H) ε ∧ ‖z * γ - η‖ ≤ ε) : HasValueAt P b F z := by
  refine ⟨hF, fun ε hε => ?_⟩
  obtain ⟨t, ht⟩ := hF
  set M := t + ‖z‖ + 1 with hM
  have ht0 := ht.nonneg
  have hz0 := norm_nonneg z
  have hM0 : 1 ≤ M := by linarith
  set δ := min 1 (ε / M) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδM : δ * M ≤ ε := by
    have := min_le_right 1 (ε / M)
    rwa [le_div_iff₀ (by linarith)] at this
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := by nlinarith
  obtain ⟨G, H, γ, η, hG, hH, hG1, hG0, hE, hv⟩ := h δ hδ0
  obtain ⟨N₁, Q₁, a1, a2, a3, a4⟩ := hG.2 δ hδ0
  obtain ⟨N₂, Q₂, b1, b2, b3, b4⟩ := hH.2 δ hδ0
  set c : K := 1 - N₁.coeff 0 with hc
  have hc' : ‖P c‖ ≤ δ := by
    have := a3 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, hG0, constantCoeff_coe_mvPolynomial, constantCoeff_coe_mvPolynomial, a1, mul_one] at this
  set E : MvPowerSeries σ K := (G * (Q₁ : MvPowerSeries σ K) - (N₁ : MvPowerSeries σ K)) - C c with hEd
  have hE1 : CoeffsBoundedBy P E δ := a3.sub (CoeffsBoundedBy.of_norm_C_le c hc')
  have e1 : ((N₁ + MvPolynomial.C c : MvPolynomial σ K) : MvPowerSeries σ K) = G * (Q₁ : MvPowerSeries σ K) - E := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_C, hEd]; ring
  refine ⟨N₂ * Q₁, (N₁ + MvPolynomial.C c) * Q₂, ?_, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq] at *
    rw [map_mul, map_add, b1, MvPolynomial.constantCoeff_C, hc]; ring
  · rw [MvPolynomial.coe_mul, e1]; exact ((hG1.mul_of_coeffsBoundedBy_one_right a2).sub (hE1.mono hδ1)).mul_of_coeffsBoundedBy_one_right b2
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, e1,
      show F * ((G * (Q₁ : MvPowerSeries σ K) - E) * (Q₂ : MvPowerSeries σ K)) - (N₂ : MvPowerSeries σ K) * (Q₁ : MvPowerSeries σ K) =
        (F * G - H) * ((Q₁ : MvPowerSeries σ K) * (Q₂ : MvPowerSeries σ K)) +
        (H * (Q₂ : MvPowerSeries σ K) - (N₂ : MvPowerSeries σ K)) * (Q₁ : MvPowerSeries σ K) -
        E * (F * (Q₂ : MvPowerSeries σ K)) by ring]
    exact (((hE.mul_of_coeffsBoundedBy_one_right (a2.mul_of_coeffsBoundedBy_one_right b2)).mono hδε).add ((b3.mul_of_coeffsBoundedBy_one_right a2).mono hδε)).sub
      ((hE1.mul ((ht.mul_of_coeffsBoundedBy_one_right b2).mono (show t ≤ M by linarith))).mono hδM)
  · have q1 := norm_evalHom_le_of_coeffsBoundedBy hb a2
    have q2 := norm_evalHom_le_of_coeffsBoundedBy hb b2
    have e2 : evalHom P b (MvPolynomial.C c : MvPolynomial σ K) = P c := by simp [evalHom]
    rw [map_mul, map_mul, map_add, e2,
      show z * ((evalHom P b N₁ + P c) * evalHom P b Q₂) - evalHom P b N₂ * evalHom P b Q₁ =
        (z * γ - η) * (evalHom P b Q₁ * evalHom P b Q₂) + (η * evalHom P b Q₂ - evalHom P b N₂) * evalHom P b Q₁ -
        ((γ * evalHom P b Q₁ - evalHom P b N₁) - P c) * (z * evalHom P b Q₂) by ring]
    have q3 : ‖evalHom P b Q₁ * evalHom P b Q₂‖ ≤ 1 := by simpa using norm_mul_le_mul_of_le q1 q2
    have q4 : ‖z * evalHom P b Q₂‖ ≤ M := by have := norm_mul_le_mul_of_le (le_refl ‖z‖) q2; linarith
    exact norm_sub_le_of_le (norm_add_le_of_le (by have := norm_mul_le_mul_of_le hv q3; linarith) (by have := norm_mul_le_mul_of_le b4 q1; linarith))
      ((norm_mul_le_mul_of_le (norm_sub_le_of_le a4 hc') q4).trans hδM)

theorem exists_hasValueAt_of_approx_quotients [CompleteSpace Ω] (hg : IsGaussPoint P b) (hF : ∃ t, CoeffsBoundedBy P F t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (G H : MvPowerSeries σ K) (γ η : Ω), HasValueAt P b G γ ∧ HasValueAt P b H η ∧ CoeffsBoundedBy P G 1 ∧
      constantCoeff G = 1 ∧ CoeffsBoundedBy P (F * G - H) ε) : ∃ z, HasValueAt P b F z := by
  choose G H γ η hG hH hG1 hG0 hE using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hγ : ∀ n, ‖γ n‖ = 1 := fun n => (hG n).norm_eq_one hg (hG1 n) (hG0 n)
  have hγ0 : ∀ n, γ n ≠ 0 := fun n h0 => by have := hγ n; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hmono : ∀ {N n : ℕ}, N ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun h => Nat.one_div_le_one_div h
  have hd : ∀ n m N : ℕ, N ≤ n → N ≤ m → dist (η n / γ n) (η m / γ m) ≤ 1 / ((N : ℝ) + 1) := by
    intro n m N hn hm
    have h1 := (((hH n).mul hg.1 (hG m)).sub hg.1 ((hH m).mul hg.1 (hG n))).norm_le hg (t := 1 / ((N : ℝ) + 1)) (by
      rw [show H n * G m - H m * G n = (F * G m - H m) * G n - (F * G n - H n) * G m by ring]
      exact (((hE m).mul_of_coeffsBoundedBy_one_right (hG1 n)).mono (hmono hm)).sub (((hE n).mul_of_coeffsBoundedBy_one_right (hG1 m)).mono (hmono hn)))
    rw [dist_eq_norm, div_sub_div _ _ (hγ0 n) (hγ0 m), norm_div, norm_mul, hγ, hγ, mul_one, div_one, mul_comm (γ n)]
    exact h1
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0 _ hd tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨z, hasValueAt_of_approx_quotients hg.1 hF fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨G n, H n, γ n, η n, hG n, hH n, hG1 n, hG0 n, (hE n).mono hn.le, ?_⟩
  have h2 : dist z (η n / γ n) ≤ 1 / ((n : ℝ) + 1) :=
    le_of_tendsto (hz.dist tendsto_const_nhds) (eventually_atTop.2 ⟨n, fun m hm => hd m n n hm le_rfl⟩)
  rw [show z * γ n - η n = (z - η n / γ n) * γ n by field_simp [hγ0 n], norm_mul, hγ, mul_one, ← dist_eq_norm]
  exact h2.trans hn.le

structure IsBoundedSeriesHomWithValues (P : K →+* Ω) (b' : τ → Ω) (Φ : MvPowerSeries σ K →+* MvPowerSeries τ K) (ψ : MvPolynomial σ K →+* Ω) : Prop where
  bd : ∀ F t, CoeffsBoundedBy P F t → CoeffsBoundedBy P (Φ F) t
  c0 : ∀ Q : MvPolynomial σ K, constantCoeff (Φ Q) = Q.coeff 0
  val : ∀ Q : MvPolynomial σ K, HasValueAt P b' (Φ Q) (ψ Q)

variable {b' : τ → Ω} {Φ : MvPowerSeries σ K →+* MvPowerSeries τ K} {ψ : MvPolynomial σ K →+* Ω}

theorem IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt (hb : ∀ i, ‖b' i‖ ≤ 1) (bd : ∀ F t, CoeffsBoundedBy P F t → CoeffsBoundedBy P (Φ F) t) (cC : ∀ c, constantCoeff (Φ (C c)) = c)
    (cX : ∀ i, constantCoeff (Φ (X i)) = 0) (vC : ∀ c, HasValueAt P b' (Φ (C c)) (ψ (MvPolynomial.C c)))
    (vX : ∀ i, HasValueAt P b' (Φ (X i)) (ψ (MvPolynomial.X i))) : IsBoundedSeriesHomWithValues P b' Φ ψ := by
  refine ⟨bd, fun Q => ?_, fun Q => HasValueAt.of_ringHom_mvPolynomial hb (Φ.comp (coeRingHom σ K)) ψ (fun c => ?_) (fun i => ?_) Q⟩
  · have : (constantCoeff.comp (Φ.comp (coeRingHom σ K))) = MvPolynomial.constantCoeff :=
      MvPolynomial.ringHom_ext (fun c => by simp [coeRingHom_apply, cC]) (fun i => by simp [coeRingHom_apply, cX])
    exact RingHom.congr_fun this Q
  · rw [RingHom.comp_apply, coeRingHom_apply, MvPolynomial.coe_C]; exact vC c
  · rw [RingHom.comp_apply, coeRingHom_apply, MvPolynomial.coe_X]; exact vX i

theorem IsBoundedSeriesHomWithValues.hasValueAt_of_approx (T : IsBoundedSeriesHomWithValues P b' Φ ψ) (hb : ∀ i, ‖b' i‖ ≤ 1) (hF : ∃ t, CoeffsBoundedBy P F t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧ CoeffsBoundedBy P (Q : MvPowerSeries σ K) 1 ∧
      CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε ∧ ‖z * ψ Q - ψ N‖ ≤ ε) : HasValueAt P b' (Φ F) z :=
  hasValueAt_of_approx_quotients hb (hF.imp fun t ht => T.bd F t ht) fun ε hε => by
    obtain ⟨N, Q, h1, h2, h3, h4⟩ := h ε hε
    exact ⟨Φ Q, Φ N, ψ Q, ψ N, T.val Q, T.val N, T.bd _ _ h2, by rw [T.c0, h1],
      by rw [← map_mul, ← map_sub]; exact T.bd _ _ h3, h4⟩

theorem IsBoundedSeriesHomWithValues.exists_hasValueAt [CompleteSpace Ω] (T : IsBoundedSeriesHomWithValues P b' Φ ψ) (hg : IsGaussPoint P b') (h : HasValueAt P b F z) : ∃ z', HasValueAt P b' (Φ F) z' :=
  exists_hasValueAt_of_approx_quotients hg (h.1.imp fun t ht => T.bd F t ht) fun ε hε => by
    obtain ⟨N, Q, h1, h2, h3, -⟩ := h.2 ε hε
    exact ⟨Φ Q, Φ N, ψ Q, ψ N, T.val Q, T.val N, T.bd _ _ h2, by rw [T.c0, h1],
      by rw [← map_mul, ← map_sub]; exact T.bd _ _ h3⟩

noncomputable def substRingHom [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) :
    MvPowerSeries σ K →+* MvPowerSeries τ K := (substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hc0)).toRingHom

theorem substRingHom_apply [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) (F : MvPowerSeries σ K) :
    substRingHom c hc0 F = subst c F := by simp [substRingHom, coe_substAlgHom]

theorem substRingHom_C [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) (a : K) :
    substRingHom c hc0 (C a) = C a := (substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hc0)).commutes a

theorem substRingHom_X [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) (i : σ) :
    substRingHom c hc0 (X i) = c i := by rw [substRingHom_apply, subst_X (hasSubst_of_constantCoeff_zero hc0)]

theorem isBoundedSeriesHomWithValues_substRingHom [Finite σ] (hb : ∀ i, ‖b' i‖ ≤ 1) {c : σ → MvPowerSeries τ K} (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hcb : ∀ i, CoeffsBoundedBy P (c i) 1) {w : σ → Ω} (hw : ∀ i, HasValueAt P b' (c i) (w i)) : IsBoundedSeriesHomWithValues P b' (substRingHom c hc0) (evalHom P w) :=
  IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt hb (fun F t h => by rw [substRingHom_apply]; exact h.subst hc0 hcb) (fun a => by rw [substRingHom_C, constantCoeff_C])
    (fun i => by rw [substRingHom_X, hc0]) (fun a => by rw [substRingHom_C]; simpa [evalHom] using HasValueAt.hasValueAt_C a)
    (fun i => by rw [substRingHom_X]; simpa [evalHom] using hw i)

theorem HasValueAt.subst [Finite σ] (hb : ∀ i, ‖b' i‖ ≤ 1) {c : σ → MvPowerSeries τ K} (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hcb : ∀ i, CoeffsBoundedBy P (c i) 1) {w : σ → Ω} (hw : ∀ i, HasValueAt P b' (c i) (w i)) (h : HasValueAt P w F z) :
    HasValueAt P b' (MvPowerSeries.subst c F) z := by
  rw [← substRingHom_apply c hc0]; exact (isBoundedSeriesHomWithValues_substRingHom hb hc0 hcb hw).hasValueAt_of_approx hb h.1 h.2

theorem HasValueAt.map_isometry (j : Ω →+* Ω) (hj : ∀ x, ‖j x‖ = ‖x‖) (hP : ∀ f, j (P f) = P f) (h : HasValueAt P b F z) :
    HasValueAt P (fun i => j (b i)) F (j z) := ⟨h.1, fun ε hε => by
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  have e : j.comp (evalHom P b) = evalHom P (fun i => j (b i)) :=
    MvPolynomial.ringHom_ext (fun c => by simp [evalHom, hP]) (fun i => by simp [evalHom])
  refine ⟨N, Q, h1, h2, h3, ?_⟩
  rw [← e, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub, hj]; exact h4⟩

theorem HasValueAt.eq_of_approx (hg : IsGaussPoint P b) (h : HasValueAt P b F z) {z' : Ω}
    (h' : ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧
      CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε ∧ ‖z' * evalHom P b Q - evalHom P b N‖ ≤ ε) : z' = z := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨N, Q, h1, h3, h4⟩ := h' ε hε
  have h5 := ((h.mul hg.1 (HasValueAt.coe_mvPolynomial Q)).sub hg.1 (HasValueAt.coe_mvPolynomial N)).norm_le hg h3
  have h6 : ‖(z' - z) * evalHom P b Q‖ ≤ ε := by
    rw [show (z' - z) * evalHom P b Q = (z' * evalHom P b Q - evalHom P b N) - (z * evalHom P b Q - evalHom P b N) by ring]
    exact norm_sub_le_of_le h4 h5
  rw [norm_mul] at h6
  have := le_mul_of_one_le_right (norm_nonneg (z' - z)) (hg.one_le_norm_evalHom_of_coeff_zero_eq_one h1)
  linarith

theorem HasValueAt.mem_closure (hg : IsGaussPoint P b) (h : HasValueAt P b F z) (L : Subfield Ω) (hP : ∀ f, P f ∈ L) (hb : ∀ i, b i ∈ L) :
    z ∈ closure (L : Set Ω) := by
  have hL : ∀ Q : MvPolynomial σ K, evalHom P b Q ∈ L := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [evalHom] using hP a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa [evalHom] using hb i)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨N, Q, h1, h2, -, h4⟩ := h.2 (ε / 2) (by linarith)
  have hq : ‖evalHom P b Q‖ = 1 := le_antisymm (norm_evalHom_le_of_coeffsBoundedBy hg.1 h2) (hg.one_le_norm_evalHom_of_coeff_zero_eq_one h1)
  have hq0 : evalHom P b Q ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq; exact zero_ne_one hq
  refine ⟨evalHom P b N / evalHom P b Q, div_mem (hL N) (hL Q), ?_⟩
  rw [dist_eq_norm, show z - evalHom P b N / evalHom P b Q = (z * evalHom P b Q - evalHom P b N) / evalHom P b Q by field_simp, norm_div, hq, div_one]
  linarith
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
