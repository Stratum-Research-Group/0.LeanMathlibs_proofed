import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogGerm.StratumInv
import LargeCharacteristic.Mixed.LogGerm.LiftOpt

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logLiftProof_span_le {R : Type*} [CommRing R] (v : RealValuation R)
    (h0 : ∀ h, 0 ≤ v h) {G : Set R} {q : WithTop ℝ} (hG : ∀ y ∈ G, q ≤ v y) :
    ∀ y ∈ Ideal.span G, q ≤ v y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact hG z hz
  | zero => rw [v.map_zero]; exact le_top
  | add z z' _ _ hz hz' => exact le_trans (le_min hz hz') (v.map_add z z')
  | smul c z _ hz =>
    rw [smul_eq_mul, v.map_mul]
    calc q = 0 + q := (zero_add q).symm
      _ ≤ v c + v z := add_le_add (h0 c) hz

theorem logLiftProof_prod_le {R : Type*} [CommRing R] (v : RealValuation R) {κ : Type*}
    (s : Finset κ) (f : κ → R) (t : κ → ℝ) (h : ∀ k ∈ s, ((t k : ℝ) : WithTop ℝ) ≤ v (f k)) :
    ((∑ k ∈ s, t k : ℝ) : WithTop ℝ) ≤ v (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk, v.map_mul, WithTop.coe_add]
    exact add_le_add (h k (Finset.mem_insert_self _ _))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

theorem logLiftProof_pow_le {R : Type*} [CommRing R] (v : RealValuation R) (y : R) (t : ℝ)
    (n : ℕ) (h : ((t : ℝ) : WithTop ℝ) ≤ v y) :
    (((n : ℝ) * t : ℝ) : WithTop ℝ) ≤ v (y ^ n) := by
  rw [v.map_pow, ← nsmul_eq_mul, WithTop.coe_nsmul]
  exact nsmul_le_nsmul_right h n

theorem logLiftProof_monomial_le {O R : Type*} [CommRing O] [CommRing R] (φ : O →+* R)
    (v : RealValuation R) (h0 : ∀ h, 0 ≤ v h) {a : ℕ} {ι : Type} [Fintype ι] (Y : Fin a → O)
    (w : Fin a → ℚ) (e : ι → O) (ε : ι → ℚ) {r : ℝ} (hr : 0 ≤ r)
    (hY : ∀ j, (((w j : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (φ (Y j)))
    (he : ∀ j, (((ε j : ℝ) * r : ℝ) : WithTop ℝ) ≤ v (φ (e j))) (q : ℝ) :
    ∀ y ∈ (logMonomialIdeal Y w e ε q).map φ, ((q * r : ℝ) : WithTop ℝ) ≤ v y := by
  rw [logMonomialIdeal, Ideal.map_span]
  apply logLiftProof_span_le v h0
  rintro _ ⟨g, ⟨b, c, hq, rfl⟩, rfl⟩
  rw [map_mul, map_prod, map_prod, v.map_mul]
  have h1 := logLiftProof_prod_le v Finset.univ (fun j => φ (Y j ^ b j))
    (fun j => (b j : ℝ) * ((w j : ℝ) * r)) (fun j _ => by
      rw [map_pow]
      exact logLiftProof_pow_le v _ _ _ (hY j))
  have h2 := logLiftProof_prod_le v Finset.univ (fun j => φ (e j ^ c j))
    (fun j => (c j : ℝ) * ((ε j : ℝ) * r)) (fun j _ => by
      rw [map_pow]
      exact logLiftProof_pow_le v _ _ _ (he j))
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  have hsum : (∑ j, (b j : ℝ) * ((w j : ℝ) * r)) + ∑ j, (c j : ℝ) * ((ε j : ℝ) * r) =
      (∑ j, (b j : ℝ) * (w j : ℝ) + ∑ j, (c j : ℝ) * (ε j : ℝ)) * r := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> (apply Finset.sum_congr rfl; intro j _; ring)
  rw [hsum]
  exact mul_le_mul_of_nonneg_right hq hr

theorem logLiftProof_mem_level {R : Type*} [CommRing R] {k : ℕ} (z : Fin k → R) (ω : Fin k → ℝ)
    (J : ℕ → Ideal R)
    (hJ : ∀ v : RealValuation R, (∀ h : R, 0 ≤ v h) → ∀ r : ℝ, 0 ≤ r →
      (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) →
        ∀ l : ℕ, ∀ y ∈ J l, (((l : ℝ) * r : ℝ) : WithTop ℝ) ≤ v y)
    {g : R} {n : ℕ} {c : ℕ → R} (hc : ∀ l, c l ∈ J l)
    (heq : g ^ n + ∑ l ∈ Finset.Icc 1 n, c l * g ^ (n - l) = 0) :
    g ∈ valuativeLevel z ω 1 := by
  intro v _ h0 r hr hz
  rw [one_mul]
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← ht] at hlt
  have htr : t < r := by exact_mod_cast hlt
  have hsum : (((n : ℝ) * t + (r - t) : ℝ) : WithTop ℝ) ≤
      v (∑ l ∈ Finset.Icc 1 n, c l * g ^ (n - l)) := by
    apply AddValuation.map_le_sum
    intro l hl
    rw [Finset.mem_Icc] at hl
    rw [v.map_mul]
    have h1 := hJ v h0 r hr hz l (c l) (hc l)
    have h2 := logLiftProof_pow_le v g t (n - l) (le_of_eq ht)
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl.1
    have hln : ((n - l : ℕ) : ℝ) = n - l := by rw [Nat.cast_sub hl.2]
    rw [hln]
    nlinarith [mul_nonneg (sub_nonneg.2 htr.le) (sub_nonneg.2 hl1)]
  have hgn : v (g ^ n) = v (∑ l ∈ Finset.Icc 1 n, c l * g ^ (n - l)) := by
    rw [eq_neg_of_add_eq_zero_left heq, v.map_neg]
  have h4 : v (g ^ n) = (((n : ℝ) * t : ℝ) : WithTop ℝ) := by
    rw [v.map_pow, ← ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [← hgn, h4, WithTop.coe_le_coe] at hsum
  linarith

theorem logLiftProof_main {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)
    {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {ι : Type} [Fintype ι]
    (e : ι → O) (hO : LogLocal p₀ d O e) {m a f : ℕ} (x : Fin m → O) (Y : Fin a → O)
    (u : Fin f → O) (w : Fin a → ℚ)
    (hL : IsLogLift (logOIdeal gau O e) (logOCentre gau O e) e (logOWeights gau O e) x Y u w) :
    IsLogGermLift (e := logOFamily O e) gau (fun i => algebraMap O (logCompletion O) (x i))
        (fun j => algebraMap O (logCompletion O) (Y j))
        (fun k => algebraMap O (logCompletion O) (u k)) w ∧
      (fun k => (logEpStar (logCompletion O) (logOFamily O e) gau gau k : ℝ)) ∈
        logOmega (e := logOFamily O e) (fun i => algebraMap O (logCompletion O) (x i))
          (fun j => algebraMap O (logCompletion O) (Y j)) w := by
  obtain ⟨hD, hchar⟩ := logLocal_completion_isLogGerm hO
  obtain ⟨hw, hgen, hdim, hideal, -, heqn⟩ := hL
  have hε : ∀ j, logOWeights gau O e j =
      logEpStar (logCompletion O) (logOFamily O e) gau gau (Fintype.equivFin ι j) :=
    logOWeights_eq_logEpStar e gau
  have hêj : ∀ j, algebraMap O (logCompletion O) (e j) =
      logOFamily O e (Fintype.equivFin ι j) := by
    intro j
    simp [logOFamily]
  have hg' : gau.Good (ringChar (ResidueField (logCompletion O))) :=
    hg _ (by rw [hchar]; exact hO.le_residueChar)

  have hrange : ∀ {κ : Type} (z : κ → O), (algebraMap O (logCompletion O)) '' Set.range z =
      Set.range (fun i => algebraMap O (logCompletion O) (z i)) :=
    fun z => (Set.range_comp _ z).symm
  have hrangeE : Set.range (fun j => algebraMap O (logCompletion O) (e j)) =
      Set.range (logOFamily O e) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fintype.equivFin ι j, (hêj j).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(Fintype.equivFin ι).symm k, by simp [logOFamily]⟩
  have hspan : Ideal.span (Set.range (fun i => algebraMap O (logCompletion O) (x i)) ∪
      Set.range (fun j => algebraMap O (logCompletion O) (Y j)) ∪
      Set.range (fun k => algebraMap O (logCompletion O) (u k)) ∪
      Set.range (logOFamily O e)) = maximalIdeal (logCompletion O) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    have hmap := congrArg (Ideal.map (algebraMap O (logCompletion O))) hgen
    rw [← hmap, Ideal.map_span, Set.image_union,
      Set.image_union, Set.image_union, hrange x, hrange Y, hrange u, hrange e, hrangeE]
  have hdim' : ringKrullDim (logCompletion O) =
      ((a + f + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
    rw [Excellent.completionFacts_ringKrullDim O]
    exact hdim

  have hrad : (Ideal.span (Set.range (logOFamily O e))).radical ≠ ⊤ := by
    have hle : Ideal.span (Set.range (logOFamily O e)) ≤ maximalIdeal (logCompletion O) := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hD.mem_maximalIdeal k
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      ((Ideal.IsPrime.radical_le_iff inferInstance).2 hle)
  have : Nontrivial (logStratum (logCompletion O) (logOFamily O e)) :=
    Ideal.Quotient.nontrivial_iff.2 hrad

  have hlev : ∀ i, logStratumMk (logCompletion O) (logOFamily O e)
      (algebraMap O (logCompletion O) (x i)) ∈
      valuativeLevel (fun j => logStratumMk (logCompletion O) (logOFamily O e)
        (algebraMap O (logCompletion O) (Y j))) (fun j => (w j : ℝ)) 1 := by
    intro i
    obtain ⟨n, c, -, hc, heq⟩ := heqn i
    set ψ := (logStratumMk (logCompletion O) (logOFamily O e)).comp
      (algebraMap O (logCompletion O)) with hψ
    have hψe : ∀ j, ψ (e j) = 0 := by
      intro j
      rw [hψ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hêj j]
      exact Ideal.le_radical (Ideal.subset_span ⟨_, rfl⟩)
    have heq' : ψ (x i) ^ n + ∑ l ∈ Finset.Icc 1 n, ψ (c l) * ψ (x i) ^ (n - l) = 0 := by
      have := congrArg ψ heq
      simpa [map_add, map_sum, map_mul, map_pow] using this
    exact logLiftProof_mem_level _ _
      (fun l => (logMonomialIdeal Y w e (logOWeights gau O e) (l : ℝ)).map ψ)
      (fun v h0 r hr hz l y hy => logLiftProof_monomial_le ψ v h0 Y w e (logOWeights gau O e) hr
        (fun j => hz j) (fun j => by rw [hψe j, v.map_zero]; exact le_top) (l : ℝ) y hy)
      (fun l => Ideal.mem_map_of_mem ψ (hc l)) heq'

  have hx' : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ i, algebraMap O (logCompletion O) (x i) ∈
      logDIdeal (logCompletion O) (logOFamily O e) gau gau r := by
    intro r hr hr1 i
    have hmem : x i ∈ logOIdeal gau O e r := by
      rw [hideal r hr hr1]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    rw [logOIdeal_eq_comap] at hmem
    exact hmem
  have hY' : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ j, r ≤ (w j : ℝ) →
      algebraMap O (logCompletion O) (Y j) ∈
        logDIdeal (logCompletion O) (logOFamily O e) gau gau r := by
    intro r hr hr1 j hrj
    have hmem : Y j ∈ logOIdeal gau O e r := by
      rw [hideal r hr hr1]
      refine Ideal.mem_sup_right (Ideal.subset_span ⟨Pi.single j 1, 0, ?_, ?_⟩)
      · simp [Pi.single_apply]
        exact hrj
      · simp [Pi.single_apply]
    rw [logOIdeal_eq_comap] at hmem
    exact hmem
  have hpsi : ENNReal.ofReal (gau.psi fun j => (w j : ℝ)) =
      logInv1 (logCompletion O) (logOFamily O e) gau :=
    le_antisymm (logLiftOpt_psi_le gau hg' hD hspan hdim' hw hx' hY')
      (logStratum_inv_le_psi gau hg' hD hspan hdim' hw hlev)

  have hεnn : ∀ k, 0 ≤ (logEpStar (logCompletion O) (logOFamily O e) gau gau k : ℝ) := by
    intro k
    unfold logEpStar
    split_ifs with h
    · obtain ⟨_, _, _, _, _, _, _, -, hmem⟩ := h.choose_spec.1
      exact hmem.1 k
    · simp
  have hΩ : ∀ i, algebraMap O (logCompletion O) (x i) ∈
      valuativeLevel (Fin.append (fun j => algebraMap O (logCompletion O) (Y j))
        (logOFamily O e))
        (Fin.append (fun j => (w j : ℝ))
          (fun k => (logEpStar (logCompletion O) (logOFamily O e) gau gau k : ℝ))) 1 := by
    intro i
    obtain ⟨n, c, -, hc, heq⟩ := heqn i
    have heq' : algebraMap O (logCompletion O) (x i) ^ n + ∑ l ∈ Finset.Icc 1 n,
        algebraMap O (logCompletion O) (c l) * algebraMap O (logCompletion O) (x i) ^ (n - l) =
        0 := by
      have := congrArg (algebraMap O (logCompletion O)) heq
      simpa [map_add, map_sum, map_mul, map_pow] using this
    refine logLiftProof_mem_level _ _
      (fun l => (logMonomialIdeal Y w e (logOWeights gau O e) (l : ℝ)).map
        (algebraMap O (logCompletion O)))
      (fun v h0 r hr hz l y hy => logLiftProof_monomial_le _ v h0 Y w e (logOWeights gau O e) hr
        (fun j => ?_) (fun j => ?_) (l : ℝ) y hy)
      (fun l => Ideal.mem_map_of_mem _ (hc l)) heq'
    · have := hz (Fin.castAdd _ j)
      simpa [Fin.append_left] using this
    · have := hz (Fin.natAdd a (Fintype.equivFin ι j))
      rw [hε j, hêj j]
      simpa [Fin.append_right] using this
  exact ⟨⟨hspan, hdim', hw, hpsi, hlev⟩, hεnn, hΩ⟩

end LargeCharacteristic.Mixed

end
