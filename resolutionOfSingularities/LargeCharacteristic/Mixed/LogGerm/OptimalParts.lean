import LargeCharacteristic.Mixed.LogGerm.Polyhedron
import LargeCharacteristic.Mixed.LogGerm.ConeStratum
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.Foundations.ValuationExtension
import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.Mixed.LogGerm.CompareSplit
import LargeCharacteristic.Mixed.LogGerm.ConeDc
import LargeCharacteristic.Mixed.LogGerm.SolveCore
import LargeCharacteristic.Mixed.LogGerm.SolveCoreSteps

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section OptimalParts

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

private theorem logParts_np_inv_eq_of_roots {σ k ι : Type*} [Fintype σ] [Field k] {Nh : ℕ}
    (gh : Gauge Nh) (F₁ F₂ : MonicSystem (MvPowerSeries σ k) ι)
    (h : ∀ (i : ι) (θ : AlgebraicClosure (FractionRing (MvPowerSeries σ k))),
      θ ∈ ((F₁.f i).map (algebraMap (MvPowerSeries σ k)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ k))))).roots ↔
      θ ∈ ((F₂.f i).map (algebraMap (MvPowerSeries σ k)
        (AlgebraicClosure (FractionRing (MvPowerSeries σ k))))).roots) :
    F₁.inv gh = F₂.inv gh := by
  have key : ∀ (c : ι → MvPowerSeries σ k) (C : Centre σ k), F₁.Admissible c C ↔ F₂.Admissible c C := by
    intro c C
    by_cases hw : ∀ t, C.w t ≤ 1
    · obtain ⟨ν₀, hν₀⟩ := C.exists_realValuation_fractionRing
      obtain ⟨ν, hν⟩ := RealValuation.exists_extension
        (E := AlgebraicClosure (FractionRing (MvPowerSeries σ k))) ν₀
      have hν' : ∀ (z : MvPowerSeries σ k) (r : ℝ), 0 ≤ r → (z ∈ C.ideal r ↔ (r : WithTop ℝ) ≤
          ν (algebraMap (MvPowerSeries σ k) (AlgebraicClosure (FractionRing (MvPowerSeries σ k))) z)) := by
        intro z r _
        rw [IsScalarTower.algebraMap_apply (MvPowerSeries σ k) (FractionRing (MvPowerSeries σ k)), hν,
          hν₀]
      rw [F₁.admissible_iff_roots c C hw ν hν', F₂.admissible_iff_roots c C hw ν hν']
      exact forall_congr' fun i => forall_congr' fun θ => imp_congr_left (h i θ)
    · exact ⟨fun h' => absurd h'.1 hw, fun h' => absurd h'.1 hw⟩
  simp only [MonicSystem.inv, key]

theorem logParts_inv_le_of_split {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j)
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {t₀ : ℝ} (ht₀ : 1 < t₀)
    (hmem : (fun j => (nE j : ℝ) / N / t₀) ∈ logOmega (e := e) x' Y' w')
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) :
    logSystemInv g (F.map (MvPolynomial.coeToMvPowerSeries.ringHom)) ≤ logInv1 D e g := by
  classical
  obtain ⟨G'', hG₁, hG₂⟩ := logCompare_split_of_lift g hS hNg hg hpos hL' ht₀ hmem
  obtain ⟨Dc, _, _, hDc, hdim, hchar, hinv, τ, _, Φ, φ, xc, fc, hφ, hsurj, hfc, hroots⟩ :=
    logConeDc_exists g hS hNg hg hpos G'' hG₁ hG₂ F hF
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hS.germ.prime_residueChar⟩
  have : CharP (ResidueField Dc) (ringChar (ResidueField D)) := hchar ▸ ringChar.charP _
  have hdim' : ringKrullDim Dc < (Ng : WithBot ℕ∞) := hNg ▸ hdim
  have h1 : ClassDD.inv Dc g = fc.inv g := ClassDD.inv_eq_inv hDc g hg hdim' hφ hsurj hfc
  have h2 : ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map Φ.toRingHom).inv g =
      fc.inv g := by
    refine logParts_np_inv_eq_of_roots g _ _ fun i θ => ?_
    rw [hroots i θ]
    simp only [MonicSystem.map_f, Polynomial.map_map]
  calc logSystemInv g (F.map MvPolynomial.coeToMvPowerSeries.ringHom)
      ≤ ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map Φ.toRingHom).inv g := by
        unfold logSystemInv
        exact iInf_le_of_le (ResidueField Dc) (iInf_le_of_le inferInstance
          (iInf_le_of_le τ (iInf_le_of_le inferInstance (iInf_le _ Φ))))
    _ = ClassDD.inv Dc g := h2.trans h1.symm
    _ ≤ logInv1 D e g := hinv

private theorem optimalParts_np2_ideal_smul_top (J : Ideal D) :
    (J • (⊤ : Submodule D D)) = J := by
  rw [smul_eq_mul, Ideal.mul_top]

private theorem optimalParts_np2_telescope {k : ℕ} (I : Ideal D) (z : ℕ → Fin k → D) (j : ℕ → ℕ)
    (hj : Monotone j) (hz : ∀ n i, z (n + 1) i - z n i ∈ I ^ j n) :
    ∀ n d i, z (n + d) i - z n i ∈ I ^ j n := by
  intro n d i
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hz (n + d) i
    have h2 : I ^ j (n + d) ≤ I ^ j n := Ideal.pow_le_pow_right (hj (Nat.le_add_right n d))
    have h3 : z (n + (d + 1)) i - z n i =
        (z (n + d + 1) i - z (n + d) i) + (z (n + d) i - z n i) := by
      rw [← add_assoc]; ring
    rw [h3]
    exact Ideal.add_mem _ (h2 h1) ih

theorem logParts_limit (hD : IsLogGerm D e p₀ N₀) {k : ℕ} (z : ℕ → Fin k → D) (j : ℕ → ℕ)
    (hj : Monotone j) (hjt : Filter.Tendsto j Filter.atTop Filter.atTop)
    (hz : ∀ n i, z (n + 1) i - z n i ∈ Ideal.span (Set.range e) ^ j n) :
    ∃ z' : Fin k → D, ∀ n i, z' i - z n i ∈ Ideal.span (Set.range e) ^ j n := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  set I : Ideal D := Ideal.span (Set.range e) with hIdef
  have hIm : I ≤ maximalIdeal D :=
    Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hD.mem_maximalIdeal l)
  have htel := optimalParts_np2_telescope I z j hj hz
  have htel' : ∀ n n' i, n ≤ n' → z n' i - z n i ∈ I ^ j n := by
    intro n n' i h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact htel n d i
  have hsel : ∀ r, ∃ n, r ≤ j n := fun r => (Filter.tendsto_atTop.1 hjt r).exists
  choose ν hν using hsel
  let μ : ℕ → ℕ := fun r => r + (Finset.range (r + 1)).sup ν
  have hμmono : Monotone μ := by
    intro r r' h
    refine Nat.add_le_add h (Finset.sup_mono ?_)
    intro l hl
    simp only [Finset.mem_range] at hl ⊢
    omega
  have hμge : ∀ r, r ≤ μ r := fun r => Nat.le_add_right _ _
  have hμj : ∀ r, r ≤ j (μ r) := by
    intro r
    refine (hν r).trans (hj ?_)
    have : ν r ≤ (Finset.range (r + 1)).sup ν :=
      Finset.le_sup (f := ν) (Finset.mem_range.2 (Nat.lt_succ_self r))
    exact this.trans (Nat.le_add_left _ _)
  have hI_pow : ∀ r, I ^ j (μ r) ≤ maximalIdeal D ^ r :=
    fun r => (Ideal.pow_le_pow_right (hμj r)).trans (Ideal.pow_right_mono hIm r)
  have hlim : ∀ i, ∃ L : D, ∀ r, z (μ r) i - L ∈ maximalIdeal D ^ r := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal D) (M := D) inferInstance
      (f := fun r => z (μ r) i) (by
        intro r r' h
        rw [SModEq.sub_mem, optimalParts_np2_ideal_smul_top]
        have h1 := htel' (μ r) (μ r') i (hμmono h)
        have h2 := hI_pow r h1
        have h3 : z (μ r) i - z (μ r') i = -(z (μ r') i - z (μ r) i) := by ring
        rw [h3]
        exact (Ideal.neg_mem_iff _).2 h2)
    refine ⟨L, fun r => ?_⟩
    have := hL r
    rwa [SModEq.sub_mem, optimalParts_np2_ideal_smul_top] at this
  choose z' hz' using hlim
  refine ⟨z', fun n i => ?_⟩
  rw [← LargeCharacteristic.krull_iInf_sup_pow (I ^ j n)]
  refine (Submodule.mem_iInf _).2 fun Nn => ?_
  set r := max Nn n with hr
  have h1 : z' i - z (μ r) i ∈ maximalIdeal D ^ Nn := by
    have := hz' i r
    have h4 : z' i - z (μ r) i = -(z (μ r) i - z' i) := by ring
    rw [h4]
    exact Ideal.pow_le_pow_right (le_max_left Nn n) ((Ideal.neg_mem_iff _).2 this)
  have h2 : z (μ r) i - z n i ∈ I ^ j n :=
    htel' n (μ r) i ((le_max_right Nn n).trans (hμge r))
  have h5 : z' i - z n i = (z (μ r) i - z n i) + (z' i - z (μ r) i) := by ring
  rw [h5]
  exact Submodule.add_mem_sup h2 h1

section Filt

variable {D : Type u} [CommRing D] {s m a : ℕ} {e : Fin s → D}

private def optimalParts_np2_mono (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
    (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) : D :=
  (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j

private def optimalParts_np2_wt (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) : ℝ :=
  ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε j

private theorem optimalParts_np2_ff_anti (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {r r' : ℝ} (h : r ≤ r') :
    logFiltration (e := e) x Y w ε r' ≤ logFiltration (e := e) x Y w ε r := by
  refine Ideal.span_mono ?_
  rintro g ⟨α, β, γ, hw, rfl⟩
  exact ⟨α, β, γ, h.trans hw, rfl⟩

private theorem optimalParts_np2_mono_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {r : ℝ} (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ)
    (h : r ≤ optimalParts_np2_wt w ε α β γ) :
    optimalParts_np2_mono x Y e α β γ ∈ logFiltration (e := e) x Y w ε r :=
  Ideal.subset_span ⟨α, β, γ, h, rfl⟩

private theorem optimalParts_np2_mono_mul (x : Fin m → D) (Y : Fin a → D)
    (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) (α' : Fin m → ℕ) (β' : Fin a → ℕ)
    (γ' : Fin s → ℕ) :
    optimalParts_np2_mono x Y e α β γ * optimalParts_np2_mono x Y e α' β' γ' =
      optimalParts_np2_mono x Y e (α + α') (β + β') (γ + γ') := by
  simp only [optimalParts_np2_mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

private theorem optimalParts_np2_wt_add (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) (α' : Fin m → ℕ) (β' : Fin a → ℕ)
    (γ' : Fin s → ℕ) :
    optimalParts_np2_wt w ε (α + α') (β + β') (γ + γ') =
      optimalParts_np2_wt w ε α β γ + optimalParts_np2_wt w ε α' β' γ' := by
  simp only [optimalParts_np2_wt, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem optimalParts_np2_ff_mul (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (r r' : ℝ) :
    logFiltration (e := e) x Y w ε r * logFiltration (e := e) x Y w ε r' ≤
      logFiltration (e := e) x Y w ε (r + r') := by
  unfold logFiltration
  rw [Ideal.span_mul_span']
  refine Ideal.span_le.2 ?_
  rintro _ ⟨g, ⟨α, β, γ, hw, rfl⟩, g', ⟨α', β', γ', hw', rfl⟩, rfl⟩
  have := optimalParts_np2_mono_mem (e := e) x Y w ε (r := r + r') (α + α') (β + β') (γ + γ')
    (by rw [optimalParts_np2_wt_add]; exact add_le_add hw hw')
  rw [← optimalParts_np2_mono_mul] at this
  exact this

private theorem optimalParts_np2_ff_mul_mem {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    {ε : Fin s → ℝ} {r r' t : ℝ} (ht : t ≤ r + r') {p q : D}
    (hp : p ∈ logFiltration (e := e) x Y w ε r) (hq : q ∈ logFiltration (e := e) x Y w ε r') :
    p * q ∈ logFiltration (e := e) x Y w ε t :=
  optimalParts_np2_ff_anti x Y w ε ht
    (optimalParts_np2_ff_mul x Y w ε r r' (Ideal.mul_mem_mul hp hq))

private def optimalParts_np2_Q (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ)
    (δ c : ℝ) (p p' : D) : Prop :=
  p ∈ logFiltration (e := e) x Y w ε c ∧ p' ∈ logFiltration (e := e) x Y w ε c ∧
    p' - p ∈ logFiltration (e := e) x Y w ε (c + δ)

private theorem optimalParts_np2_Q_mul {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    {ε : Fin s → ℝ} {δ c c' : ℝ} {p p' q q' : D}
    (h : optimalParts_np2_Q (e := e) x Y w ε δ c p p')
    (h' : optimalParts_np2_Q (e := e) x Y w ε δ c' q q') :
    optimalParts_np2_Q (e := e) x Y w ε δ (c + c') (p * q) (p' * q') := by
  obtain ⟨hp, hp', hd⟩ := h
  obtain ⟨hq, hq', hd'⟩ := h'
  refine ⟨optimalParts_np2_ff_mul_mem le_rfl hp hq, optimalParts_np2_ff_mul_mem le_rfl hp' hq', ?_⟩
  have he : p' * q' - p * q = (p' - p) * q' + p * (q' - q) := by ring
  rw [he]
  exact add_mem (optimalParts_np2_ff_mul_mem (by linarith) hd hq')
    (optimalParts_np2_ff_mul_mem (by linarith) hp hd')

private theorem optimalParts_np2_Q_one (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (δ : ℝ) : optimalParts_np2_Q (e := e) x Y w ε δ 0 1 1 := by
  have h1 : (1 : D) ∈ logFiltration (e := e) x Y w ε 0 := by
    have := optimalParts_np2_mono_mem (e := e) x Y w ε (r := 0) 0 0 0
      (by simp [optimalParts_np2_wt])
    simpa [optimalParts_np2_mono] using this
  exact ⟨h1, h1, by simp⟩

private theorem optimalParts_np2_Q_pow {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    {ε : Fin s → ℝ} {δ c : ℝ} {p p' : D} (h : optimalParts_np2_Q (e := e) x Y w ε δ c p p')
    (n : ℕ) : optimalParts_np2_Q (e := e) x Y w ε δ (n * c) (p ^ n) (p' ^ n) := by
  induction n with
  | zero => simpa using optimalParts_np2_Q_one (e := e) x Y w ε δ
  | succ n ih =>
    have := optimalParts_np2_Q_mul ih h
    simpa [pow_succ, add_mul] using this

private theorem optimalParts_np2_Q_prod {x : Fin m → D} {Y : Fin a → D} {w : Fin a → ℚ}
    {ε : Fin s → ℝ} {δ : ℝ} {ι : Type*} (t : Finset ι) (c : ι → ℝ) (p p' : ι → D)
    (h : ∀ i, optimalParts_np2_Q (e := e) x Y w ε δ (c i) (p i) (p' i)) :
    optimalParts_np2_Q (e := e) x Y w ε δ (∑ i ∈ t, c i) (∏ i ∈ t, p i) (∏ i ∈ t, p' i) := by
  induction t using Finset.induction_on with
  | empty => simpa using optimalParts_np2_Q_one (e := e) x Y w ε δ
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact optimalParts_np2_Q_mul (h i) ih

private theorem optimalParts_np2_x_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (i : Fin m) : x i ∈ logFiltration (e := e) x Y w ε 1 := by
  have := optimalParts_np2_mono_mem (e := e) x Y w ε (r := 1) (Pi.single i 1) 0 0
    (by simp [optimalParts_np2_wt, Pi.single_apply])
  simpa [optimalParts_np2_mono, Pi.single_apply, pow_ite] using this

private theorem optimalParts_np2_Y_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (j : Fin a) : Y j ∈ logFiltration (e := e) x Y w ε (w j) := by
  have := optimalParts_np2_mono_mem (e := e) x Y w ε (r := w j) 0 (Pi.single j 1) 0
    (by simp [optimalParts_np2_wt, Pi.single_apply])
  simpa [optimalParts_np2_mono, Pi.single_apply, pow_ite] using this

private theorem optimalParts_np2_e_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (j : Fin s) : e j ∈ logFiltration (e := e) x Y w ε (ε j) := by
  have := optimalParts_np2_mono_mem (e := e) x Y w ε (r := ε j) 0 0 (Pi.single j 1)
    (by simp [optimalParts_np2_wt, Pi.single_apply])
  simpa [optimalParts_np2_mono, Pi.single_apply, pow_ite] using this

private theorem optimalParts_np2_mono_sub (x x' : Fin m → D) (Y Y' : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w ε (1 + δ))
    (hY : ∀ j, Y' j - Y j ∈ logFiltration (e := e) x Y w ε (w j + δ))
    (α : Fin m → ℕ) (β : Fin a → ℕ) (γ : Fin s → ℕ) :
    optimalParts_np2_mono x' Y' e α β γ - optimalParts_np2_mono x Y e α β γ ∈
      logFiltration (e := e) x Y w ε (optimalParts_np2_wt w ε α β γ + δ) := by
  have qx : ∀ i, optimalParts_np2_Q (e := e) x Y w ε δ 1 (x i) (x' i) := by
    intro i
    refine ⟨optimalParts_np2_x_mem x Y w ε i, ?_, hx i⟩
    have h1 : x' i = x i + (x' i - x i) := by ring
    rw [h1]
    exact add_mem (optimalParts_np2_x_mem x Y w ε i)
      (optimalParts_np2_ff_anti x Y w ε (by linarith) (hx i))
  have qY : ∀ j, optimalParts_np2_Q (e := e) x Y w ε δ (w j) (Y j) (Y' j) := by
    intro j
    refine ⟨optimalParts_np2_Y_mem x Y w ε j, ?_, hY j⟩
    have h1 : Y' j = Y j + (Y' j - Y j) := by ring
    rw [h1]
    exact add_mem (optimalParts_np2_Y_mem x Y w ε j)
      (optimalParts_np2_ff_anti x Y w ε (by linarith) (hY j))
  have qe : ∀ j, optimalParts_np2_Q (e := e) x Y w ε δ (ε j) (e j) (e j) :=
    fun j => ⟨optimalParts_np2_e_mem x Y w ε j, optimalParts_np2_e_mem x Y w ε j, by simp⟩
  have q1 := optimalParts_np2_Q_prod Finset.univ _ _ _
    (fun i => optimalParts_np2_Q_pow (qx i) (α i))
  have q2 := optimalParts_np2_Q_prod Finset.univ _ _ _
    (fun j => optimalParts_np2_Q_pow (qY j) (β j))
  have q3 := optimalParts_np2_Q_prod Finset.univ _ _ _
    (fun j => optimalParts_np2_Q_pow (qe j) (γ j))
  have q := optimalParts_np2_Q_mul (optimalParts_np2_Q_mul q1 q2) q3
  refine optimalParts_np2_ff_anti x Y w ε (le_of_eq ?_) q.2.2
  simp only [optimalParts_np2_wt, mul_one]

private theorem optimalParts_np2_ff_le_sup (x x' : Fin m → D) (Y Y' : Fin a → D)
    (w : Fin a → ℚ) (ε : Fin s → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w ε (1 + δ))
    (hY : ∀ j, Y' j - Y j ∈ logFiltration (e := e) x Y w ε (w j + δ)) (r : ℝ) :
    logFiltration (e := e) x Y w ε r ≤
      logFiltration (e := e) x' Y' w ε r ⊔ logFiltration (e := e) x Y w ε (r + δ) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨α, β, γ, hw, rfl⟩
  have h1 := optimalParts_np2_mono_sub x x' Y Y' w ε hδ hx hY α β γ
  have h2 : optimalParts_np2_mono x' Y' e α β γ ∈ logFiltration (e := e) x' Y' w ε r :=
    optimalParts_np2_mono_mem x' Y' w ε α β γ hw
  have h3 : (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j =
      optimalParts_np2_mono x' Y' e α β γ -
        (optimalParts_np2_mono x' Y' e α β γ - optimalParts_np2_mono x Y e α β γ) := by
    simp [optimalParts_np2_mono]
  rw [SetLike.mem_coe, h3]
  exact sub_mem (Ideal.mem_sup_left h2)
    (Ideal.mem_sup_right (optimalParts_np2_ff_anti x Y w ε
      (by simp only [optimalParts_np2_wt]; linarith) h1))

private theorem optimalParts_np2_ff_le_sup_n (x x' : Fin m → D) (Y Y' : Fin a → D)
    (w : Fin a → ℚ) (ε : Fin s → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w ε (1 + δ))
    (hY : ∀ j, Y' j - Y j ∈ logFiltration (e := e) x Y w ε (w j + δ)) (r : ℝ) (n : ℕ) :
    logFiltration (e := e) x Y w ε r ≤
      logFiltration (e := e) x' Y' w ε r ⊔ logFiltration (e := e) x Y w ε (r + n * δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    refine (optimalParts_np2_ff_le_sup x x' Y Y' w ε hδ hx hY (r + n * δ)).trans
      (sup_le_sup (optimalParts_np2_ff_anti x' Y' w ε
        (by have : (0 : ℝ) ≤ n * δ := by positivity
            linarith)) (le_of_eq ?_))
    push_cast
    ring_nf

private theorem optimalParts_np2_ff_le_pow (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε : Fin s → ℝ) (I : Ideal D) (hxI : ∀ i, x i ∈ I) (hYI : ∀ j, Y j ∈ I) (heI : ∀ j, e j ∈ I)
    (hw : ∀ j, 0 ≤ (w j : ℝ)) (hε : ∀ j, 0 ≤ ε j) (M : ℕ) :
    logFiltration (e := e) x Y w ε ((1 + ∑ j, (w j : ℝ) + ∑ j, ε j) * M) ≤ I ^ M := by
  set C : ℝ := 1 + ∑ j, (w j : ℝ) + ∑ j, ε j with hC
  have hw0 : 0 ≤ ∑ j, (w j : ℝ) := Finset.sum_nonneg fun j _ => hw j
  have hε0 : 0 ≤ ∑ j, ε j := Finset.sum_nonneg fun j _ => hε j
  have hCpos : 0 < C := by linarith
  have hwC : ∀ j, (w j : ℝ) ≤ C := fun j => by
    have := Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
    linarith
  have hεC : ∀ j, ε j ≤ C := fun j => by
    have := Finset.single_le_sum (fun k _ => hε k) (Finset.mem_univ j)
    linarith
  refine Ideal.span_le.2 ?_
  rintro _ ⟨α, β, γ, hwt, rfl⟩
  set dg : ℕ := ∑ i, α i + ∑ j, β j + ∑ j, γ j with hdg
  have hmem : (∏ i, x i ^ α i) * (∏ j, Y j ^ β j) * ∏ j, e j ^ γ j ∈ I ^ dg := by
    have h1 : ∏ i, x i ^ α i ∈ I ^ (∑ i, α i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hxI i) _
    have h2 : ∏ j, Y j ^ β j ∈ I ^ (∑ j, β j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hYI j) _
    have h3 : ∏ j, e j ^ γ j ∈ I ^ (∑ j, γ j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (heI j) _
    rw [hdg, pow_add, pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul h1 h2) h3
  have hle : ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) + ∑ j, (γ j : ℝ) * ε j ≤ C * dg := by
    have e1 : ∑ i, (α i : ℝ) ≤ C * ∑ i, (α i : ℝ) := by
      have : 0 ≤ ∑ i, (α i : ℝ) := Finset.sum_nonneg fun i _ => by positivity
      nlinarith
    have e2 : ∑ j, (β j : ℝ) * (w j : ℝ) ≤ C * ∑ j, (β j : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        have := hwC j
        have : (0 : ℝ) ≤ β j := by positivity
        nlinarith
    have e3 : ∑ j, (γ j : ℝ) * ε j ≤ C * ∑ j, (γ j : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        have := hεC j
        have : (0 : ℝ) ≤ γ j := by positivity
        nlinarith
    have : (dg : ℝ) = ∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) + ∑ j, (γ j : ℝ) := by
      simp [hdg]
    rw [this]
    linarith
  have hM : M ≤ dg := by
    have : C * M ≤ C * dg := hwt.trans hle
    exact_mod_cast le_of_mul_le_mul_left this hCpos
  exact Ideal.pow_le_pow_right hM hmem

private theorem optimalParts_np2_ff_le [IsNoetherianRing D] [IsLocalRing D] (x x' : Fin m → D)
    (Y Y' : Fin a → D) (w : Fin a → ℚ) (ε : Fin s → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hxm : ∀ i, x i ∈ maximalIdeal D) (hYm : ∀ j, Y j ∈ maximalIdeal D)
    (hem : ∀ j, e j ∈ maximalIdeal D) (hw : ∀ j, 0 ≤ (w j : ℝ)) (hε : ∀ j, 0 ≤ ε j)
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w ε (1 + δ))
    (hY : ∀ j, Y' j - Y j ∈ logFiltration (e := e) x Y w ε (w j + δ)) (r : ℝ) :
    logFiltration (e := e) x Y w ε r ≤ logFiltration (e := e) x' Y' w ε r := by
  rw [← LargeCharacteristic.krull_iInf_sup_pow (logFiltration (e := e) x' Y' w ε r)]
  refine le_iInf fun M => ?_
  set C : ℝ := 1 + ∑ j, (w j : ℝ) + ∑ j, ε j
  obtain ⟨n, hn⟩ := exists_nat_ge ((C * M - r) / δ)
  have hn' : C * M ≤ r + n * δ := by
    rw [div_le_iff₀ hδ] at hn
    linarith
  refine (optimalParts_np2_ff_le_sup_n x x' Y Y' w ε hδ.le hx hY r n).trans
    (sup_le_sup le_rfl ?_)
  exact (optimalParts_np2_ff_anti x Y w ε hn').trans
    (optimalParts_np2_ff_le_pow x Y w ε _ hxm hYm hem hw hε M)

private theorem optimalParts_np2_tau_mul (k n : ℕ) (h : D) :
    Laurent.tau (0 : Fin 1) ^ n * Laurent.monomial (fun _ => -((k + n : ℕ) : ℤ)) h =
      Laurent.monomial (fun _ => -(k : ℤ)) h := by
  simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  funext i
  fin_cases i
  simp

private theorem optimalParts_np2_monomial_mul (k k' : ℕ) (h h' : D) :
    Laurent.monomial (fun _ => -(k : ℤ)) h * Laurent.monomial (fun _ => -(k' : ℤ)) h' =
      Laurent.monomial (fun _ : Fin 1 => -((k + k' : ℕ) : ℤ)) (h * h') := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single]
  congr 1
  funext i
  simp
  ring

private def optimalParts_np2_P (x : Fin m → D) (Y : Fin a → D) (N : ℕ) (nY : Fin a → ℕ)
    (nE : Fin s → ℕ) (c : ℕ) (h : D) : Prop :=
  ∀ k ≤ c, Laurent.monomial (fun _ => -(k : ℤ)) h ∈ logVertexAlgebra x Y e N nY nE

private theorem optimalParts_np2_P_of_top {x : Fin m → D} {Y : Fin a → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} {c : ℕ} {h : D}
    (hc : Laurent.monomial (fun _ => -(c : ℤ)) h ∈ logVertexAlgebra x Y e N nY nE) :
    optimalParts_np2_P (e := e) x Y N nY nE c h := by
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← optimalParts_np2_tau_mul k n h]
  refine mul_mem (pow_mem ?_ _) hc
  exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))

private theorem optimalParts_np2_P_mul {x : Fin m → D} {Y : Fin a → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} {c c' : ℕ} {h h' : D}
    (hh : optimalParts_np2_P (e := e) x Y N nY nE c h)
    (hh' : optimalParts_np2_P (e := e) x Y N nY nE c' h') :
    optimalParts_np2_P (e := e) x Y N nY nE (c + c') (h * h') := by
  intro k hk
  have h1 : min k c ≤ c := min_le_right _ _
  have h2 : k - min k c ≤ c' := by omega
  have h3 : k = min k c + (k - min k c) := by omega
  rw [h3, ← optimalParts_np2_monomial_mul]
  exact mul_mem (hh _ h1) (hh' _ h2)

private theorem optimalParts_np2_P_one (x : Fin m → D) (Y : Fin a → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) : optimalParts_np2_P (e := e) x Y N nY nE 0 1 := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have : Laurent.monomial (fun _ : Fin 1 => -((0 : ℕ) : ℤ)) (1 : D) = 1 := by
    simp only [Nat.cast_zero, neg_zero, Laurent.monomial]
    rfl
  rw [this]
  exact one_mem _

private theorem optimalParts_np2_P_pow {x : Fin m → D} {Y : Fin a → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} {c : ℕ} {h : D}
    (hh : optimalParts_np2_P (e := e) x Y N nY nE c h) (n : ℕ) :
    optimalParts_np2_P (e := e) x Y N nY nE (n * c) (h ^ n) := by
  induction n with
  | zero => simpa using optimalParts_np2_P_one (e := e) x Y N nY nE
  | succ n ih =>
    have := optimalParts_np2_P_mul ih hh
    simpa [pow_succ, add_mul] using this

private theorem optimalParts_np2_P_prod {x : Fin m → D} {Y : Fin a → D} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} {ι : Type*} (t : Finset ι) (c : ι → ℕ) (h : ι → D)
    (hh : ∀ i, optimalParts_np2_P (e := e) x Y N nY nE (c i) (h i)) :
    optimalParts_np2_P (e := e) x Y N nY nE (∑ i ∈ t, c i) (∏ i ∈ t, h i) := by
  induction t using Finset.induction_on with
  | empty => simpa using optimalParts_np2_P_one (e := e) x Y N nY nE
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact optimalParts_np2_P_mul (hh i) ih

private theorem optimalParts_np2_vertex_mem (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    {N : ℕ} (hN : 0 < N) (nY : Fin a → ℕ) (nE : Fin s → ℕ)
    (hw : ∀ j, w j = (nY j : ℚ) / N) {r : ℝ} {h : D}
    (hh : h ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r) {k : ℕ}
    (hk : (k : ℝ) ≤ N * r) :
    Laurent.monomial (fun _ => -(k : ℤ)) h ∈ logVertexAlgebra x Y e N nY nE := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  induction hh using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨α, β, γ, hwt, rfl⟩ := hg
    have px : ∀ i, optimalParts_np2_P (e := e) x Y N nY nE N (x i) := fun i =>
      optimalParts_np2_P_of_top (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    have pY : ∀ j, optimalParts_np2_P (e := e) x Y N nY nE (nY j) (Y j) := fun j =>
      optimalParts_np2_P_of_top (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩)))
    have pe : ∀ j, optimalParts_np2_P (e := e) x Y N nY nE (nE j) (e j) := fun j =>
      optimalParts_np2_P_of_top (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
    have p := optimalParts_np2_P_mul (optimalParts_np2_P_mul
      (optimalParts_np2_P_prod Finset.univ _ _ fun i => optimalParts_np2_P_pow (px i) (α i))
      (optimalParts_np2_P_prod Finset.univ _ _ fun j => optimalParts_np2_P_pow (pY j) (β j)))
      (optimalParts_np2_P_prod Finset.univ _ _ fun j => optimalParts_np2_P_pow (pe j) (γ j))
    refine p k ?_
    have hW : (N : ℝ) * (∑ i, (α i : ℝ) + ∑ j, (β j : ℝ) * (w j : ℝ) +
        ∑ j, (γ j : ℝ) * ((nE j : ℝ) / N)) =
        ((∑ i, α i * N + ∑ j, β j * nY j + ∑ j, γ j * nE j : ℕ) : ℝ) := by
      simp only [hw]
      push_cast
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun j _ => by field_simp
      · exact Finset.sum_congr rfl fun j _ => by field_simp
    have : (k : ℝ) ≤ ((∑ i, α i * N + ∑ j, β j * nY j + ∑ j, γ j * nE j : ℕ) : ℝ) := by
      rw [← hW]
      exact hk.trans (mul_le_mul_of_nonneg_left hwt (Nat.cast_nonneg N))
    exact_mod_cast this
  | zero =>
    simp only [Laurent.monomial, AddMonoidAlgebra.single_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [show Laurent.monomial (fun _ : Fin 1 => -(k : ℤ)) (y + z) =
      Laurent.monomial (fun _ => -(k : ℤ)) y + Laurent.monomial (fun _ => -(k : ℤ)) z from
      AddMonoidAlgebra.single_add _ _ _]
    exact add_mem hy hz
  | smul d y _ hy =>
    have : Laurent.monomial (fun _ : Fin 1 => -(k : ℤ)) (d • y) =
        d • Laurent.monomial (fun _ => -(k : ℤ)) y := by
      simp only [Laurent.monomial]
      exact (AddMonoidAlgebra.smul_single d _ y).symm
    rw [this]
    exact Subalgebra.smul_mem _ hy d

end Filt

section Transport

open scoped TensorProduct

private def optimalParts_np2_tensorHom {R R' E E' K K' : Type*} [CommRing R] [CommRing R']
    [CommRing E] [CommRing E'] [Algebra R E] [Algebra R' E'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K']
    (β : R' ≃+* R) (γ : E' ≃+* E) (hc : ∀ r, γ (algebraMap R' E' r) = algebraMap R E (β r))
    (ι : K' ≃+* K) (hι : ∀ r, ι (algebraMap R' K' r) = algebraMap R K (β r)) :
    K' ⊗[R'] E' →+* K ⊗[R] E :=
  letI : Algebra R' (K ⊗[R] E) := ((algebraMap R (K ⊗[R] E)).comp β.toRingHom).toAlgebra
  (Algebra.TensorProduct.lift
    ({ toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp ι.toRingHom
       commutes' := fun r => by
         simp [RingHom.algebraMap_toAlgebra, hι, Algebra.TensorProduct.algebraMap_apply] } :
      K' →ₐ[R'] K ⊗[R] E)
    ({ toRingHom := (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := E)).toRingHom.comp
         γ.toRingHom
       commutes' := fun r => by
         simp [RingHom.algebraMap_toAlgebra, hc, Algebra.TensorProduct.algebraMap_apply] } :
      E' →ₐ[R'] K ⊗[R] E)
    (fun _ _ => Commute.all _ _)).toRingHom

private theorem optimalParts_np2_tensorHom_tmul {R R' E E' K K' : Type*} [CommRing R] [CommRing R']
    [CommRing E] [CommRing E'] [Algebra R E] [Algebra R' E'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K']
    (β : R' ≃+* R) (γ : E' ≃+* E) (hc : ∀ r, γ (algebraMap R' E' r) = algebraMap R E (β r))
    (ι : K' ≃+* K) (hι : ∀ r, ι (algebraMap R' K' r) = algebraMap R K (β r)) (a : K') (b : E') :
    optimalParts_np2_tensorHom β γ hc ι hι (a ⊗ₜ b) = ι a ⊗ₜ γ b := by
  unfold optimalParts_np2_tensorHom
  let _ : Algebra R' (K ⊗[R] E) := ((algebraMap R (K ⊗[R] E)).comp β.toRingHom).toAlgebra
  erw [Algebra.TensorProduct.lift_tmul]
  change (ι a ⊗ₜ[R] (1 : E)) * ((1 : K) ⊗ₜ[R] γ b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private def optimalParts_np2_tensorEquiv {R R' E E' K K' : Type*} [CommRing R] [CommRing R']
    [CommRing E] [CommRing E'] [Algebra R E] [Algebra R' E'] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R' K']
    (β : R' ≃+* R) (γ : E' ≃+* E) (hc : ∀ r, γ (algebraMap R' E' r) = algebraMap R E (β r))
    (ι : K' ≃+* K) (hι : ∀ r, ι (algebraMap R' K' r) = algebraMap R K (β r)) :
    K' ⊗[R'] E' ≃+* K ⊗[R] E :=
  have hc' : ∀ s, γ.symm (algebraMap R E s) = algebraMap R' E' (β.symm s) := fun s => by
    rw [RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply]
  have hι' : ∀ s, ι.symm (algebraMap R K s) = algebraMap R' K' (β.symm s) := fun s => by
    rw [RingEquiv.symm_apply_eq, hι, RingEquiv.apply_symm_apply]
  RingEquiv.ofRingHom (optimalParts_np2_tensorHom β γ hc ι hι)
    (optimalParts_np2_tensorHom β.symm γ.symm hc' ι.symm hι')
    (by
      refine RingHom.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [RingHom.comp_apply, optimalParts_np2_tensorHom_tmul,
          optimalParts_np2_tensorHom_tmul]
        simp
      | add x y hx hy =>
        rw [RingHom.comp_apply] at hx hy ⊢
        rw [map_add, map_add, hx, hy, map_add])
    (by
      refine RingHom.ext fun x => ?_
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [RingHom.comp_apply, optimalParts_np2_tensorHom_tmul,
          optimalParts_np2_tensorHom_tmul]
        simp
      | add x y hx hy =>
        rw [RingHom.comp_apply] at hx hy ⊢
        rw [map_add, map_add, hx, hy, map_add])

private theorem optimalParts_np2_tensorEquiv_tmul {R R' E E' K K' : Type*} [CommRing R]
    [CommRing R'] [CommRing E] [CommRing E'] [Algebra R E] [Algebra R' E'] [CommRing K]
    [CommRing K'] [Algebra R K] [Algebra R' K']
    (β : R' ≃+* R) (γ : E' ≃+* E) (hc : ∀ r, γ (algebraMap R' E' r) = algebraMap R E (β r))
    (ι : K' ≃+* K) (hι : ∀ r, ι (algebraMap R' K' r) = algebraMap R K (β r)) (a : K') (b : E') :
    optimalParts_np2_tensorEquiv β γ hc ι hι (a ⊗ₜ b) = ι a ⊗ₜ γ b := by
  show optimalParts_np2_tensorHom β γ hc ι hι (a ⊗ₜ b) = _
  exact optimalParts_np2_tensorHom_tmul β γ hc ι hι a b

section Domain

variable {R R' E E' : Type*} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
  [CommRing E] [CommRing E'] [Algebra R E] [Algebra R' E']

private theorem optimalParts_np2_finite_iff (β : R' ≃+* R) (γ : E' ≃+* E)
    (hc : ∀ r, γ (algebraMap R' E' r) = algebraMap R E (β r)) :
    Module.Finite R' E' ↔ Module.Finite R E := by
  constructor
  · intro _
    exact Module.Finite.of_equiv_equiv β γ (RingHom.ext fun r => (hc r).symm)
  · intro _
    refine Module.Finite.of_equiv_equiv β.symm γ.symm (RingHom.ext fun s => ?_)
    change algebraMap R' E' (β.symm s) = γ.symm (algebraMap R E s)
    rw [eq_comm, RingEquiv.symm_apply_eq, hc, RingEquiv.apply_symm_apply]

private theorem optimalParts_np2_rank_eq (β : R' ≃+* R) (γ : E' ≃+* E)
    (hc : ∀ r, γ (algebraMap R' E' r) = algebraMap R E (β r)) :
    genericRank R' E' = genericRank R E := by
  have hι : ∀ r, (IsFractionRing.ringEquivOfRingEquiv β : FractionRing R' ≃+* FractionRing R)
      (algebraMap R' (FractionRing R') r) = algebraMap R (FractionRing R) (β r) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap β
  unfold genericRank
  refine Algebra.finrank_eq_of_equiv_equiv (IsFractionRing.ringEquivOfRingEquiv β)
    (optimalParts_np2_tensorEquiv β γ hc _ hι) (RingHom.ext fun c => ?_)
  change algebraMap (FractionRing R) _ _ = optimalParts_np2_tensorEquiv β γ hc _ hι
    (algebraMap (FractionRing R') _ c)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    optimalParts_np2_tensorEquiv_tmul]
  simp

private theorem optimalParts_np2_charpoly (β : R' ≃+* R) (γ : E' ≃+* E)
    (hc : ∀ r, γ (algebraMap R' E' r) = algebraMap R E (β r)) [Module.Finite R' E']
    [Module.Finite R E] (z : E') :
    (genericCharpoly R' E' z).map
        (IsFractionRing.ringEquivOfRingEquiv β : FractionRing R' ≃+* FractionRing R).toRingHom =
      genericCharpoly R E (γ z) := by
  set ι : FractionRing R' ≃+* FractionRing R := IsFractionRing.ringEquivOfRingEquiv β with hιdef
  have hι : ∀ r, ι (algebraMap R' (FractionRing R') r) = algebraMap R (FractionRing R) (β r) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap β
  set j := optimalParts_np2_tensorEquiv β γ hc ι hι with hjdef
  have hj : ∀ a b, j (a ⊗ₜ b) = ι a ⊗ₜ γ b := optimalParts_np2_tensorEquiv_tmul β γ hc ι hι
  have hjalg : ∀ c, j.symm (algebraMap (FractionRing R) (FractionRing R ⊗[R] E) c) =
      algebraMap (FractionRing R') (FractionRing R' ⊗[R'] E') (ι.symm c) := by
    intro c
    rw [RingEquiv.symm_apply_eq, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply, hj]
    simp
  let b := Module.Free.chooseBasis (FractionRing R') (FractionRing R' ⊗[R'] E')
  let reprW : (FractionRing R ⊗[R] E) ≃ₗ[FractionRing R]
      (Module.Free.ChooseBasisIndex (FractionRing R') (FractionRing R' ⊗[R'] E') →₀
        FractionRing R) :=
    { toFun := fun w => Finsupp.mapRange ι (map_zero ι) (b.repr (j.symm w))
      invFun := fun v => j (b.repr.symm (Finsupp.mapRange ι.symm (map_zero ι.symm) v))
      map_add' := fun w w' => by
        rw [map_add, map_add]
        exact Finsupp.mapRange_add (map_add ι) _ _
      map_smul' := fun c w => by
        ext k
        rw [Algebra.smul_def, map_mul, hjalg, ← Algebra.smul_def, map_smul]
        simp
      left_inv := fun w => by
        have h1 : Finsupp.mapRange ι.symm (map_zero ι.symm)
            (Finsupp.mapRange ι (map_zero ι) (b.repr (j.symm w))) = b.repr (j.symm w) := by
          ext k
          simp
        show j (b.repr.symm (Finsupp.mapRange ι.symm (map_zero ι.symm)
          (Finsupp.mapRange ι (map_zero ι) (b.repr (j.symm w))))) = w
        rw [h1, LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
      right_inv := fun v => by
        ext k
        simp }
  let b₃ := Module.Basis.ofRepr reprW
  have hb₃ : ∀ l, b₃ l = j (b l) := by
    intro l
    simp [b₃, reprW, Module.Basis.coe_ofRepr]
  have hrepr : ∀ v k, b₃.repr (j v) k = ι (b.repr v k) := by
    intro v k
    simp [b₃, reprW]
  unfold genericCharpoly
  rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix _ b₃,
    ← Matrix.charpoly_map]
  congr 1
  ext k l
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb₃]
  have hmul : Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E) (1 ⊗ₜ γ z) (j (b l)) =
      j (Algebra.lmul (FractionRing R') (FractionRing R' ⊗[R'] E') (1 ⊗ₜ z) (b l)) := by
    show (1 ⊗ₜ γ z) * j (b l) = j ((1 ⊗ₜ z) * b l)
    rw [map_mul, hj, map_one]
  rw [hmul, hrepr]
  rfl

end Domain

end Transport

section ConeCongr

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} {g : Gauge Ng} {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} {x' : Fin m → D} {Y' : Fin a → D}

private theorem optimalParts_np2_wN (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (j : Fin a) : (N : ℝ) * (w j : ℝ) = nY j := by
  have hN : (N : ℝ) ≠ 0 := by have := hS.N_pos; positivity
  rw [hS.w_eq j]
  push_cast
  field_simp

private theorem optimalParts_np2_x'_mem
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (1 + 1 / N))
    (i : Fin m) : x' i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) 1 := by
  have hN : (0 : ℝ) ≤ 1 / N := by positivity
  have h1 : x' i = x i + (x' i - x i) := by ring
  rw [h1]
  exact add_mem (optimalParts_np2_x_mem x Y w _ i)
    (optimalParts_np2_ff_anti x Y w _ (by linarith) (hx i))

private theorem optimalParts_np2_Y'_mem
    (hY : ∀ j, Y' j - Y j ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((w j : ℝ) + 1 / N))
    (j : Fin a) : Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w j) := by
  have hN : (0 : ℝ) ≤ 1 / N := by positivity
  have h1 : Y' j = Y j + (Y' j - Y j) := by ring
  rw [h1]
  exact add_mem (optimalParts_np2_Y_mem x Y w _ j)
    (optimalParts_np2_ff_anti x Y w _ (by linarith) (hY j))

private theorem optimalParts_np2_vertex_eq
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (1 + 1 / N))
    (hY : ∀ j, Y' j - Y j ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((w j : ℝ) + 1 / N)) :
    logVertexAlgebra x' Y' e N nY nE = logVertexAlgebra x Y e N nY nE := by
  have hN : 0 < N := hS.N_pos
  have hD := hS.germ
  have := hD.isNoetherianRing
  have hspan := hS.lift.1
  have hxm : ∀ i, x i ∈ maximalIdeal D := fun i =>
    hspan ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hYm : ∀ j, Y j ∈ maximalIdeal D := fun j =>
    hspan ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hwn : ∀ j, 0 ≤ (w j : ℝ) := fun j => by
    rw [hS.w_eq j]
    positivity
  have hεn : ∀ j, 0 ≤ (fun j => (nE j : ℝ) / N) j := fun j => by positivity
  have hFF := optimalParts_np2_ff_le x x' Y Y' w _ (δ := 1 / N) (by positivity) hxm hYm
    hD.mem_maximalIdeal hwn hεn hx hY
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro z (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
    · exact optimalParts_np2_vertex_mem x Y w hN nY nE hS.w_eq
        (optimalParts_np2_x'_mem hx i) (k := N) (by simp)
    · exact optimalParts_np2_vertex_mem x Y w hN nY nE hS.w_eq
        (optimalParts_np2_Y'_mem hY j) (k := nY j) (by rw [optimalParts_np2_wN hS j])
    · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  · refine Algebra.adjoin_le ?_
    rintro z (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
    · exact optimalParts_np2_vertex_mem x' Y' w hN nY nE hS.w_eq
        (hFF 1 (optimalParts_np2_x_mem x Y w _ i)) (k := N) (by simp)
    · exact optimalParts_np2_vertex_mem x' Y' w hN nY nE hS.w_eq
        (hFF _ (optimalParts_np2_Y_mem x Y w _ j)) (k := nY j)
        (by rw [optimalParts_np2_wN hS j])
    · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

private theorem optimalParts_np2_class_x
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (1 + 1 / N))
    (i : Fin m)
    (hmem : Laurent.monomial (fun _ => -(N : ℤ)) (x' i) ∈ logVertexAlgebra x Y e N nY nE) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) ⟨_, hmem⟩ =
      Ideal.Quotient.mk _ (logVertexX x Y e N nY nE i) := by
  have hN : (N : ℝ) ≠ 0 := by have := hS.N_pos; positivity
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  have hm : Laurent.monomial (fun _ => -((N + 1 : ℕ) : ℤ)) (x' i - x i) ∈
      logVertexAlgebra x Y e N nY nE :=
    optimalParts_np2_vertex_mem x Y w hS.N_pos nY nE hS.w_eq (hx i)
      (by push_cast; rw [mul_add, mul_one, mul_one_div_cancel hN])
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  show Laurent.monomial (fun _ => -((N + 1 : ℕ) : ℤ)) (x' i - x i) * Laurent.tau 0 =
    Laurent.monomial (fun _ => -(N : ℤ)) (x' i) - Laurent.monomial (fun _ => -(N : ℤ)) (x i)
  rw [mul_comm, ← pow_one (Laurent.tau (0 : Fin 1)), optimalParts_np2_tau_mul]
  exact AddMonoidAlgebra.single_sub _ _ _

private theorem optimalParts_np2_class_Y
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (hY : ∀ j, Y' j - Y j ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((w j : ℝ) + 1 / N))
    (j : Fin a)
    (hmem : Laurent.monomial (fun _ => -(nY j : ℤ)) (Y' j) ∈ logVertexAlgebra x Y e N nY nE) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) ⟨_, hmem⟩ =
      Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j) := by
  have hN : (N : ℝ) ≠ 0 := by have := hS.N_pos; positivity
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  have hm : Laurent.monomial (fun _ => -((nY j + 1 : ℕ) : ℤ)) (Y' j - Y j) ∈
      logVertexAlgebra x Y e N nY nE :=
    optimalParts_np2_vertex_mem x Y w hS.N_pos nY nE hS.w_eq (hY j)
      (by push_cast; rw [mul_add, optimalParts_np2_wN hS j, mul_one_div_cancel hN])
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  show Laurent.monomial (fun _ => -((nY j + 1 : ℕ) : ℤ)) (Y' j - Y j) * Laurent.tau 0 =
    Laurent.monomial (fun _ => -(nY j : ℤ)) (Y' j) - Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j)
  rw [mul_comm, ← pow_one (Laurent.tau (0 : Fin 1)), optimalParts_np2_tau_mul]
  exact AddMonoidAlgebra.single_sub _ _ _

private theorem optimalParts_np2_inv_map {Ng : ℕ} (g : Gauge Ng) {A A' : Type u} [CommRing A]
    [CommRing A'] [Nontrivial A] [Nontrivial A'] {σ ι : Type}
    (ζ : MvPowerSeries σ A' ≃+* MvPowerSeries σ A) (F : MonicSystem (MvPowerSeries σ A') ι) :
    logSystemInv g (F.map ζ.toRingHom) = logSystemInv g F := by
  unfold logSystemInv
  apply le_antisymm
  · refine le_iInf fun κ => le_iInf fun hκ => le_iInf fun τ => le_iInf fun hτ =>
      le_iInf fun Φ => ?_
    refine iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le τ (iInf_le_of_le hτ
      (iInf_le_of_le (ζ.symm.trans Φ) (le_of_eq ?_)))))
    rw [MonicSystem.map_map]
    congr 2
    refine RingHom.ext fun p => ?_
    simp
  · refine le_iInf fun κ => le_iInf fun hκ => le_iInf fun τ => le_iInf fun hτ =>
      le_iInf fun Φ => ?_
    refine iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le τ (iInf_le_of_le hτ
      (iInf_le_of_le (ζ.trans Φ) (le_of_eq ?_)))))
    rw [MonicSystem.map_map]
    congr 2

private def optimalParts_np2_cp {A G : Type*} [CommRing A] [IsDomain A] [CommRing G] {V : Type*}
    (φ : MvPolynomial V A →+* G) (z : G) : Polynomial (FractionRing (MvPolynomial V A)) := by
  letI := φ.toAlgebra
  exact if h : Module.Finite (MvPolynomial V A) G then
    (haveI := h; genericCharpoly (MvPolynomial V A) G z) else 1

private theorem optimalParts_np2_cone_transport {Ng : ℕ} (g : Gauge Ng) {A A' G G' : Type u}
    [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] [CommRing G] [CommRing G'] {V ι : Type}
    (α : A' ≃+* A) (γ0 : G' ≃+* G) (φ : MvPolynomial V A →+* G) (φ' : MvPolynomial V A' →+* G')
    (hcomp : ∀ p, γ0 (φ' p) = φ (MvPolynomial.map (α : A' →+* A) p))
    (X : ι → G) (X' : ι → G') (hX : ∀ i, γ0 (X' i) = X i)
    (F : MonicSystem (MvPolynomial V A) ι)
    (hdeg : F.deg = (letI := φ.toModule; genericRank (MvPolynomial V A) G))
    (hmap : ∀ i, (F.f i).map (algebraMap _ (FractionRing (MvPolynomial V A))) =
      optimalParts_np2_cp φ (X i)) :
    ∃ F' : MonicSystem (MvPolynomial V A') ι,
      F'.deg = (letI := φ'.toModule; genericRank (MvPolynomial V A') G') ∧
      (∀ i, (F'.f i).map (algebraMap _ (FractionRing (MvPolynomial V A'))) =
        optimalParts_np2_cp φ' (X' i)) ∧
      F'.deg = F.deg ∧
      (∀ i k, ((F'.f i).coeff k).support = ((F.f i).coeff k).support) ∧
      logSystemInv g (F'.map (MvPolynomial.coeToMvPowerSeries.ringHom)) =
        logSystemInv g (F.map (MvPolynomial.coeToMvPowerSeries.ringHom)) := by
  let β : MvPolynomial V A' ≃+* MvPolynomial V A := MvPolynomial.mapEquiv V α
  let algP' : Algebra (MvPolynomial V A') G' := φ'.toAlgebra
  let algP : Algebra (MvPolynomial V A) G := φ.toAlgebra
  have hc : ∀ r, γ0 (algebraMap (MvPolynomial V A') G' r) =
      algebraMap (MvPolynomial V A) G (β r) := hcomp
  have hrank := optimalParts_np2_rank_eq β γ0 hc
  have hfin := optimalParts_np2_finite_iff β γ0 hc
  have hιF : ∀ p, (IsFractionRing.ringEquivOfRingEquiv β :
      FractionRing (MvPolynomial V A') ≃+* FractionRing (MvPolynomial V A))
      (algebraMap _ _ p) = algebraMap _ _ (β p) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap β
  have hsupp : ∀ p : MvPolynomial V A,
      (MvPolynomial.map (α.symm : A →+* A') p).support = p.support :=
    fun p => MvPolynomial.support_map_of_injective _ α.symm.injective
  refine ⟨F.map (MvPolynomial.map (α.symm : A →+* A')), ?_, ?_, rfl, ?_, ?_⟩
  · show F.deg = _
    rw [hdeg]
    exact hrank.symm
  · intro i
    have hF'map : ((F.f i).map (MvPolynomial.map (α.symm : A →+* A'))).map
        (algebraMap _ (FractionRing (MvPolynomial V A'))) =
        ((F.f i).map (algebraMap _ (FractionRing (MvPolynomial V A)))).map
          (IsFractionRing.ringEquivOfRingEquiv β :
            FractionRing (MvPolynomial V A') ≃+* FractionRing (MvPolynomial V A)).symm.toRingHom := by
      simp only [Polynomial.map_map]
      congr 1
      refine RingHom.ext fun p => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [eq_comm, RingEquiv.symm_apply_eq, hιF]
      congr 1
      show p = MvPolynomial.map (α : A' →+* A) (MvPolynomial.map (α.symm : A →+* A') p)
      rw [MvPolynomial.map_map]
      simp [MvPolynomial.map_id]
    show ((F.f i).map (MvPolynomial.map (α.symm : A →+* A'))).map _ = _
    rw [hF'map, hmap]
    unfold optimalParts_np2_cp
    by_cases hfinP : Module.Finite (MvPolynomial V A) G
    · have hfinP' := hfin.2 hfinP
      have key := optimalParts_np2_charpoly β γ0 hc (X' i)
      rw [hX i] at key
      rw [dif_pos hfinP, dif_pos hfinP', ← key, Polynomial.map_map,
        RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id]
    · have hfinP' := (not_congr hfin).2 hfinP
      rw [dif_neg hfinP, dif_neg hfinP', Polynomial.map_one]
  · intro i k
    show (((F.f i).map (MvPolynomial.map (α.symm : A →+* A'))).coeff k).support = _
    rw [Polynomial.coeff_map, hsupp]
  · let ζ : MvPowerSeries V A' ≃+* MvPowerSeries V A :=
      RingEquiv.ofRingHom (MvPowerSeries.map (α : A' →+* A)) (MvPowerSeries.map (α.symm : A →+* A'))
        (RingHom.ext fun p => MvPowerSeries.ext fun n => by simp)
        (RingHom.ext fun p => MvPowerSeries.ext fun n => by simp)
    have hm : F.map (MvPolynomial.coeToMvPowerSeries.ringHom) =
        ((F.map (MvPolynomial.map (α.symm : A →+* A'))).map
          (MvPolynomial.coeToMvPowerSeries.ringHom)).map ζ.toRingHom := by
      rw [MonicSystem.map_map, MonicSystem.map_map]
      congr 1
      refine RingHom.ext fun p => MvPowerSeries.ext fun n => ?_
      simp [ζ, MvPolynomial.coeff_coe, MvPowerSeries.coeff_map, MvPolynomial.coeff_map]
    rw [hm, optimalParts_np2_inv_map]

end ConeCongr

theorem logParts_cone_congr {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    {x' : Fin m → D} {Y' : Fin a → D} {f' : ℕ} {u' : Fin f' → D}
    (hS' : IsLogConeSetting (e := e) g p₀ N₀ x' Y' u' w N nY nE)
    (hx : ∀ i, x' i - x i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (1 + 1 / N))
    (hY : ∀ j, Y' j - Y j ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((w j : ℝ) + 1 / N))
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) :
    ∃ (_ : IsDomain (logConeBase x' Y' e N nY nE))
      (F' : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x' Y' e N nY nE)) (Fin m)),
      IsLogConeSystem x' Y' e N nY nE F' ∧
      logConePoints (e := e) x' Y' w N nY nE F' = logConePoints (e := e) x Y w N nY nE F ∧
      logSystemInv g (F'.map (MvPolynomial.coeToMvPowerSeries.ringHom)) =
        logSystemInv g (F.map (MvPolynomial.coeToMvPowerSeries.ringHom)) := by
  have hV := optimalParts_np2_vertex_eq hS hx hY
  let σ : logVertexAlgebra x' Y' e N nY nE ≃ₐ[D] logVertexAlgebra x Y e N nY nE :=
    Subalgebra.equivOfEq _ _ hV
  have hσT : σ (logVertexT x' Y' e N nY nE) = logVertexT x Y e N nY nE := Subtype.ext rfl
  let γ0 : logGr x' Y' e N nY nE ≃+* logGr x Y e N nY nE :=
    Ideal.quotientEquiv _ _ σ.toRingEquiv (by
      rw [Ideal.map_span, Set.image_singleton]
      congr 2)
  have hγmk : ∀ z, γ0 (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (σ z) := fun z =>
    Ideal.quotientEquiv_mk _ _ _ _ z
  have hγalg : ∀ d : D, γ0 (algebraMap D (logGr x' Y' e N nY nE) d) =
      algebraMap D (logGr x Y e N nY nE) d := by
    intro d
    show γ0 (Ideal.Quotient.mk _ (algebraMap D _ d)) = Ideal.Quotient.mk _ (algebraMap D _ d)
    rw [hγmk]
    congr 1
  have hK : RingHom.ker (algebraMap D (logGr x' Y' e N nY nE)) =
      RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
    ext d
    simp only [RingHom.mem_ker]
    rw [← hγalg, map_eq_zero_iff _ γ0.injective]
  let α : logConeBase x' Y' e N nY nE ≃+* logConeBase x Y e N nY nE := Ideal.quotEquivOfEq hK
  have hdom' : IsDomain (logConeBase x' Y' e N nY nE) :=
    Function.Injective.isDomain α.toRingHom α.injective
  have hX : ∀ i, γ0 (logConeX x' Y' e N nY nE i) = logConeX x Y e N nY nE i := by
    intro i
    rw [logConeX, hγmk]
    exact optimalParts_np2_class_x hS hx i (σ (logVertexX x' Y' e N nY nE i)).2
  have hGen : ∀ v, γ0 (logConeGen x' Y' e N nY nE v) = logConeGen x Y e N nY nE v := by
    intro v
    cases v with
    | inl j =>
      rw [logConeGen, logConeGen, hγmk]
      exact optimalParts_np2_class_Y hS hY j (σ (logVertexY x' Y' e N nY nE j)).2
    | inr j =>
      rw [logConeGen, logConeGen, hγmk]
      rfl
  have hcomp : ∀ p, γ0 (logConeMap x' Y' e N nY nE p) =
      logConeMap x Y e N nY nE (MvPolynomial.map (α : _ →+* _) p) := by
    have : γ0.toRingHom.comp (logConeMap x' Y' e N nY nE) =
        (logConeMap x Y e N nY nE).comp (MvPolynomial.map (α : _ →+* _)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
        simp only [RingHom.comp_apply, logConeMap, MvPolynomial.eval₂Hom_C,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, MvPolynomial.map_C]
        rw [RingHom.kerLift_mk, hγalg]
        exact (RingHom.kerLift_mk _ d).symm
      · intro v
        simp only [RingHom.comp_apply, logConeMap, MvPolynomial.eval₂Hom_X',
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, MvPolynomial.map_X]
        exact hGen v
    exact fun p => RingHom.congr_fun this p
  obtain ⟨F', h1, h2, h3, h4, h5⟩ := optimalParts_np2_cone_transport g α γ0
    (logConeMap x Y e N nY nE) (logConeMap x' Y' e N nY nE) hcomp (logConeX x Y e N nY nE)
    (logConeX x' Y' e N nY nE) hX F hF.deg_eq hF.map_eq
  refine ⟨hdom', F', ⟨h1, h2⟩, ?_, h5⟩
  unfold logConePoints
  rw [h3]
  simp only [h4]

private theorem logPartsNp3_mem_level {t₀ : ℕ} {z : Fin t₀ → D} {ω : Fin t₀ → ℝ} {c : ℝ} {y : D} :
    y ∈ valuativeLevel z ω c ↔ ∀ v : RealValuation D, v.supp ∈ minimalPrimes D → (∀ h : D, 0 ≤ v h) →
      ∀ r : ℝ, 0 ≤ r → (∀ i, ((ω i * r : ℝ) : WithTop ℝ) ≤ v (z i)) → ((c * r : ℝ) : WithTop ℝ) ≤ v y :=
  Iff.rfl

private theorem logPartsNp3_level_mul {t₀ : ℕ} {z : Fin t₀ → D} {ω : Fin t₀ → ℝ} {b c : ℝ} {y t : D}
    (hy : y ∈ valuativeLevel z ω b) (ht : t ∈ valuativeLevel z ω c) :
    y * t ∈ valuativeLevel z ω (b + c) := by
  refine logPartsNp3_mem_level.2 fun v hv h0 r hr hz => ?_
  rw [v.map_mul, add_mul, WithTop.coe_add]
  exact add_le_add (logPartsNp3_mem_level.1 hy v hv h0 r hr hz) (logPartsNp3_mem_level.1 ht v hv h0 r hr hz)

private theorem logPartsNp3_pow_le_level {t₀ : ℕ} {z : Fin t₀ → D} {ω : Fin t₀ → ℝ} {c : ℝ}
    (he : ∀ j, e j ∈ valuativeLevel z ω c) (n : ℕ) :
    Ideal.span (Set.range e) ^ n ≤ valuativeLevel z ω (n * c) := by
  induction n with
  | zero =>
    intro y _
    refine logPartsNp3_mem_level.2 fun v _ h0 r _ _ => ?_
    simpa using h0 y
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro y hy t ht
    have ht' : t ∈ valuativeLevel z ω c :=
      (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact he j)) ht
    have h := logPartsNp3_level_mul (ih hy) ht'
    have e2 : ((n + 1 : ℕ) : ℝ) * c = n * c + c := by push_cast; ring
    rw [e2]
    exact h

private theorem logPartsNp3_omega_of (hw1 : ∀ j, w j ≤ 1) {x' : Fin m → D} {Y' : Fin a → D} {k : ℕ}
    (hk0 : 0 < k)
    (hx : ∀ i, x' i - x i ∈ Ideal.span (Set.range e) ^ k)
    (hY : ∀ j, Y' j - Y j ∈ Ideal.span (Set.range e) ^ k)
    {ε : Fin s → ℝ} (hk : ∀ j, 1 ≤ (k : ℝ) * ε j)
    (hm : ε ∈ logOmega (e := e) x Y w) : ε ∈ logOmega (e := e) x' Y' w := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have he : ∀ j, e j ∈ valuativeLevel (Fin.append Y' e) (Fin.append (fun j => (w j : ℝ)) ε)
      (1 / k) := by
    intro j
    refine logPartsNp3_mem_level.2 fun v _ _ r hr hz => ?_
    have h := hz (Fin.natAdd a j)
    simp only [Fin.append_right] at h
    refine le_trans ?_ h
    rw [WithTop.coe_le_coe]
    have h1 : 1 / (k : ℝ) ≤ ε j := by rw [div_le_iff₀ hkR]; linarith [hk j]
    exact mul_le_mul_of_nonneg_right h1 hr
  have hbig : Ideal.span (Set.range e) ^ k ≤
      valuativeLevel (Fin.append Y' e) (Fin.append (fun j => (w j : ℝ)) ε) 1 := by
    have h := logPartsNp3_pow_le_level he k
    rwa [mul_one_div_cancel hkR.ne'] at h
  refine ⟨hm.1, fun i => logPartsNp3_mem_level.2 fun v hv h0 r hr hz => ?_⟩
  have hd : ∀ d ∈ Ideal.span (Set.range e) ^ k, ((r : ℝ) : WithTop ℝ) ≤ v d := fun d hd => by
    have h := logPartsNp3_mem_level.1 (hbig hd) v hv h0 r hr hz
    simpa using h
  have hzL : ∀ l, ((Fin.append (fun j => (w j : ℝ)) ε l * r : ℝ) : WithTop ℝ) ≤
      v (Fin.append Y e l) := by
    intro l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · have h := hz (Fin.castAdd s j)
      simp only [Fin.append_left] at h ⊢
      have hYj : Y j = Y' j + -(Y' j - Y j) := by ring
      rw [hYj]
      refine le_trans (le_min h ?_) (v.map_add _ _)
      rw [v.map_neg]
      refine le_trans ?_ (hd _ (hY j))
      rw [WithTop.coe_le_coe]
      have hw : ((w j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hw1 j
      exact mul_le_of_le_one_left hr hw
    · have h := hz (Fin.natAdd a j)
      simp only [Fin.append_right] at h ⊢
      exact h
  have hxi := logPartsNp3_mem_level.1 (hm.2 i) v hv h0 r hr hzL
  have hxi' : x' i = x i + (x' i - x i) := by ring
  rw [hxi']
  refine le_trans (le_min hxi ?_) (v.map_add _ _)
  simpa using hd _ (hx i)

private theorem logPartsNp3_omega_mono {ε ε' : Fin s → ℝ} (hle : ∀ j, ε j ≤ ε' j)
    (hm : ε ∈ logOmega (e := e) x Y w) : ε' ∈ logOmega (e := e) x Y w := by
  refine ⟨fun j => le_trans (hm.1 j) (hle j), fun i => logPartsNp3_mem_level.2 fun v hv h0 r hr hz => ?_⟩
  refine logPartsNp3_mem_level.1 (hm.2 i) v hv h0 r hr fun l => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) l
  · have h := hz (Fin.castAdd s j)
    simp only [Fin.append_left] at h ⊢
    exact h
  · have h := hz (Fin.natAdd a j)
    simp only [Fin.append_right] at h ⊢
    exact le_trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_right (hle j) hr)) h

private theorem logPartsNp3_filt_anti {ε : Fin s → ℝ} {r r' : ℝ} (h : r ≤ r') :
    logFiltration (e := e) x Y w ε r' ≤ logFiltration (e := e) x Y w ε r :=
  Ideal.span_mono fun _ ⟨α, β, γ, hw, hg⟩ => ⟨α, β, γ, le_trans h hw, hg⟩

private theorem logPartsNp3_filt_mul_e {ε : Fin s → ℝ} {r : ℝ} {y : D} (j : Fin s)
    (hy : y ∈ logFiltration (e := e) x Y w ε r) :
    y * e j ∈ logFiltration (e := e) x Y w ε (r + ε j) := by
  refine Submodule.span_induction
    (p := fun y _ => y * e j ∈ logFiltration (e := e) x Y w ε (r + ε j))
    (fun y hy => ?_) (by simp) (fun y y' _ _ h h' => by rw [add_mul]; exact add_mem h h')
    (fun c y _ h => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c h) hy
  obtain ⟨α, β, γ, hw, rfl⟩ := hy
  refine Ideal.subset_span ⟨α, β, γ + Pi.single j 1, ?_, ?_⟩
  · have hs : ∑ i, (((γ + Pi.single j 1 : Fin s → ℕ) i : ℕ) : ℝ) * ε i = ∑ i, (γ i : ℝ) * ε i + ε j := by
      simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp)
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
    rw [hs]
    linarith
  · have hp : ∏ i, e i ^ ((γ + Pi.single j 1 : Fin s → ℕ) i) = (∏ i, e i ^ γ i) * e j := by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero])
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
    rw [hp]
    ring

private theorem logPartsNp3_pow_le_filt {ε : Fin s → ℝ} {c : ℝ} (hc : ∀ j, c ≤ ε j) (n : ℕ) :
    Ideal.span (Set.range e) ^ n ≤ logFiltration (e := e) x Y w ε (n * c) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, 0, 0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro y hy t ht
    refine Submodule.span_induction
      (p := fun t _ => y * t ∈ logFiltration (e := e) x Y w ε ((n + 1 : ℕ) * c))
      (fun t ht => ?_) (by simp) (fun t t' _ _ h h' => by rw [mul_add]; exact add_mem h h')
      (fun c' t _ h => by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c' h) ht
    obtain ⟨j, rfl⟩ := ht
    refine logPartsNp3_filt_anti ?_ (logPartsNp3_filt_mul_e j (ih hy))
    push_cast
    linarith [hc j]

private theorem logPartsNp3_den {M : ℕ} (hM : 0 < M) (q : ℚ) (hq : 0 ≤ q) (hd : q.den ∣ M) :
    ∃ n : ℕ, q = (n : ℚ) / M := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨q.num.toNat * c, ?_⟩
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h
    have h' : c = 0 := by exact_mod_cast h
    rw [h', mul_zero] at hc
    exact hM.ne' hc
  have hnum : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
    exact_mod_cast this
  rw [hc]
  push_cast
  rw [mul_div_mul_right _ _ hc0, hnum, Rat.num_div_den]

private theorem logPartsNp3_setting (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hN : 0 < N) (hwN : ∀ j, w j = (nY j : ℚ) / N)
    (hpos : ∀ j, 0 < nE j) (hs : 0 < s)
    (hmem : (fun j => (nE j : ℝ) / N) ∈ logOmega (e := e) x Y w) :
    IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => ((w j : ℚ) : ℝ)) (fun j => (nE j : ℝ) / N) := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul, hwN j, Rat.cast_div, Rat.cast_natCast]
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      field_simp
  exact
    { germ := hD
      preLift := hL.isLogPreLift g hD
      N_pos := hN
      nY_pos := fun j => by
        have h := (hL.2.2.1 j).1
        rw [hwN j] at h
        have hNq : (0 : ℚ) < N := by exact_mod_cast hN
        have := (div_pos_iff_of_pos_right hNq).1 h
        exact_mod_cast this
      mem := fun i => by
        rw [hweights, valuativeLevel_smul_weights _ _ _ hNR, div_self hNR.ne']
        exact hmem.2 i
      allowed := Or.inl ⟨⟨0, hs⟩, hpos _⟩
      lift := hL
      w_eq := hwN }

private theorem logPartsNp3_isDomain {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    IsDomain (logConeBase x Y e N nY nE) := by
  have hP := (logConeNc_data_centre hS).1
  rw [← logConeKer_eq hS] at hP
  have : (RingHom.ker (algebraMap D (logGr x Y e N nY nE))).IsPrime := hP
  exact Ideal.Quotient.isDomain _

private theorem logPartsNp3_nonneg (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w) :
    ∀ q ∈ logGamma (e := e) x Y w, ∀ j, 0 ≤ q j := by
  intro q hq j
  obtain ⟨γ, l, b, -, -, -, hlt, hq'⟩ := (logOmega_eq_halfspaces g hD hL).2.1 q hq
  rw [hq' j]
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hlt.le)

private theorem logPartsNp3_gap (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    {Nw : ℕ} (hNw : 0 < Nw) (hwN : ∀ j, ∃ k : ℕ, w j = (k : ℚ) / Nw)
    {ε : Fin s → ℝ} (hε : ∀ j, 0 < ε j) (q : Fin s → ℝ)
    (hstr : ∀ q' ∈ logGamma (e := e) x Y w, q' ≠ q → 1 < ∑ j, q' j * ε j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ logGamma (e := e) x Y w, q' ≠ q → 1 + δ ≤ ∑ j, q' j * ε j := by
  have hdisc := (logOmega_eq_halfspaces g hD hL).2.2.1 Nw hNw hwN
  have hnn := logPartsNp3_nonneg g hD hL
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (Nw * logMu D e).factorial := ⟨_, rfl⟩
  have hM : 0 < M := hMdef ▸ Nat.factorial_pos _
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ∑ j, ⌈2 * (M : ℝ) / ε j⌉₊ := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Set (Fin s → ℝ),
      S = {q' | q' ∈ logGamma (e := e) x Y w ∧ q' ≠ q ∧ ∑ j, q' j * ε j ≤ 2} := ⟨_, rfl⟩
  have hfin : S.Finite := by
    refine (Set.finite_range fun κ : Fin s → Fin (B + 1) => fun j => ((κ j : ℕ) : ℝ) / M).subset ?_
    intro q' hq'
    rw [hSdef] at hq'
    obtain ⟨hq'Γ, -, hq'2⟩ := hq'
    choose κ hκ using fun j => hdisc q' hq'Γ j
    have hκB : ∀ j, κ j < B + 1 := by
      intro j
      have h1 : q' j * ε j ≤ 2 := le_trans (Finset.single_le_sum (f := fun j => q' j * ε j)
        (fun j _ => mul_nonneg (hnn q' hq'Γ j) (hε j).le) (Finset.mem_univ j)) hq'2
      have hq'j : q' j = κ j / M := by rw [hκ j, hMdef]
      rw [hq'j, div_mul_eq_mul_div, div_le_iff₀ hMR] at h1
      have h2 : (κ j : ℝ) ≤ 2 * M / ε j := by
        rw [le_div_iff₀ (hε j)]
        exact h1
      have h3 : (κ j : ℝ) ≤ (⌈2 * (M : ℝ) / ε j⌉₊ : ℝ) := h2.trans (Nat.le_ceil _)
      have h4 : κ j ≤ ⌈2 * (M : ℝ) / ε j⌉₊ := by exact_mod_cast h3
      have h5 : ⌈2 * (M : ℝ) / ε j⌉₊ ≤ B := by
        rw [hBdef]
        exact Finset.single_le_sum (f := fun j => ⌈2 * (M : ℝ) / ε j⌉₊) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ j)
      omega
    refine ⟨fun j => ⟨κ j, hκB j⟩, funext fun j => ?_⟩
    rw [hκ j, hMdef]
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun q' hq'Γ hq'q => ?_⟩
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hmem : q' ∈ S := by
      rw [hSdef]
      exact ⟨hq'Γ, hq'q, by linarith [hlt']⟩
    rw [hS] at hmem
    exact hmem
  · obtain ⟨q₀, hq₀S, hmin⟩ := Set.exists_min_image S (fun q' => ∑ j, q' j * ε j) hfin hS
    have hq₀S' := hq₀S
    rw [hSdef] at hq₀S'
    obtain ⟨hq₀Γ, hq₀q, -⟩ := hq₀S'
    have h0 := hstr q₀ hq₀Γ hq₀q
    refine ⟨min 1 (∑ j, q₀ j * ε j - 1), lt_min one_pos (by linarith), fun q' hq'Γ hq'q => ?_⟩
    by_cases h2 : ∑ j, q' j * ε j ≤ 2
    · have hmem : q' ∈ S := by
        rw [hSdef]
        exact ⟨hq'Γ, hq'q, h2⟩
      have h3 := hmin q' hmem
      have h4 := min_le_right 1 (∑ j, q₀ j * ε j - 1)
      linarith
    · have h4 := min_le_left 1 (∑ j, q₀ j * ε j - 1)
      have h2' := not_le.1 h2
      linarith

theorem logParts_exposes_congr (hD : IsLogGerm D e p₀ N₀) (hL : IsLogGermLift (e := e) g x Y u w)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    {x' : Fin m → D} {Y' : Fin a → D} {f' : ℕ} {u' : Fin f' → D}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w) (k : ℕ)
    (hx : ∀ i, x' i - x i ∈ Ideal.span (Set.range e) ^ k)
    (hY : ∀ j, Y' j - Y j ∈ Ideal.span (Set.range e) ^ k)
    (ε : Fin s → ℚ) (hε : ∀ j, 0 < ε j) (hk : ∀ j, (2 : ℝ) ≤ k * (ε j : ℝ))
    (h1 : logTau D e x' Y' w (fun j => (ε j : ℝ)) = 1) {q : Fin s → ℝ}
    (hq : LogExposes (e := e) x' Y' w (fun j => (ε j : ℝ)) q) :
    logTau D e x Y w (fun j => (ε j : ℝ)) = 1 ∧ LogExposes (e := e) x Y w (fun j => (ε j : ℝ)) q := by
  obtain ⟨hqΓ', hq1, hqs'⟩ := hq
  have hq1' : ∑ j, q j * (ε j : ℝ) = 1 := hq1
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at hq1'
    · exact h
  have hεR : ∀ j, (0 : ℝ) < (ε j : ℝ) := fun j => by exact_mod_cast hε j
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have h2 := hk ⟨0, hs⟩
      rw [h] at h2
      norm_num at h2
    · exact h
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hw1 : ∀ j, w j ≤ 1 := fun j => (hL.2.2.1 j).2
  have hxn : ∀ i, x i - x' i ∈ Ideal.span (Set.range e) ^ k := fun i => by
    rw [← neg_sub]
    exact neg_mem (hx i)
  have hYn : ∀ j, Y j - Y' j ∈ Ideal.span (Set.range e) ^ k := fun j => by
    rw [← neg_sub]
    exact neg_mem (hY j)
  have hA : ∀ ε' : Fin s → ℝ, (∀ j, 1 ≤ (k : ℝ) * ε' j) →
      (ε' ∈ logOmega (e := e) x Y w ↔ ε' ∈ logOmega (e := e) x' Y' w) := fun ε' hk' =>
    ⟨logPartsNp3_omega_of hw1 hk0 hx hY hk', logPartsNp3_omega_of hw1 hk0 hxn hYn hk'⟩
  have hmem' : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x' Y' w :=
    (logTau_one_le_iff g hD hL' hεR).2 (le_of_eq h1.symm)
  have hk1 : ∀ j, 1 ≤ (k : ℝ) * (ε j : ℝ) := fun j => by linarith [hk j]
  have hmem : (fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w := (hA _ hk1).2 hmem'

  have hτ : logTau D e x Y w (fun j => (ε j : ℝ)) = 1 := by
    refine le_antisymm ?_ ((logTau_one_le_iff g hD hL hεR).1 hmem)
    by_contra hlt
    have hlt' := not_le.1 hlt
    unfold logTau at hlt'
    obtain ⟨t, hlt₁⟩ := lt_iSup_iff.1 hlt'
    obtain ⟨ht, hlt₂⟩ := lt_iSup_iff.1 hlt₁
    obtain ⟨htm, hlt₃⟩ := lt_iSup_iff.1 hlt₂
    have ht1 : 1 < t := ENNReal.one_lt_ofReal.1 hlt₃
    have ht'0 : 0 < min t 2 := lt_min ht two_pos
    have hle : ∀ j, (t⁻¹ • fun j => (ε j : ℝ)) j ≤ ((min t 2)⁻¹ • fun j => (ε j : ℝ)) j := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ht'0 (min_le_left _ _)) (hεR j).le
    have hm2 : ((min t 2)⁻¹ • fun j => (ε j : ℝ)) ∈ logOmega (e := e) x Y w :=
      logPartsNp3_omega_mono hle htm
    have hk2 : ∀ j, 1 ≤ (k : ℝ) * ((min t 2)⁻¹ • fun j => (ε j : ℝ)) j := fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ℝ)⁻¹ ≤ (min t 2)⁻¹ := inv_anti₀ ht'0 (min_le_right _ _)
      have h3 : (k : ℝ) * ((2 : ℝ)⁻¹ * ε j) ≤ (k : ℝ) * ((min t 2)⁻¹ * ε j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (hεR j).le) hkR.le
      linarith [hk j]
    have hm3 := (hA _ hk2).1 hm2
    have hτ' : ENNReal.ofReal (min t 2) ≤ logTau D e x' Y' w (fun j => (ε j : ℝ)) := by
      unfold logTau
      exact le_iSup₂_of_le (min t 2) ht'0 (le_iSup_of_le hm3 le_rfl)
    rw [h1, ENNReal.ofReal_le_one] at hτ'
    have h4 : 1 < min t 2 := lt_min ht1 one_lt_two
    linarith

  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = (∏ j, (w j).den) * ∏ j, (ε j).den := ⟨_, rfl⟩
  have hN : 0 < N := by
    rw [hNdef]
    exact Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
      (Finset.prod_pos fun j _ => (ε j).den_pos)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hw0 : ∀ j, 0 ≤ w j := fun j => (hL.2.2.1 j).1.le
  choose nY hnY using fun j => logPartsNp3_den hN (w j) (hw0 j) (by
    rw [hNdef]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j)) _)
  choose nE hnE using fun j => logPartsNp3_den hN (ε j) (hε j).le (by
    rw [hNdef]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (ε j).den) (Finset.mem_univ j)) _)
  have hεN : ∀ j, (ε j : ℝ) = (nE j : ℝ) / N := fun j => by
    rw [hnE j, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hεfun : (fun j => (ε j : ℝ)) = fun j => (nE j : ℝ) / N := funext hεN
  have hpos : ∀ j, 0 < nE j := fun j => by
    rcases Nat.eq_zero_or_pos (nE j) with h | h
    · have h2 := hεR j
      rw [hεN j, h] at h2
      simp at h2
    · exact h
  have hS' := logPartsNp3_setting g hD hL' hN hnY hpos hs (hεfun ▸ hmem')
  have hS := logPartsNp3_setting g hD hL hN hnY hpos hs (hεfun ▸ hmem)

  have hdom' : IsDomain (logConeBase x' Y' e N nY nE) := logPartsNp3_isDomain hS'.toIsLogConeData
  obtain ⟨F', hF', -⟩ := logCone_exists_system hS'.toIsLogConeData
  have hτ'N : logTau D e x' Y' w (fun j => (nE j : ℝ) / N) = 1 := hεfun ▸ h1
  have hτN : logTau D e x Y w (fun j => (nE j : ℝ) / N) = 1 := hεfun ▸ hτ
  obtain ⟨-, hne, hface, -⟩ := logTau_slope g hS' hpos hτ'N F' hF'
  have hqP' : q ∈ logConePoints (e := e) x' Y' w N nY nE F' := by
    obtain ⟨p, hp⟩ := hne
    by_cases hpq : p = q
    · exact hpq ▸ hp
    · exfalso
      have hpΓ : p ∈ logGamma (e := e) x' Y' w :=
        ⟨N, nY, nE, hN, hnY, hpos, hτ'N, hdom', F', hF', hp⟩
      have h2 : 1 < ∑ j, p j * (ε j : ℝ) := hqs' p hpΓ hpq
      have h3 := hface p hp
      simp only [hεN] at h2
      linarith

  have hfilt : ∀ r : ℝ, r ≤ 2 → ∀ z ∈ Ideal.span (Set.range e) ^ k,
      z ∈ logFiltration (e := e) x' Y' w (fun j => (nE j : ℝ) / N) r := by
    intro r hr z hz
    have hc : ∀ j, 2 / (k : ℝ) ≤ (nE j : ℝ) / N := fun j => by
      rw [← hεN j, div_le_iff₀ hkR]
      linarith [hk j]
    have h2 := logPartsNp3_pow_le_filt (x := x') (Y := Y') (w := w) hc k hz
    have e2 : (k : ℝ) * (2 / k) = 2 := by field_simp
    rw [e2] at h2
    exact logPartsNp3_filt_anti hr h2
  have hN1 : (1 : ℝ) / N ≤ 1 := (div_le_one hNR).2 (by exact_mod_cast hN)
  obtain ⟨hdomL, F, hF, hpts, -⟩ := logParts_cone_congr g hS' hS
    (fun i => hfilt _ (by linarith) _ (hxn i))
    (fun j => hfilt _ (by
      have hwj : ((w j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hw1 j
      linarith) _ (hYn j)) F' hF'
  have hqΓ : q ∈ logGamma (e := e) x Y w :=
    ⟨N, nY, nE, hN, hnY, hpos, hτN, hdomL, F, hF, by rw [hpts]; exact hqP'⟩

  have hH := logOmega_eq_halfspaces g hD hL
  have hH' := logOmega_eq_halfspaces g hD hL'
  have hΩ : ∀ ε' : Fin s → ℝ, ε' ∈ logOmega (e := e) x Y w ↔
      (∀ j, 0 ≤ ε' j) ∧ ∀ p ∈ logGamma (e := e) x Y w, 1 ≤ ∑ j, p j * ε' j := fun ε' => by
    rw [hH.1]
    exact Iff.rfl
  have hΩ' : ∀ ε' : Fin s → ℝ, ε' ∈ logOmega (e := e) x' Y' w ↔
      (∀ j, 0 ≤ ε' j) ∧ ∀ p ∈ logGamma (e := e) x' Y' w, 1 ≤ ∑ j, p j * ε' j := fun ε' => by
    rw [hH'.1]
    exact Iff.rfl
  have hnn' := logPartsNp3_nonneg g hD hL'
  obtain ⟨δ, hδ, hgap⟩ := logPartsNp3_gap g hD hL' hN (fun j => ⟨nY j, hnY j⟩) hεR q hqs'
  have hstrict : ∀ q' ∈ logGamma (e := e) x Y w, q' ≠ q → 1 < ∑ j, q' j * (ε j : ℝ) := by
    intro q' hq'Γ hq'q
    have hge : 1 ≤ ∑ j, q' j * (ε j : ℝ) := ((hΩ _).1 hmem).2 q' hq'Γ
    by_contra hle
    have heq : ∑ j, q' j * (ε j : ℝ) = 1 := le_antisymm (not_lt.1 hle) hge
    have hq0 := hnn' q hqΓ'
    have hqle : ∀ j₀, q' j₀ ≤ q j₀ := by
      intro j₀
      obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = min ((ε j₀ : ℝ) / 2) ((ε j₀ : ℝ) * δ / (1 + δ)) := ⟨_, rfl⟩
      have hh0 : 0 < h := by
        rw [hhdef]
        have := hεR j₀
        exact lt_min (by linarith) (by positivity)
      have hh1 : h ≤ (ε j₀ : ℝ) / 2 := hhdef ▸ min_le_left _ _
      have hh2 : h ≤ (ε j₀ : ℝ) * δ / (1 + δ) := hhdef ▸ min_le_right _ _
      obtain ⟨εh, hεhdef⟩ : ∃ εh : Fin s → ℝ,
          εh = fun j => (ε j : ℝ) - if j = j₀ then h else 0 := ⟨_, rfl⟩
      have hsum : ∀ p : Fin s → ℝ, ∑ j, p j * εh j = ∑ j, p j * (ε j : ℝ) - h * p j₀ := by
        intro p
        rw [hεhdef]
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        ring
      have hεh : ∀ j, (ε j : ℝ) / 2 ≤ εh j := by
        intro j
        rw [hεhdef]
        have := hεR j
        by_cases hj : j = j₀
        · simp only [hj, if_true]
          linarith [hεR j₀]
        · simp only [hj, if_false]
          linarith
      have hqj : q j₀ * (ε j₀ : ℝ) ≤ 1 := by
        rw [← hq1']
        exact Finset.single_le_sum (f := fun j => q j * (ε j : ℝ))
          (fun j _ => mul_nonneg (hq0 j) (hεR j).le) (Finset.mem_univ j₀)
      obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 - h * q j₀ := ⟨_, rfl⟩
      have ht1 : t ≤ 1 := by
        have := mul_nonneg hh0.le (hq0 j₀)
        linarith
      have ht2 : 1 / 2 ≤ t := by
        have h5 : h * q j₀ ≤ (ε j₀ : ℝ) / 2 * q j₀ := mul_le_mul_of_nonneg_right hh1 (hq0 j₀)
        have h6 : (ε j₀ : ℝ) / 2 * q j₀ = (q j₀ * (ε j₀ : ℝ)) / 2 := by ring
        linarith
      have ht0 : 0 < t := by linarith
      have hsmul : ∀ p : Fin s → ℝ, ∑ j, p j * (t⁻¹ • εh) j = t⁻¹ * ∑ j, p j * εh j := by
        intro p
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hεh0 : ∀ j, 0 ≤ εh j := fun j => le_trans (by linarith [hεR j]) (hεh j)
      have hm' : t⁻¹ • εh ∈ logOmega (e := e) x' Y' w := by
        refine (hΩ' _).2 ⟨fun j => ?_, fun p hp => ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 ht0.le) (hεh0 j)
        · rw [hsmul, inv_mul_eq_div, one_le_div ht0, hsum]
          by_cases hpq : p = q
          · rw [hpq, hq1', htdef]
          · have hX := hgap p hp hpq
            have hp0 := hnn' p hp
            have hpj : p j₀ * (ε j₀ : ℝ) ≤ ∑ j, p j * (ε j : ℝ) :=
              Finset.single_le_sum (f := fun j => p j * (ε j : ℝ))
                (fun j _ => mul_nonneg (hp0 j) (hεR j).le) (Finset.mem_univ j₀)
            have hb1 : h * p j₀ ≤ (ε j₀ : ℝ) * δ / (1 + δ) * p j₀ :=
              mul_le_mul_of_nonneg_right hh2 (hp0 j₀)
            have hb2 : (ε j₀ : ℝ) * δ / (1 + δ) * p j₀ = δ / (1 + δ) * (p j₀ * (ε j₀ : ℝ)) := by
              ring
            have hb3 : δ / (1 + δ) * (p j₀ * (ε j₀ : ℝ)) ≤ δ / (1 + δ) * ∑ j, p j * (ε j : ℝ) :=
              mul_le_mul_of_nonneg_left hpj (by positivity)
            have hb4 : ∑ j, p j * (ε j : ℝ) - δ / (1 + δ) * ∑ j, p j * (ε j : ℝ) =
                (∑ j, p j * (ε j : ℝ)) / (1 + δ) := by
              field_simp
              ring
            have hb5 : 1 ≤ (∑ j, p j * (ε j : ℝ)) / (1 + δ) := (one_le_div (by linarith)).2 hX
            linarith
      have hreg : ∀ j, 1 ≤ (k : ℝ) * (t⁻¹ • εh) j := by
        intro j
        simp only [Pi.smul_apply, smul_eq_mul]
        have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).2 ht1
        have h5 : εh j ≤ t⁻¹ * εh j := le_mul_of_one_le_left (hεh0 j) hinv
        have h6 : (k : ℝ) * ((ε j : ℝ) / 2) ≤ (k : ℝ) * (t⁻¹ * εh j) :=
          mul_le_mul_of_nonneg_left (le_trans (hεh j) h5) hkR.le
        linarith [hk j]
      have hmL := (hA _ hreg).2 hm'
      have hq'1 := ((hΩ _).1 hmL).2 q' hq'Γ
      rw [hsmul, inv_mul_eq_div, one_le_div ht0, hsum, heq, htdef] at hq'1
      have h7 : h * q' j₀ ≤ h * q j₀ := by linarith
      exact le_of_mul_le_mul_left h7 hh0
    apply hq'q
    funext j
    have hsum0 : ∑ j, (q j - q' j) * (ε j : ℝ) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, hq1', heq, sub_self]
    have h8 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (sub_nonneg.2 (hqle j)) (hεR j).le)).1 hsum0 j (Finset.mem_univ _)
    rcases mul_eq_zero.1 h8 with h9 | h9
    · linarith
    · exact absurd h9 (hεR j).ne'
  exact ⟨hτ, hqΓ, hq1, hstrict⟩

def logPartsLift {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (σ : logConeBase x Y e N nY nE → D)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) : D :=
  ∑ b ∈ P.support, σ (P.coeff b) * (∏ j, Y j ^ b (Sum.inl j)) *
    ∏ j, e j ^ (if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0)

section SolveConeTransport

private def logPartsNp4Idx {a b t : ℕ} {J : Type} (eJ : J ≃ Fin t) :
    Fin b ⊕ (Fin a ⊕ J) ≃ (Fin a ⊕ Fin b) ⊕ Fin t where
  toFun
    | Sum.inl k => Sum.inl (Sum.inr k)
    | Sum.inr (Sum.inl j) => Sum.inl (Sum.inl j)
    | Sum.inr (Sum.inr j) => Sum.inr (eJ j)
  invFun
    | Sum.inl (Sum.inl j) => Sum.inr (Sum.inl j)
    | Sum.inl (Sum.inr k) => Sum.inl k
    | Sum.inr k => Sum.inr (Sum.inr (eJ.symm k))
  left_inv := by rintro (k | j | j) <;> simp
  right_inv := by rintro ((j | k) | k) <;> simp

private def logPartsNp4CoeffEquiv {σ A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B) :
    MvPowerSeries σ A ≃+* MvPowerSeries σ B where
  toFun := MvPowerSeries.map φ.toRingHom
  invFun := MvPowerSeries.map φ.symm.toRingHom
  left_inv P := by ext n; simp
  right_inv P := by ext n; simp
  map_mul' := map_mul _
  map_add' := map_add _

private theorem logPartsNp4_coeff_coeffEquiv {σ A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (P : MvPowerSeries σ A) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (logPartsNp4CoeffEquiv φ P) = φ (MvPowerSeries.coeff n P) := by
  simp [logPartsNp4CoeffEquiv, MvPowerSeries.coeff_map]

private theorem logPartsNp4_coeff_renameEquiv {σ τ R : Type*} [CommRing R] (e : σ ≃ τ)
    (W : MvPowerSeries σ R) (m : τ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.renameEquiv R e W) =
      MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm m) W := by
  have hm : m = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm m) := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    change m (e y) = (Finsupp.embDomain e.toEmbedding _) (e.toEmbedding y)
    rw [Finsupp.embDomain_apply_self]
    simp
  rw [MvPowerSeries.renameEquiv_apply]
  conv_lhs => rw [hm]
  exact MvPowerSeries.coeff_embDomain_rename e.toEmbedding W _

private theorem logPartsNp4_coeff_flat_symm {ρ τ κ : Type*} [Field κ]
    (Z : MvPowerSeries (ρ ⊕ τ) κ) (x : ρ →₀ ℕ) (y : τ →₀ ℕ) :
    MvPowerSeries.coeff x (MvPowerSeries.coeff y ((solveCoreFlat ρ τ κ).symm Z)) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)) Z := by
  conv_rhs => rw [← (solveCoreFlat ρ τ κ).apply_symm_apply Z]
  rw [solveCoreFlat_coeff, Equiv.apply_symm_apply]

variable {A : Type u} [CommRing A] {κ : Type u} [Field κ] {b t : ℕ} {J : Type}

private def logPartsNp4Psi (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ) :
    MvPowerSeries (Fin a ⊕ J) A ≃+* MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ) :=
  ((logPartsNp4CoeffEquiv φ).trans (solveCoreFlat (Fin b) (Fin a ⊕ J) κ)).trans
    ((MvPowerSeries.renameEquiv κ (logPartsNp4Idx (a := a) eJ)).toRingEquiv.trans
      (solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ).symm)

private theorem logPartsNp4_coeff_psi (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (P : MvPowerSeries (Fin a ⊕ J) A) (mE : Fin t →₀ ℕ) (mYU : Fin a ⊕ Fin b →₀ ℕ) :
    MvPowerSeries.coeff mYU (MvPowerSeries.coeff mE (logPartsNp4Psi eJ φ P)) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp mYU).2
        (φ (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm
          ((Finsupp.sumFinsuppEquivProdFinsupp mYU).1, Finsupp.equivMapDomain eJ.symm mE)) P)) := by
  simp only [logPartsNp4Psi, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
  rw [logPartsNp4_coeff_flat_symm, logPartsNp4_coeff_renameEquiv, solveCoreFlat_coeff,
    logPartsNp4_coeff_coeffEquiv]
  have h : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (logPartsNp4Idx (a := a) eJ).symm
      (Finsupp.sumFinsuppEquivProdFinsupp.symm (mYU, mE))) =
      ((Finsupp.sumFinsuppEquivProdFinsupp mYU).2, Finsupp.sumFinsuppEquivProdFinsupp.symm
        ((Finsupp.sumFinsuppEquivProdFinsupp mYU).1, Finsupp.equivMapDomain eJ.symm mE)) := by
    refine Prod.ext ?_ ?_
    · ext k
      simp [Finsupp.equivMapDomain_apply, logPartsNp4Idx]
    · ext (j | j) <;>
      simp [Finsupp.equivMapDomain_apply, logPartsNp4Idx]
  rw [h]

private def logPartsNp4ME (eJ : J ≃ Fin t) (n : Fin a ⊕ J →₀ ℕ) : Fin t →₀ ℕ :=
  Finsupp.equivMapDomain eJ (Finsupp.sumFinsuppEquivProdFinsupp n).2

private def logPartsNp4MYU (n : Fin a ⊕ J →₀ ℕ) (u : Fin b →₀ ℕ) : Fin a ⊕ Fin b →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp n).1, u)

private theorem logPartsNp4_coeff_psi' (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (P : MvPowerSeries (Fin a ⊕ J) A) (n : Fin a ⊕ J →₀ ℕ) (u : Fin b →₀ ℕ) :
    MvPowerSeries.coeff (logPartsNp4MYU n u) (MvPowerSeries.coeff (logPartsNp4ME eJ n)
      (logPartsNp4Psi eJ φ P)) = MvPowerSeries.coeff u (φ (MvPowerSeries.coeff n P)) := by
  rw [logPartsNp4_coeff_psi]
  simp only [logPartsNp4MYU, logPartsNp4ME, Equiv.apply_symm_apply]
  congr 3
  have : Finsupp.equivMapDomain eJ.symm (Finsupp.equivMapDomain eJ
      (Finsupp.sumFinsuppEquivProdFinsupp n).2) = (Finsupp.sumFinsuppEquivProdFinsupp n).2 := by
    ext j; simp [Finsupp.equivMapDomain_apply]
  rw [this, Prod.mk.eta, Equiv.symm_apply_apply]

private theorem logPartsNp4_ext (eJ : J ≃ Fin t)
    {Z₁ Z₂ : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)}
    (h : ∀ (n : Fin a ⊕ J →₀ ℕ) (u : Fin b →₀ ℕ),
      MvPowerSeries.coeff (logPartsNp4MYU n u) (MvPowerSeries.coeff (logPartsNp4ME eJ n) Z₁) =
        MvPowerSeries.coeff (logPartsNp4MYU n u) (MvPowerSeries.coeff (logPartsNp4ME eJ n) Z₂)) :
    Z₁ = Z₂ := by
  ext mE mYU
  have := h (Finsupp.sumFinsuppEquivProdFinsupp.symm
    ((Finsupp.sumFinsuppEquivProdFinsupp mYU).1, Finsupp.equivMapDomain eJ.symm mE))
    (Finsupp.sumFinsuppEquivProdFinsupp mYU).2
  have h1 : logPartsNp4ME eJ (Finsupp.sumFinsuppEquivProdFinsupp.symm
      ((Finsupp.sumFinsuppEquivProdFinsupp mYU).1, Finsupp.equivMapDomain eJ.symm mE)) = mE := by
    ext k; simp [logPartsNp4ME, Finsupp.equivMapDomain_apply]
  have h2 : logPartsNp4MYU (b := b) (Finsupp.sumFinsuppEquivProdFinsupp.symm
      ((Finsupp.sumFinsuppEquivProdFinsupp mYU).1, Finsupp.equivMapDomain eJ.symm mE))
      (Finsupp.sumFinsuppEquivProdFinsupp mYU).2 = mYU := by
    simp [logPartsNp4MYU]
  rwa [h1, h2] at this

private def logPartsNp4Theta (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ) :
    MvPolynomial (Fin a ⊕ J) A →+* MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ) :=
  (logPartsNp4Psi eJ φ).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom

private theorem logPartsNp4_coeff_theta (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (P : MvPolynomial (Fin a ⊕ J) A) (n : Fin a ⊕ J →₀ ℕ) (u : Fin b →₀ ℕ) :
    MvPowerSeries.coeff (logPartsNp4MYU n u) (MvPowerSeries.coeff (logPartsNp4ME eJ n)
      (logPartsNp4Theta eJ φ P)) = MvPowerSeries.coeff u (φ (P.coeff n)) := by
  simp only [logPartsNp4Theta, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  rw [logPartsNp4_coeff_psi', MvPolynomial.coeff_coe]

private theorem logPartsNp4_theta_injective (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ) :
    Function.Injective (logPartsNp4Theta (a := a) eJ φ) :=
  fun _ _ h => MvPolynomial.coe_injective _ _ ((logPartsNp4Psi eJ φ).injective h)

private theorem logPartsNp4_sfp_single_inl (j : Fin a) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl j : Fin a ⊕ J) 1) =
      (Finsupp.single j 1, 0) := by
  refine Prod.ext ?_ ?_ <;> ext k <;> simp [Finsupp.single_apply]

private theorem logPartsNp4_sfp_single_inr (j : J) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr j : Fin a ⊕ J) 1) =
      (0, Finsupp.single j 1) := by
  refine Prod.ext ?_ ?_ <;> ext k <;> simp [Finsupp.single_apply]

private theorem logPartsNp4_theta_X_inl (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (j : Fin a) : logPartsNp4Theta eJ φ (MvPolynomial.X (Sum.inl j)) = solveCoreY (b := b) j := by
  refine logPartsNp4_ext eJ fun n u => ?_
  rw [logPartsNp4_coeff_theta, MvPolynomial.coeff_X, solveCoreY, MvPowerSeries.coeff_C]
  have e1 : (Finsupp.single (Sum.inl j) 1 = n) ↔
      (Finsupp.sumFinsuppEquivProdFinsupp n).1 = Finsupp.single j 1 ∧
        (Finsupp.sumFinsuppEquivProdFinsupp n).2 = 0 := by
    rw [← (Finsupp.sumFinsuppEquivProdFinsupp).apply_eq_iff_eq, logPartsNp4_sfp_single_inl]
    constructor
    · intro h; rw [← h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; rw [Prod.ext_iff]; exact ⟨h1.symm, h2.symm⟩
  have e2 : logPartsNp4ME eJ n = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp n).2 = 0 := by
    rw [logPartsNp4ME, ← Finsupp.equivMapDomain_zero (f := eJ)]
    exact (Finsupp.equivCongrLeft eJ).injective.eq_iff
  have e3 : logPartsNp4MYU n u = Finsupp.single (Sum.inl j) 1 ↔
      (Finsupp.sumFinsuppEquivProdFinsupp n).1 = Finsupp.single j 1 ∧ u = 0 := by
    rw [logPartsNp4MYU, Equiv.symm_apply_eq, logPartsNp4_sfp_single_inl, Prod.mk.injEq]
  simp only [e1, e2]
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp n).2 = 0
  · rw [if_pos h2, MvPowerSeries.coeff_X]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp n).1 = Finsupp.single j 1
    · rw [if_pos ⟨h1, h2⟩, map_one, MvPowerSeries.coeff_one]
      simp only [e3, h1, true_and]
    · rw [if_neg (fun h => h1 h.1), map_zero, map_zero]
      simp only [e3, h1, false_and, if_false]
  · rw [if_neg (fun h => h2 h.2), if_neg h2, map_zero, map_zero, map_zero]

private theorem logPartsNp4_theta_X_inr (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (j : J) : logPartsNp4Theta (a := a) eJ φ (MvPolynomial.X (Sum.inr j)) = MvPowerSeries.X (eJ j) := by
  refine logPartsNp4_ext eJ fun n u => ?_
  rw [logPartsNp4_coeff_theta, MvPolynomial.coeff_X, MvPowerSeries.coeff_X]
  have e1 : (Finsupp.single (Sum.inr j) 1 = n) ↔
      (Finsupp.sumFinsuppEquivProdFinsupp n).1 = 0 ∧
        (Finsupp.sumFinsuppEquivProdFinsupp n).2 = Finsupp.single j 1 := by
    rw [← (Finsupp.sumFinsuppEquivProdFinsupp).apply_eq_iff_eq, logPartsNp4_sfp_single_inr]
    constructor
    · intro h; rw [← h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; rw [Prod.ext_iff]; exact ⟨h1.symm, h2.symm⟩
  have e2 : logPartsNp4ME eJ n = Finsupp.single (eJ j) 1 ↔
      (Finsupp.sumFinsuppEquivProdFinsupp n).2 = Finsupp.single j 1 := by
    rw [logPartsNp4ME, ← Finsupp.equivMapDomain_single eJ j 1]
    exact (Finsupp.equivCongrLeft eJ).injective.eq_iff
  have e3 : logPartsNp4MYU n u = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp n).1 = 0 ∧ u = 0 := by
    rw [logPartsNp4MYU, Equiv.symm_apply_eq]
    simp [Prod.ext_iff]
  simp only [e1, e2]
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp n).2 = Finsupp.single j 1
  · rw [if_pos h2]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp n).1 = 0
    · rw [if_pos ⟨h1, h2⟩, map_one, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
      simp only [e3, h1, true_and]
    · rw [if_neg (fun h => h1 h.1), map_zero, map_zero, MvPowerSeries.coeff_one]
      simp only [e3, h1, false_and, if_false]
  · rw [if_neg (fun h => h2 h.2), if_neg h2, map_zero, map_zero, map_zero]

private theorem logPartsNp4_sfp_eq_zero {α β : Type*} (n : α ⊕ β →₀ ℕ) :
    n = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp n).1 = 0 ∧
      (Finsupp.sumFinsuppEquivProdFinsupp n).2 = 0 := by
  have h0 : Finsupp.sumFinsuppEquivProdFinsupp (0 : α ⊕ β →₀ ℕ) = (0, 0) := by
    refine Prod.ext ?_ ?_ <;> ext k <;> simp
  rw [← (Finsupp.sumFinsuppEquivProdFinsupp).apply_eq_iff_eq, h0, Prod.ext_iff]

private theorem logPartsNp4_sfp_symm_zero_left {α β : Type*} (u : β →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : α →₀ ℕ), u) =
      Finsupp.embDomain Function.Embedding.inr u := by
  ext (k | k)
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.embDomain_of_notMem_range]
    · rfl
    · rintro ⟨y, hy⟩; cases hy
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    exact (Finsupp.embDomain_apply_self Function.Embedding.inr u k).symm

private theorem logPartsNp4_theta_C (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ) (α : A) :
    logPartsNp4Theta (a := a) eJ φ (MvPolynomial.C α) = solveCoreUEmb (φ α) := by
  refine logPartsNp4_ext eJ fun n u => ?_
  rw [logPartsNp4_coeff_theta, MvPolynomial.coeff_C, solveCoreUEmb, RingHom.comp_apply,
    MvPowerSeries.coeff_C]
  have e2 : logPartsNp4ME eJ n = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp n).2 = 0 := by
    rw [logPartsNp4ME, ← Finsupp.equivMapDomain_zero (f := eJ)]
    exact (Finsupp.equivCongrLeft eJ).injective.eq_iff
  have e0 : ((0 : Fin a ⊕ J →₀ ℕ) = n) ↔ (Finsupp.sumFinsuppEquivProdFinsupp n).1 = 0 ∧
      (Finsupp.sumFinsuppEquivProdFinsupp n).2 = 0 := eq_comm.trans (logPartsNp4_sfp_eq_zero n)
  simp only [e0, e2]
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp n).2 = 0
  · rw [if_pos h2]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp n).1 = 0
    · rw [if_pos ⟨h1, h2⟩, logPartsNp4MYU, h1, logPartsNp4_sfp_symm_zero_left]
      exact (MvPowerSeries.coeff_embDomain_rename Function.Embedding.inr (φ α) u).symm
    · rw [if_neg (fun h => h1 h.1), map_zero, map_zero]
      symm
      refine MvPowerSeries.coeff_rename_eq_zero (R := κ) (⇑(Function.Embedding.inr : Fin b ↪ Fin a ⊕ Fin b)) (φ α) ?_
      rintro ⟨v, hv⟩
      apply h1
      ext k
      have := congrArg (fun m : Fin a ⊕ Fin b →₀ ℕ => m (Sum.inl k)) hv
      simp only [logPartsNp4MYU, Finsupp.sumFinsuppEquivProdFinsupp_symm_inl] at this
      rw [← this, Finsupp.mapDomain_of_notMem_range]
      · rfl
      · rintro ⟨y, hy⟩; cases hy
  · rw [if_neg (fun h => h2 h.2), if_neg h2, map_zero, map_zero, map_zero]

private theorem logPartsNp4_exists_preimage [Fintype J] (eJ : J ≃ Fin t)
    (φ : A ≃+* MvPowerSeries (Fin b) κ) (wt : Fin a ⊕ J → ℕ) (hwt : ∀ v, 0 < wt v) (d : ℕ)
    (Z : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ))
    (hZ : ∀ n u, MvPowerSeries.coeff (logPartsNp4MYU n u) (MvPowerSeries.coeff (logPartsNp4ME eJ n) Z) ≠ 0 →
      ∑ v, n v * wt v = d) :
    ∃ Q : MvPolynomial (Fin a ⊕ J) A, logPartsNp4Theta eJ φ Q = Z := by
  classical
  set c : Fin a ⊕ J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => d
  set Q : MvPolynomial (Fin a ⊕ J) A := ∑ m ∈ Finset.Iic c,
    MvPolynomial.monomial m (MvPowerSeries.coeff m ((logPartsNp4Psi eJ φ).symm Z))
  refine ⟨Q, ?_⟩
  have hQ : (Q : MvPowerSeries (Fin a ⊕ J) A) = (logPartsNp4Psi eJ φ).symm Z := by
    ext m
    rw [MvPolynomial.coeff_coe]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · symm
      apply φ.injective
      rw [map_zero]
      ext u
      rw [map_zero, ← logPartsNp4_coeff_psi', RingEquiv.apply_symm_apply]
      by_contra hne
      have hsum := hZ m u hne
      apply hm
      rw [Finset.mem_Iic]
      intro v
      have hv : m v * wt v ≤ d := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun v => m v * wt v) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)
      have := hwt v
      have hc : c v = d := by simp [c]
      rw [hc]
      nlinarith
  simp only [logPartsNp4Theta, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hQ, RingEquiv.apply_symm_apply]

private theorem logPartsNp4_ME_apply (eJ : J ≃ Fin t) (n : Fin a ⊕ J →₀ ℕ) (k : Fin t) :
    logPartsNp4ME eJ n k = n (Sum.inr (eJ.symm k)) := by
  simp [logPartsNp4ME, Finsupp.equivMapDomain_apply]

private theorem logPartsNp4_MYU_inl (n : Fin a ⊕ J →₀ ℕ) (u : Fin b →₀ ℕ) (j : Fin a) :
    logPartsNp4MYU n u (Sum.inl j) = n (Sum.inl j) := by
  simp [logPartsNp4MYU]

private theorem logPartsNp4_support_fwd (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (P : MvPolynomial (Fin a ⊕ J) A) (mE : Fin t →₀ ℕ) (mYU : Fin a ⊕ Fin b →₀ ℕ)
    (h : MvPowerSeries.coeff mYU (MvPowerSeries.coeff mE (logPartsNp4Theta eJ φ P)) ≠ 0) :
    ∃ n ∈ P.support, (∀ j, mYU (Sum.inl j) = n (Sum.inl j)) ∧
      ∀ k, mE k = n (Sum.inr (eJ.symm k)) := by
  set n : Fin a ⊕ J →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm
    ((Finsupp.sumFinsuppEquivProdFinsupp mYU).1, Finsupp.equivMapDomain eJ.symm mE) with hn
  have h1 : logPartsNp4ME eJ n = mE := by
    ext k; simp [hn, logPartsNp4ME, Finsupp.equivMapDomain_apply]
  have h2 : logPartsNp4MYU (b := b) n (Finsupp.sumFinsuppEquivProdFinsupp mYU).2 = mYU := by
    simp [hn, logPartsNp4MYU]
  rw [← h1, ← h2, logPartsNp4_coeff_theta] at h
  refine ⟨n, ?_, fun j => ?_, fun k => ?_⟩
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero] at h
    exact h rfl
  · rw [← h2, logPartsNp4_MYU_inl]
  · rw [← h1, logPartsNp4_ME_apply]

private theorem logPartsNp4_support_bwd (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (P : MvPolynomial (Fin a ⊕ J) A) (n : Fin a ⊕ J →₀ ℕ) (h : P.coeff n ≠ 0) :
    ∃ u : Fin b →₀ ℕ, MvPowerSeries.coeff (logPartsNp4MYU n u)
      (MvPowerSeries.coeff (logPartsNp4ME eJ n) (logPartsNp4Theta eJ φ P)) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h
  apply φ.injective
  rw [map_zero]
  ext u
  rw [map_zero, ← logPartsNp4_coeff_theta eJ φ P n u]
  exact hall u

private def logPartsNp4Phi0 (φ : A ≃+* MvPowerSeries (Fin b) κ) :
    MvPowerSeries (Fin a) A ≃+* MvPowerSeries (Fin a ⊕ Fin b) κ :=
  (logPartsNp4CoeffEquiv φ).trans ((solveCoreFlat (Fin b) (Fin a) κ).trans
    (MvPowerSeries.renameEquiv κ (Equiv.sumComm (Fin b) (Fin a))).toRingEquiv)

private theorem logPartsNp4_coeff_phi0 (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (P : MvPowerSeries (Fin a) A) (m : Fin a ⊕ Fin b →₀ ℕ) :
    MvPowerSeries.coeff m (logPartsNp4Phi0 φ P) = MvPowerSeries.coeff
      (Finsupp.sumFinsuppEquivProdFinsupp m).2
        (φ (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp m).1 P)) := by
  simp only [logPartsNp4Phi0, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
  rw [logPartsNp4_coeff_renameEquiv, solveCoreFlat_coeff, logPartsNp4_coeff_coeffEquiv]
  have e1 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain
      (Equiv.sumComm (Fin b) (Fin a)).symm m)).1 = (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
    ext k; simp [Finsupp.equivMapDomain_apply]
  have e2 : (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain
      (Equiv.sumComm (Fin b) (Fin a)).symm m)).2 = (Finsupp.sumFinsuppEquivProdFinsupp m).1 := by
    ext k; simp [Finsupp.equivMapDomain_apply]
  rw [e1, e2]

private theorem logPartsNp4_restrict (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (ρ : MvPolynomial (Fin a ⊕ J) A →+* MvPowerSeries (Fin a) A)
    (hC : ∀ α, ρ (MvPolynomial.C α) = MvPowerSeries.C α)
    (hXl : ∀ j, ρ (MvPolynomial.X (Sum.inl j)) = MvPowerSeries.X j)
    (hXr : ∀ j, ρ (MvPolynomial.X (Sum.inr j)) = 0) :
    (MvPowerSeries.constantCoeff).comp (logPartsNp4Theta eJ φ) =
      (logPartsNp4Phi0 φ).toRingHom.comp ρ := by
  classical
  refine MvPolynomial.ringHom_ext (fun α => ?_) (fun v => ?_)
  · simp only [RingHom.comp_apply, logPartsNp4_theta_C, hC, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, solveCoreUEmb, MvPowerSeries.constantCoeff_C]
    ext m
    rw [logPartsNp4_coeff_phi0, MvPowerSeries.coeff_C]
    by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp m).1 = 0
    · rw [if_pos h1]
      have hm : m = Finsupp.embDomain Function.Embedding.inr (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
        rw [← logPartsNp4_sfp_symm_zero_left, ← h1, Prod.mk.eta, Equiv.symm_apply_apply]
      conv_lhs => rw [hm]
      exact MvPowerSeries.coeff_embDomain_rename Function.Embedding.inr (φ α) _
    · rw [if_neg h1, map_zero, map_zero]
      refine MvPowerSeries.coeff_rename_eq_zero (R := κ)
        (⇑(Function.Embedding.inr : Fin b ↪ Fin a ⊕ Fin b)) (φ α) ?_
      rintro ⟨v, hv⟩
      apply h1
      ext k
      rw [Finsupp.fst_sumFinsuppEquivProdFinsupp, ← hv, Finsupp.mapDomain_of_notMem_range]
      · rfl
      · rintro ⟨y, hy⟩; cases hy
  · rcases v with j | j
    · simp only [RingHom.comp_apply, logPartsNp4_theta_X_inl, hXl, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, solveCoreY, MvPowerSeries.constantCoeff_C]
      ext m
      rw [logPartsNp4_coeff_phi0, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      have e1 : m = Finsupp.single (Sum.inl j) 1 ↔
          (Finsupp.sumFinsuppEquivProdFinsupp m).1 = Finsupp.single j 1 ∧
            (Finsupp.sumFinsuppEquivProdFinsupp m).2 = 0 := by
        have hs : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl j : Fin a ⊕ Fin b) 1) =
            (Finsupp.single j 1, 0) := by
          refine Prod.ext ?_ ?_ <;> ext k <;> simp [Finsupp.single_apply]
        rw [← (Finsupp.sumFinsuppEquivProdFinsupp).apply_eq_iff_eq, hs, Prod.ext_iff]
      simp only [e1]
      by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp m).1 = Finsupp.single j 1
      · rw [if_pos h1, map_one, MvPowerSeries.coeff_one]
        simp only [h1, true_and]
      · rw [if_neg h1, map_zero, map_zero, if_neg (fun h => h1 h.1)]
    · simp only [RingHom.comp_apply, logPartsNp4_theta_X_inr, hXr, map_zero,
        MvPowerSeries.constantCoeff_X]

private theorem logPartsNp4_logSystemInv_le {B C : Type u} [CommRing B]
    [CommRing C] {σ τ ι : Type} [Nontrivial (MvPowerSeries σ B)] [Nontrivial (MvPowerSeries τ C)]
    (Ψ : MvPowerSeries σ B ≃+* MvPowerSeries τ C) (G : MonicSystem (MvPowerSeries σ B) ι) :
    logSystemInv g (G.map Ψ.toRingHom) ≤ logSystemInv g G := by
  unfold logSystemInv
  refine le_iInf fun κ' => le_iInf fun hκ => le_iInf fun τ' => le_iInf fun hτ => le_iInf fun Φ => ?_
  have h : ((G.map Ψ.toRingHom).map (Ψ.symm.trans Φ).toRingHom).inv g = (G.map Φ.toRingHom).inv g := by
    rw [MonicSystem.map_map]
    congr 2
    ext z
    simp
  exact le_trans (iInf_le_of_le κ' (iInf_le_of_le hκ (iInf_le_of_le τ' (iInf_le_of_le hτ
    (iInf_le (fun Φ' : MvPowerSeries τ C ≃+* MvPowerSeries τ' κ' =>
      ((G.map Ψ.toRingHom).map Φ'.toRingHom).inv g) (Ψ.symm.trans Φ)))))) h.le

private theorem logPartsNp4_residue {σ : Type*}
    [Nontrivial A] (π : D →+* A) (hπ : Function.Surjective π) (φ : A ≃+* MvPowerSeries σ κ) :
    ((ringChar (ResidueField D) : ℕ) : κ) = 0 ∧ (Infinite (ResidueField D) → Infinite κ) := by
  set ρ : D →+* κ := MvPowerSeries.constantCoeff.comp (φ.toRingHom.comp π) with hρ
  have hsurj : Function.Surjective ρ := by
    intro z
    obtain ⟨d, hd⟩ := hπ (φ.symm (MvPowerSeries.C z))
    exact ⟨d, by simp [hρ, hd]⟩
  have hmax : RingHom.ker ρ = maximalIdeal D := by
    have := RingHom.ker_isMaximal_of_surjective ρ hsurj
    exact IsLocalRing.eq_maximalIdeal this
  have hle : maximalIdeal D ≤ RingHom.ker ρ := hmax.ge
  refine ⟨?_, fun hinf => ?_⟩
  · have hp : ((ringChar (ResidueField D) : ℕ) : D) ∈ maximalIdeal D := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
      exact ringChar.Nat.cast_ringChar
    have := hle hp
    rw [RingHom.mem_ker, map_natCast] at this
    exact this
  · let ι : ResidueField D →+* κ := Ideal.Quotient.lift (maximalIdeal D) ρ (fun d hd => hle hd)
    exact Infinite.of_injective ι ι.injective

private theorem logPartsNp4_weight_eq {ι : Type*} [Fintype ι] (wt : ι → ℕ) (n : ι →₀ ℕ) :
    Finsupp.weight wt n = ∑ v, n v * wt v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype n (fun i c => c • wt i) (fun i => zero_smul ℕ (wt i))]
  simp [smul_eq_mul]

private theorem logPartsNp4_hom_fwd [Fintype J] (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (wY : Fin a → ℕ) (wJ : J → ℕ) (P : MvPolynomial (Fin a ⊕ J) A) (d : ℕ)
    (hP : ∀ n ∈ P.support, ∑ j, n (Sum.inl j) * wY j + ∑ j, n (Sum.inr j) * wJ j = d) :
    solveCoreHomogeneous wY (fun k => wJ (eJ.symm k)) d (logPartsNp4Theta eJ φ P) := by
  intro mE mYU hne
  obtain ⟨n, hn, h1, h2⟩ := logPartsNp4_support_fwd eJ φ P mE mYU hne
  rw [← hP n hn, add_comm]
  simp only [h1, h2]
  congr 1
  exact Equiv.sum_comp eJ.symm (fun j => n (Sum.inr j) * wJ j)

private theorem logPartsNp4_zero_fwd [Fintype J] (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (δ : J → ℤ) (P : MvPolynomial (Fin a ⊕ J) A)
    (hP : ∀ n ∈ P.support, ∑ j, (n (Sum.inr j) : ℤ) * δ j = 0) :
    solveCoreDegreeZero (fun k => δ (eJ.symm k)) (logPartsNp4Theta eJ φ P) := by
  intro mE mYU hne
  obtain ⟨n, hn, -, h2⟩ := logPartsNp4_support_fwd eJ φ P mE mYU hne
  rw [← hP n hn]
  simp only [h2]
  exact Equiv.sum_comp eJ.symm (fun j => (n (Sum.inr j) : ℤ) * δ j)

private theorem logPartsNp4_pull [Fintype J] (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (wY : Fin a → ℕ) (hwY : ∀ j, 0 < wY j) (wJ : J → ℕ) (hwJ : ∀ j, 0 < wJ j) (d : ℕ)
    (Z : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ))
    (hZ : solveCoreHomogeneous wY (fun k => wJ (eJ.symm k)) d Z) :
    ∃ Q : MvPolynomial (Fin a ⊕ J) A, logPartsNp4Theta eJ φ Q = Z := by
  refine logPartsNp4_exists_preimage eJ φ (Sum.elim wY wJ) (by rintro (j | j) <;> simp [hwY, hwJ])
    d Z fun n u hne => ?_
  have h := hZ _ _ hne
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← h, add_comm]
  simp only [logPartsNp4_ME_apply, logPartsNp4_MYU_inl]
  congr 1
  exact (Equiv.sum_comp eJ.symm (fun j => n (Sum.inr j) * wJ j)).symm

private theorem logPartsNp4_props [Fintype J] (eJ : J ≃ Fin t) (φ : A ≃+* MvPowerSeries (Fin b) κ)
    (wY : Fin a → ℕ) (wJ : J → ℕ) {r : ℕ} (δ : Fin r → J → ℤ) (d : ℕ) (Q : MvPolynomial (Fin a ⊕ J) A)
    (hmem : logPartsNp4Theta eJ φ Q ∈ Ideal.span (Set.range MvPowerSeries.X))
    (hhom : solveCoreHomogeneous wY (fun k => wJ (eJ.symm k)) d (logPartsNp4Theta eJ φ Q))
    (hz : ∀ k, solveCoreDegreeZero (fun k' => δ k (eJ.symm k')) (logPartsNp4Theta eJ φ Q)) :
    Q ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr) ∧
      Q.IsWeightedHomogeneous (Sum.elim wY wJ) d ∧
      ∀ k, ∀ n ∈ Q.support, ∑ j, (n (Sum.inr j) : ℤ) * δ k j = 0 := by
  have hcc : MvPowerSeries.constantCoeff (logPartsNp4Theta eJ φ Q) = 0 := by
    have hle : Ideal.span (Set.range (MvPowerSeries.X : Fin t → MvPowerSeries (Fin t)
        (MvPowerSeries (Fin a ⊕ Fin b) κ))) ≤ RingHom.ker MvPowerSeries.constantCoeff := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact MvPowerSeries.constantCoeff_X k
    exact hle hmem
  refine ⟨?_, ?_, ?_⟩
  · rw [MvPolynomial.mem_ideal_span_X_image]
    intro n hn
    obtain ⟨u, hu⟩ := logPartsNp4_support_bwd eJ φ Q n (MvPolynomial.mem_support_iff.1 hn)
    by_contra hall
    push Not at hall
    have hME : logPartsNp4ME eJ n = 0 := by
      ext k
      rw [logPartsNp4_ME_apply]
      exact hall _ ⟨_, rfl⟩
    rw [hME, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hcc, map_zero] at hu
    exact hu rfl
  · intro n hn
    obtain ⟨u, hu⟩ := logPartsNp4_support_bwd eJ φ Q n hn
    have h := hhom _ _ hu
    rw [logPartsNp4_weight_eq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← h, add_comm]
    simp only [logPartsNp4_ME_apply, logPartsNp4_MYU_inl]
    congr 1
    exact (Equiv.sum_comp eJ.symm (fun j => n (Sum.inr j) * wJ j)).symm
  · intro k n hn
    obtain ⟨u, hu⟩ := logPartsNp4_support_bwd eJ φ Q n (MvPolynomial.mem_support_iff.1 hn)
    have h := hz k _ _ hu
    rw [← h]
    simp only [logPartsNp4_ME_apply]
    exact (Equiv.sum_comp eJ.symm (fun j => (n (Sum.inr j) : ℤ) * δ k j)).symm

end SolveConeTransport

theorem logParts_solveCore_cone {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F)
    (hsol : logSystemInv g (F.map (MvPolynomial.coeToMvPowerSeries.ringHom)) ≤ logInv1 D e g)
    (hopt : logSystemInv g (F.map (logConeRestrict x Y e N nY nE)) =
      ENNReal.ofReal (g.psi fun j => (w j : ℝ)))
    (hadm : ∀ i l, 1 ≤ l → l ≤ F.deg →
      ((F.map (logConeRestrict x Y e N nY nE)).f i).coeff (F.deg - l) ∈
        Ideal.span {P | ∃ b : Fin a →₀ ℕ, (l : ℝ) ≤ ∑ j, (b j : ℝ) * (w j : ℝ) ∧
          P = MvPowerSeries.monomial b 1})
    {r : ℕ} (Δ : Fin r → {j : Fin s // 0 < nE j} → ℤ)
    (hΔ : ∀ k i n, ∀ b ∈ ((F.f i).coeff n).support, ∑ j, (b (Sum.inr j) : ℤ) * Δ k j = 0) :
    ∃ (h : Fin a → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (c : Fin m → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)),
      (∀ j, h j ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr) ∧
        (h j).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) (nY j) ∧
        ∀ k, ∀ b ∈ (h j).support, ∑ j', (b (Sum.inr j') : ℤ) * Δ k j' = 0) ∧
      (∀ i, c i ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr) ∧
        (c i).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) N ∧
        ∀ k, ∀ b ∈ (c i).support, ∑ j', (b (Sum.inr j') : ℤ) * Δ k j' = 0) ∧
      ∀ i l, 1 ≤ l → l ≤ F.deg → ∃ P : MvPolynomial (Fin a) (logConeBase x Y e N nY nE),
        P.IsWeightedHomogeneous nY (l * N) ∧
        (Polynomial.taylor (c i) (F.f i)).coeff (F.deg - l) =
          MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inl j) + h j) P := by
  classical
  subst hNg
  obtain ⟨-, κ, hκ, ⟨φ⟩⟩ := logConeBase_equiv hS.toIsLogConeData
  let _ : Field κ := hκ
  have hp : Fact (ringChar (ResidueField D)).Prime := ⟨hS.germ.prime_residueChar⟩
  obtain ⟨hpκ, hinfκ⟩ := logPartsNp4_residue (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective φ
  have : CharP κ (ringChar (ResidueField D)) := (CharP.charP_iff_prime_eq_zero hp.out).2 hpκ
  have : Infinite κ := hinfκ hS.germ.infinite_residueField
  set eJ := Fintype.equivFin {j : Fin s // 0 < nE j} with heJ
  set Θ := logPartsNp4Theta (a := a) eJ φ with hΘ
  obtain ⟨F₀, hF₀, -, hhom₀, -⟩ := logCone_exists_system hS.toIsLogConeData
  have hdeg : F.deg = F₀.deg := hF.deg_eq.trans hF₀.deg_eq.symm
  have hfi : ∀ i, F.f i = F₀.f i := fun i =>
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
      ((hF.map_eq i).trans (hF₀.map_eq i).symm)
  have hhomF : ∀ i l (n : LogConeVar a nE →₀ ℕ), l ≤ F.deg → n ∈ ((F.f i).coeff (F.deg - l)).support →
      ∑ j, n (Sum.inl j) * nY j + ∑ j : {j : Fin s // 0 < nE j}, n (Sum.inr j) * nE j.1 = l * N := by
    intro i l n hl hn
    rw [hfi i, hdeg] at hn
    exact hhom₀ i l n (hdeg ▸ hl) hn

  obtain ⟨n₀, hn₀, hdimn, -⟩ := hS.germ.equidimensional
  have hdim := hS.lift.2.1
  have hn₀' : n₀ = a + f + s := by
    rw [hdimn] at hdim
    exact_mod_cast hdim
  have hcardJ : Fintype.card {j : Fin s // 0 < nE j} =
      (Finset.univ.filter fun j => 0 < nE j).card := Fintype.card_subtype _
  have hsplit : (Finset.univ.filter fun j => 0 < nE j).card +
      (Finset.univ.filter fun j => nE j = 0).card = s := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (fun j => 0 < nE j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    have e1 : (Finset.univ.filter fun j => ¬ 0 < nE j) = (Finset.univ.filter fun j => nE j = 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero]
    rw [← e1]
    exact this
  have hvars : a + Fintype.card {j : Fin s // 0 < nE j} +
      (f + (Finset.univ.filter fun j => nE j = 0).card) ≤ Ng - 1 := by
    omega

  have hw1 : ∀ j, w j ≤ 1 := fun j => (hS.lift.2.2.1 j).2
  have hwnn : ∀ j, (0 : ℝ) ≤ (w j : ℝ) := fun j => by exact_mod_cast (hS.lift.2.2.1 j).1.le
  have hhom : ∀ i l, l ≤ (F.map Θ).deg → solveCoreHomogeneous nY (fun k => nE (eJ.symm k).1) (l * N)
      (((F.map Θ).f i).coeff ((F.map Θ).deg - l)) := by
    intro i l hl
    rw [MonicSystem.map_f, MonicSystem.map_deg, Polynomial.coeff_map]
    exact logPartsNp4_hom_fwd eJ φ nY (fun j => nE j.1) _ _ fun n hn => hhomF i l n hl hn
  have hΔ' : ∀ k i n, solveCoreDegreeZero (fun k' => Δ k (eJ.symm k')) (((F.map Θ).f i).coeff n) := by
    intro k i n
    rw [MonicSystem.map_f, Polynomial.coeff_map]
    exact logPartsNp4_zero_fwd eJ φ (Δ k) _ fun n' hn' => hΔ k i n n' hn'
  have hinv : logSystemInv g (F.map Θ) ≤ ENNReal.ofReal (g.psi fun j => (w j : ℝ)) := by
    have e1 : F.map Θ = (F.map MvPolynomial.coeToMvPowerSeries.ringHom).map
        (logPartsNp4Psi (a := a) eJ φ).toRingHom := by
      rw [MonicSystem.map_map]
      rfl
    rw [e1]
    exact (logPartsNp4_logSystemInv_le g _ _).trans (hsol.trans hS.lift.2.2.2.1.ge)
  have hw0 : ∀ v, 0 ≤ Sum.elim (fun j => (w j : ℝ))
      (fun _ : Fin (f + (Finset.univ.filter fun j => nE j = 0).card) => (0 : ℝ)) v := by
    rintro (j | j)
    · exact hwnn j
    · exact le_rfl
  have hK := logPartsNp4_restrict eJ φ (logConeRestrict x Y e N nY nE)
    (fun α => by simp [logConeRestrict, MvPowerSeries.algebraMap_apply])
    (fun j => by simp [logConeRestrict]) (fun j => by simp [logConeRestrict])
  have hmap : (F.map Θ).map MvPowerSeries.constantCoeff =
      (F.map (logConeRestrict x Y e N nY nE)).map (logPartsNp4Phi0 φ).toRingHom := by
    rw [MonicSystem.map_map, MonicSystem.map_map, hK]
  have hadm' : ((F.map Θ).map MvPowerSeries.constantCoeff).Admissible 0 (Centre.standard _ hw0) := by
    refine ⟨fun v => ?_, fun i l hl hlμ => ?_⟩
    · rcases v with j | j
      · show ((w j : ℚ) : ℝ) ≤ 1
        exact_mod_cast hw1 j
      · show (0 : ℝ) ≤ 1
        exact zero_le_one
    · rw [Pi.zero_apply, Polynomial.taylor_zero,
        Centre.mem_ideal_iff (Centre.standard _ hw0) (φ := AlgEquiv.refl) (fun _ => rfl)]
      intro n hn₁
      have hn : MvPowerSeries.coeff n ((((F.map Θ).map MvPowerSeries.constantCoeff).f i).coeff
          (F.deg - l)) ≠ 0 := hn₁
      rw [MonicSystem.map_f, Polynomial.coeff_map,
        MonicSystem.map_f, Polynomial.coeff_map,
        ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hn
      obtain ⟨n', hn', h1, h2⟩ := logPartsNp4_support_fwd eJ φ _ 0 n hn
      have hw := hhomF i l n' hlμ hn'
      have hz : ∀ j : {j : Fin s // 0 < nE j}, n' (Sum.inr j) = 0 := fun j => by
        have := h2 (eJ j)
        rw [Equiv.symm_apply_apply] at this
        rw [← this]
        rfl
      simp only [hz, zero_mul, Finset.sum_const_zero, add_zero] at hw
      have hN : (0 : ℝ) < N := by exact_mod_cast hS.N_pos
      rw [exponentWeight, Fintype.sum_sum_type]
      simp only [Centre.standard, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
        add_zero, h1]
      have hwj : ∀ j, (w j : ℝ) = (nY j : ℝ) / N := fun j => by
        rw [hS.w_eq j]; push_cast; rfl
      simp only [hwj]
      have hcast : (∑ j, (n' (Sum.inl j) : ℝ) * (nY j : ℝ)) = (l : ℝ) * N := by
        exact_mod_cast hw
      rw [show (∑ j, (n' (Sum.inl j) : ℝ) * ((nY j : ℝ) / N)) =
          (∑ j, (n' (Sum.inl j) : ℝ) * (nY j : ℝ)) / N by
        rw [Finset.sum_div]; congr 1; ext j; ring, hcast]
      rw [mul_div_assoc, div_self hN.ne', mul_one]
  have hoptC : ∃ C : Centre (Fin a ⊕ Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ,
      C.Y = MvPowerSeries.X ∧
      C.w = Sum.elim (fun j => (w j : ℝ)) (fun _ => 0) ∧
      ((F.map Θ).map MvPowerSeries.constantCoeff).IsOptimal g 0 C := by
    refine ⟨Centre.standard _ hw0, rfl, rfl, hadm', ?_⟩
    have h1 := MonicSystem.inv_le _ g hadm'
    have hpsi : g.psi (Sum.elim (fun j => (w j : ℝ))
        (0 : Fin (f + (Finset.univ.filter fun j => nE j = 0).card) → ℝ)) =
        g.psi fun j => (w j : ℝ) :=
      g.psi_sum_elim_zero hwnn (by simp only [Fintype.card_fin]; omega)
    have h2 : ENNReal.ofReal (g.psi fun j => (w j : ℝ)) ≤
        ((F.map Θ).map MvPowerSeries.constantCoeff).inv g := by
      rw [← hopt, hmap]
      exact iInf_le_of_le κ (iInf_le_of_le hκ (iInf_le_of_le
        (Fin a ⊕ Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) (iInf_le_of_le inferInstance
          (iInf_le (fun Φ : MvPowerSeries (Fin a) (logConeBase x Y e N nY nE) ≃+*
              MvPowerSeries (Fin a ⊕ Fin (f + (Finset.univ.filter fun j => nE j = 0).card)) κ =>
            ((F.map (logConeRestrict x Y e N nY nE)).map Φ.toRingHom).inv g) (logPartsNp4Phi0 φ)))))
    refine le_antisymm ?_ h1
    simp only [Centre.standard]
    exact (congrArg ENNReal.ofReal hpsi).le.trans h2
  obtain ⟨h', c', hh', hc', hP'⟩ := logSolveCore (p := ringChar (ResidueField D)) g hg hvars nY
    hS.nY_pos (fun k => nE (eJ.symm k).1) (fun k => (eJ.symm k).2) N hS.N_pos w hS.w_eq hw1
    (F.map Θ) hhom hoptC hinv (fun k k' => Δ k (eJ.symm k')) hΔ'
  choose hQ hQeq using fun j => logPartsNp4_pull eJ φ nY hS.nY_pos (fun j => nE j.1)
    (fun j => j.2) (nY j) (h' j) (hh' j).2.1
  choose cQ cQeq using fun i => logPartsNp4_pull eJ φ nY hS.nY_pos (fun j => nE j.1)
    (fun j => j.2) N (c' i) (hc' i).2.1
  refine ⟨hQ, cQ, fun j => ?_, fun i => ?_, fun i l hl hlμ => ?_⟩
  · refine logPartsNp4_props eJ φ nY (fun j => nE j.1) Δ (nY j) (hQ j) ?_ ?_ ?_
    · rw [hQeq j]; exact (hh' j).1
    · rw [hQeq j]; exact (hh' j).2.1
    · rw [hQeq j]; exact (hh' j).2.2
  · refine logPartsNp4_props eJ φ nY (fun j => nE j.1) Δ N (cQ i) ?_ ?_ ?_
    · rw [cQeq i]; exact (hc' i).1
    · rw [cQeq i]; exact (hc' i).2.1
    · rw [cQeq i]; exact (hc' i).2.2
  · obtain ⟨P', hP'hom, hP'eq⟩ := hP' i l hl hlμ
    refine ⟨P'.map φ.symm.toRingHom, fun n hn => hP'hom ?_, ?_⟩
    · rw [MvPolynomial.coeff_map] at hn
      intro h0
      rw [h0, map_zero] at hn
      exact hn rfl
    · apply logPartsNp4_theta_injective eJ φ
      have lhs : Θ ((Polynomial.taylor (cQ i) (F.f i)).coeff (F.deg - l)) =
          (Polynomial.taylor (c' i) ((F.map Θ).f i)).coeff ((F.map Θ).deg - l) := by
        rw [← Polynomial.coeff_map, Polynomial.map_taylor, cQeq i]
        rfl
      have rhs : Θ (MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inl j) + hQ j)
          (P'.map φ.symm.toRingHom)) =
          MvPolynomial.eval₂ solveCoreUEmb (fun j => solveCoreY j + h' j) P' := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
        congr 1
        · ext α
          simp [hΘ, MvPolynomial.algebraMap_eq, logPartsNp4_theta_C]
        · funext j
          simp only [Function.comp_apply, map_add, hΘ, logPartsNp4_theta_X_inl, ← hQeq j]
      rw [lhs, rhs]
      exact hP'eq

section SolveLiftParts

private theorem logPartsNp4_sum_dite {M : Type*} [AddCommMonoid M] (nE : Fin s → ℕ)
    (F : Fin s → M) (hF : ∀ j, ¬ 0 < nE j → F j = 0) :
    ∑ j, F j = ∑ j : {j : Fin s // 0 < nE j}, F j.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < nE j) F]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun j : {j : Fin s // ¬ 0 < nE j} => F j.1)
    (fun j _ => hF j.1 j.2), add_zero]

private theorem logPartsNp4_prod_dite {M : Type*} [CommMonoid M] (nE : Fin s → ℕ)
    (F : Fin s → M) (hF : ∀ j, ¬ 0 < nE j → F j = 1) :
    ∏ j, F j = ∏ j : {j : Fin s // 0 < nE j}, F j.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => 0 < nE j) F]
  rw [Finset.prod_eq_one (s := Finset.univ) (f := fun j : {j : Fin s // ¬ 0 < nE j} => F j.1)
    (fun j _ => hF j.1 j.2), mul_one]

private theorem logPartsNp4_gamma_sum {nE : Fin s → ℕ} (b : LogConeVar a nE →₀ ℕ) :
    ∑ j, (if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0) * nE j =
      ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 := by
  rw [logPartsNp4_sum_dite nE _ (fun j hj => by rw [dif_neg hj, zero_mul])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos j.2]

private theorem logPartsNp4_lift_mem {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (σ : logConeBase x Y e N nY nE → D) (d : ℕ)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hP : P.IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) d) :
    logPartsLift x Y e σ P ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) ((d : ℝ) / N) := by
  refine Ideal.sum_mem _ fun b hb => ?_
  have hwt := hP (MvPolynomial.mem_support_iff.1 hb)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_sum_type] at hwt
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hwt
  rw [mul_assoc]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, fun j => b (Sum.inl j),
    fun j => if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0, ?_, by simp⟩)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) = (∑ j, (b (Sum.inl j) * nY j : ℕ) : ℝ) / N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw j]
    push_cast
    ring
  have h2 : ∑ j, ((if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0 : ℕ) : ℝ) * ((nE j : ℝ) / N) =
      (((∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 : ℕ)) : ℝ) / N := by
    rw [← logPartsNp4_gamma_sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_mul]
    ring
  rw [h1, h2]
  simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add]
  rw [← add_div]
  apply le_of_eq
  congr 1
  exact_mod_cast hwt.symm

private theorem logPartsNp4_mono_mul (k k' : ℕ) (h h' : D) :
    Laurent.monomial (fun _ => -(k : ℤ)) h * Laurent.monomial (fun _ => -(k' : ℤ)) h' =
      Laurent.monomial (fun _ : Fin 1 => -((k + k' : ℕ) : ℤ)) (h * h') := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_mul_single]
  congr 1
  funext i
  simp
  ring

private theorem logPartsNp4_mono_zero_exp (d : D) :
    algebraMap D (Laurent D 1) d = Laurent.monomial (fun _ : Fin 1 => -((0 : ℕ) : ℤ)) d := by
  simp only [Laurent.monomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  congr 1

private theorem logPartsNp4_mono_pow (k n : ℕ) (h : D) :
    Laurent.monomial (fun _ => -(k : ℤ)) h ^ n =
      Laurent.monomial (fun _ : Fin 1 => -((n * k : ℕ) : ℤ)) (h ^ n) := by
  simp only [Laurent.monomial, AddMonoidAlgebra.single_pow]
  congr 1
  funext i
  simp

private theorem logPartsNp4_mono_prod {ι : Type*} (S : Finset ι) (k : ι → ℕ) (h : ι → D) :
    ∏ i ∈ S, Laurent.monomial (fun _ => -(k i : ℤ)) (h i) =
      Laurent.monomial (fun _ : Fin 1 => -((∑ i ∈ S, k i : ℕ) : ℤ)) (∏ i ∈ S, h i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [← map_one (algebraMap D (Laurent D 1)), logPartsNp4_mono_zero_exp]
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, ih,
      logPartsNp4_mono_mul]

private theorem logPartsNp4_mono_sum {ι : Type*} (S : Finset ι) (l : Fin 1 → ℤ) (t : ι → D) :
    ∑ i ∈ S, Laurent.monomial l (t i) = Laurent.monomial l (∑ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Laurent.monomial]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih]
    exact (AddMonoidAlgebra.single_add _ _ _).symm

private def logPartsNp4Vtx {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (x : Fin m → D) (Y : Fin a → D)
    (e : Fin s → D) (σ : logConeBase x Y e N nY nE → D)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :
    logVertexAlgebra x Y e N nY nE :=
  ∑ b ∈ P.support, algebraMap D _ (σ (P.coeff b)) *
    (∏ j, logVertexY x Y e N nY nE j ^ b (Sum.inl j)) *
    ∏ j, logVertexE x Y e N nY nE j ^ (if h : 0 < nE j then b (Sum.inr ⟨j, h⟩) else 0)

private theorem logPartsNp4_vtx_coe {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (σ : logConeBase x Y e N nY nE → D) (d : ℕ)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hP : P.IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) d) :
    ((logPartsNp4Vtx x Y e σ P : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -(d : ℤ)) (logPartsLift x Y e σ P) := by
  rw [logPartsLift, ← logPartsNp4_mono_sum, logPartsNp4Vtx]
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwt := hP (MvPolynomial.mem_support_iff.1 hb)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_sum_type] at hwt
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hwt
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow]
  have hY : ∀ j, ((logVertexY x Y e N nY nE j : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j) := fun j => rfl
  have hE : ∀ j, ((logVertexE x Y e N nY nE j : logVertexAlgebra x Y e N nY nE) : Laurent D 1) =
      Laurent.monomial (fun _ => -(nE j : ℤ)) (e j) := fun j => rfl
  simp only [hY, hE, logPartsNp4_mono_pow]
  rw [logPartsNp4_mono_prod, logPartsNp4_mono_prod, logPartsNp4_mono_zero_exp,
    logPartsNp4_mono_mul, logPartsNp4_mono_mul]
  congr 2
  funext i
  rw [← hwt, ← logPartsNp4_gamma_sum]
  push_cast
  ring

private theorem logPartsNp4_vtx_mk {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (σ : logConeBase x Y e N nY nE → D) (hσ : ∀ β, Ideal.Quotient.mk _ (σ β) = β)
    (P : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) :
    Ideal.Quotient.mk (Ideal.span {logVertexT x Y e N nY nE}) (logPartsNp4Vtx x Y e σ P) =
      logConeMap x Y e N nY nE P := by
  rw [logConeMap, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', logPartsNp4Vtx, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, map_mul, Ideal.Quotient.mk_algebraMap, map_prod, map_prod,
    Fintype.prod_sum_type]
  simp only [map_pow]
  rw [mul_assoc]
  congr 1
  · rw [← RingHom.kerLift_mk, hσ]
  · congr 1
    rw [logPartsNp4_prod_dite nE _ (fun j hj => by rw [dif_neg hj, pow_zero])]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [dif_pos j.2]
    rfl

private theorem logPartsNp4_inj_of_surj {R : Type*} [CommRing R] [IsNoetherianRing R] (θ : R →+* R)
    (hs : Function.Surjective θ) : Function.Injective θ := by
  let I : ℕ →o Submodule R R := ⟨fun n => RingHom.ker (θ ^ n), fun n k hnk z hz => by
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    rw [add_comm, pow_add, RingHom.mul_def, RingHom.comp_apply, hz, map_zero]⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).mpr inferInstance I
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hsn : Function.Surjective (θ ^ n) := by
    rw [RingHom.coe_pow]; exact hs.iterate n
  obtain ⟨y, rfl⟩ := hsn z
  have hy : y ∈ I (n + 1) := by
    show y ∈ RingHom.ker (θ ^ (n + 1))
    rw [RingHom.mem_ker, pow_succ', RingHom.mul_def, RingHom.comp_apply, hz]
  rw [← hn (n + 1) (by omega)] at hy
  exact hy

private def logPartsNp4Sub {A : Type*} [CommRing A] {J : Type} (h : Fin a → MvPolynomial (Fin a ⊕ J) A) :
    MvPolynomial (Fin a ⊕ J) A →ₐ[A] MvPolynomial (Fin a ⊕ J) A :=
  MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.X (Sum.inl j) + h j)
    (fun j => MvPolynomial.X (Sum.inr j)))

private theorem logPartsNp4_sub_surj {A : Type*} [CommRing A] {J : Type} [Fintype J]
    (h : Fin a → MvPolynomial (Fin a ⊕ J) A) (nY : Fin a → ℕ) (nJ : J → ℕ) (hnJ : ∀ j, 0 < nJ j)
    (hh : ∀ j, h j ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr) ∧
      (h j).IsWeightedHomogeneous (Sum.elim nY nJ) (nY j)) :
    Function.Surjective (logPartsNp4Sub h) := by
  classical
  have hC : ∀ c : A, MvPolynomial.C c ∈ (logPartsNp4Sub h).range :=
    fun c => ⟨MvPolynomial.C c, by simp [logPartsNp4Sub]⟩
  have hXr : ∀ j, MvPolynomial.X (Sum.inr j) ∈ (logPartsNp4Sub h).range :=
    fun j => ⟨MvPolynomial.X (Sum.inr j), by simp [logPartsNp4Sub]⟩
  have key : ∀ d j, nY j = d → MvPolynomial.X (Sum.inl j) ∈ (logPartsNp4Sub h).range := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro j hj
      have hmem : h j ∈ (logPartsNp4Sub h).range := by
        rw [(h j).as_sum]
        refine Subalgebra.sum_mem _ fun n hn => ?_
        rw [MvPolynomial.monomial_eq]
        refine Subalgebra.mul_mem _ (hC _) (Subalgebra.prod_mem _ fun v hv => Subalgebra.pow_mem _ ?_ _)
        rcases v with k | k
        · have hwt := (hh j).2 (MvPolynomial.mem_support_iff.1 hn)
          obtain ⟨i, ⟨k', rfl⟩, hi⟩ := MvPolynomial.mem_ideal_span_X_image.1 (hh j).1 n hn
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp),
            Fintype.sum_sum_type] at hwt
          simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hwt
          have h1 : n (Sum.inl k) * nY k ≤ ∑ k, n (Sum.inl k) * nY k :=
            Finset.single_le_sum (f := fun k => n (Sum.inl k) * nY k) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ k)
          have h2 : n (Sum.inr k') * nJ k' ≤ ∑ k, n (Sum.inr k) * nJ k :=
            Finset.single_le_sum (f := fun k => n (Sum.inr k) * nJ k) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ k')
          have h3 : 0 < n (Sum.inr k') * nJ k' := Nat.mul_pos (Nat.pos_of_ne_zero hi) (hnJ k')
          have h4 : 1 ≤ n (Sum.inl k) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
          have h5 : nY k ≤ n (Sum.inl k) * nY k := Nat.le_mul_of_pos_left _ h4
          exact ih (nY k) (by omega) k rfl
        · exact hXr k
      have : MvPolynomial.X (Sum.inl j) = logPartsNp4Sub h (MvPolynomial.X (Sum.inl j)) - h j := by
        simp [logPartsNp4Sub]
      rw [this]
      exact Subalgebra.sub_mem _ ⟨_, rfl⟩ hmem
  suffices hall : ∀ p, p ∈ (logPartsNp4Sub h).range from
    fun p => (AlgHom.mem_range _).1 (hall p)
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact hC c
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp =>
    refine Subalgebra.mul_mem _ hp ?_
    rcases v with j | j
    · exact key _ j rfl
    · exact hXr j

private theorem logPartsNp4_rename_mem {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ} (hN : 0 < N)
    (hw : ∀ j, w j = (nY j : ℚ) / N) (ε' : Fin s → ℝ) (l : ℕ)
    (Q : MvPolynomial (Fin a) (logConeBase x Y e N nY nE)) (hQ : Q.IsWeightedHomogeneous nY (l * N)) :
    MvPolynomial.rename Sum.inl Q ∈ logTermSpan x Y e w N nY nE ε' l := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hwt := hQ (MvPolynomial.mem_support_iff.1 hb)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)] at hwt
  simp only [smul_eq_mul] at hwt
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsum : ∑ j, (b j : ℝ) * (w j : ℝ) = l := by
    have : ∑ j, (b j : ℝ) * (w j : ℝ) = ((∑ j, b j * nY j : ℕ) : ℝ) / N := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw j, Nat.cast_mul]
      push_cast
      ring
    rw [this, hwt]
    push_cast
    field_simp
  have hmono : MvPolynomial.rename Sum.inl (MvPolynomial.monomial b (Q.coeff b)) =
      Q.coeff b • (MvPolynomial.C (∏ j ∈ Finset.univ.filter (fun j => nE j = 0),
        Ideal.Quotient.mk _ (e j) ^ (0 : Fin s → ℕ) j) *
        (∏ j, MvPolynomial.X (Sum.inl j) ^ b j) *
        ∏ j : {j : Fin s // 0 < nE j}, MvPolynomial.X (Sum.inr j) ^ (0 : Fin s → ℕ) j.1 :
          MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) := by
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, map_one, one_mul, mul_one]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.rename_C, MvPolynomial.smul_eq_C_mul,
      Finsupp.prod_fintype _ _ (fun i => by simp), map_prod]
    simp only [map_pow, MvPolynomial.rename_X]
  rw [hmono]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => b j, 0, ?_, ?_, rfl⟩)
  · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact hsum
  · simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact hsum.ge

private theorem logPartsNp4_cone_shift {A A' G G' : Type u} [CommRing A] [IsDomain A] [CommRing A']
    [IsDomain A'] [CommRing G] [CommRing G'] {V ι : Type}
    (β : MvPolynomial V A' ≃+* MvPolynomial V A) (γ0 : G' ≃+* G) (φ : MvPolynomial V A →+* G)
    (φ' : MvPolynomial V A' →+* G') (hcomp : ∀ p, γ0 (φ' p) = φ (β p))
    (X : ι → G) (X' : ι → G') (c : ι → MvPolynomial V A) (hX : ∀ i, γ0 (X' i) = X i - φ (c i))
    (F : MonicSystem (MvPolynomial V A) ι)
    (hdeg : F.deg = (letI := φ.toModule; genericRank (MvPolynomial V A) G))
    (hmap : ∀ i, (F.f i).map (algebraMap _ (FractionRing (MvPolynomial V A))) =
      optimalParts_np2_cp φ (X i)) :
    ∃ F' : MonicSystem (MvPolynomial V A') ι,
      F'.deg = (letI := φ'.toModule; genericRank (MvPolynomial V A') G') ∧
      (∀ i, (F'.f i).map (algebraMap _ (FractionRing (MvPolynomial V A'))) =
        optimalParts_np2_cp φ' (X' i)) ∧
      F'.deg = F.deg ∧
      ∀ i k, β ((F'.f i).coeff k) = (Polynomial.taylor (c i) (F.f i)).coeff k := by
  let algP' : Algebra (MvPolynomial V A') G' := φ'.toAlgebra
  let algP : Algebra (MvPolynomial V A) G := φ.toAlgebra
  have hc : ∀ r, γ0 (algebraMap (MvPolynomial V A') G' r) =
      algebraMap (MvPolynomial V A) G (β r) := hcomp
  have hrank := optimalParts_np2_rank_eq β γ0 hc
  have hfin := optimalParts_np2_finite_iff β γ0 hc
  have hιF : ∀ p, (IsFractionRing.ringEquivOfRingEquiv β :
      FractionRing (MvPolynomial V A') ≃+* FractionRing (MvPolynomial V A))
      (algebraMap _ _ p) = algebraMap _ _ (β p) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap β
  let Fs : MonicSystem (MvPolynomial V A) ι :=
    { deg := F.deg
      f := fun i => Polynomial.taylor (c i) (F.f i)
      monic := fun i => by
        unfold Polynomial.Monic
        rw [Polynomial.leadingCoeff_taylor]
        exact F.monic i
      natDegree_eq := fun i => by rw [Polynomial.natDegree_taylor, F.natDegree_eq]
      deg_pos := F.deg_pos }
  refine ⟨Fs.map (β.symm : MvPolynomial V A →+* MvPolynomial V A'), ?_, ?_, rfl, ?_⟩
  · show F.deg = _
    rw [hdeg]
    exact hrank.symm
  · intro i
    have hF'map : ((Polynomial.taylor (c i) (F.f i)).map (β.symm : MvPolynomial V A →+* MvPolynomial V A')).map
        (algebraMap _ (FractionRing (MvPolynomial V A'))) =
        ((Polynomial.taylor (c i) (F.f i)).map (algebraMap _ (FractionRing (MvPolynomial V A)))).map
          (IsFractionRing.ringEquivOfRingEquiv β :
            FractionRing (MvPolynomial V A') ≃+* FractionRing (MvPolynomial V A)).symm.toRingHom := by
      simp only [Polynomial.map_map]
      congr 1
      refine RingHom.ext fun p => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [eq_comm, RingEquiv.symm_apply_eq, hιF, RingEquiv.apply_symm_apply]
    show ((Polynomial.taylor (c i) (F.f i)).map
      (β.symm : MvPolynomial V A →+* MvPolynomial V A')).map _ = _
    rw [hF'map, Polynomial.map_taylor, hmap]
    unfold optimalParts_np2_cp
    by_cases hfinP : Module.Finite (MvPolynomial V A) G
    · have hfinP' := hfin.2 hfinP
      have key := optimalParts_np2_charpoly β γ0 hc (X' i)
      rw [hX i] at key
      have hsh := LocalInvariant.admissibleFacts_genericCharpoly_sub (R := MvPolynomial V A) (E := G)
        (X i) (c i)
      rw [dif_pos hfinP, dif_pos hfinP', ← hsh]
      change _ = genericCharpoly (MvPolynomial V A') G' (X' i)
      rw [show X i - algebraMap (MvPolynomial V A) G (c i) = X i - φ (c i) from rfl, ← key,
        Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id]
    · have hfinP' := (not_congr hfin).2 hfinP
      rw [dif_neg hfinP, dif_neg hfinP', Polynomial.taylor_one, Polynomial.map_C, map_one,
        Polynomial.C_1]
  · intro i k
    show β (((Polynomial.taylor (c i) (F.f i)).map
      (β.symm : MvPolynomial V A →+* MvPolynomial V A')).coeff k) = _
    rw [Polynomial.coeff_map]
    exact β.apply_symm_apply _

private theorem logPartsNp4_transport {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    (h : Fin a → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (c : Fin m → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hh : ∀ j, (h j).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) (nY j))
    (hc : ∀ i, (c i).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) N)
    (σ : logConeBase x Y e N nY nE → D) (hσ : ∀ β, Ideal.Quotient.mk _ (σ β) = β)
    {x' : Fin m → D} {Y' : Fin a → D}
    (hx' : ∀ i, x' i = x i - logPartsLift x Y e σ (c i))
    (hY' : ∀ j, Y' j = Y j + logPartsLift x Y e σ (h j))
    (hFF : ∀ r, logFiltration (e := e) x' Y' w (fun j => (nE j : ℝ) / N) r =
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r) :
    ∃ (γ0 : logGr x' Y' e N nY nE ≃+* logGr x Y e N nY nE)
      (α : logConeBase x' Y' e N nY nE ≃+* logConeBase x Y e N nY nE),
      (∀ i, γ0 (logConeX x' Y' e N nY nE i) =
        logConeX x Y e N nY nE i - logConeMap x Y e N nY nE (c i)) ∧
      ∀ p, γ0 (logConeMap x' Y' e N nY nE p) =
        logConeMap x Y e N nY nE (logPartsNp4Sub h (MvPolynomial.map (α : _ →+* _) p)) := by
  classical
  have hN := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hwR : ∀ j, ((nY j : ℕ) : ℝ) / N = (w j : ℝ) := fun j => by
    rw [hS.w_eq j]; push_cast; ring
  have hx'F : ∀ i, x' i ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) 1 := fun i => by
    have := logPartsNp4_lift_mem hN hS.w_eq σ N (c i) (hc i)
    rw [div_self hNr.ne'] at this
    rw [hx' i]
    exact sub_mem (optimalParts_np2_x_mem x Y w _ i) this
  have hY'F : ∀ j, Y' j ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w j) := fun j => by
    have := logPartsNp4_lift_mem hN hS.w_eq σ (nY j) (h j) (hh j)
    rw [hwR j] at this
    rw [hY' j]
    exact add_mem (optimalParts_np2_Y_mem x Y w _ j) this
  have hV : logVertexAlgebra x' Y' e N nY nE = logVertexAlgebra x Y e N nY nE := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro z (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
      · exact optimalParts_np2_vertex_mem x Y w hN nY nE hS.w_eq (hx'F i) (k := N) (by simp)
      · exact optimalParts_np2_vertex_mem x Y w hN nY nE hS.w_eq (hY'F j) (k := nY j)
          (by rw [optimalParts_np2_wN hS j])
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    · refine Algebra.adjoin_le ?_
      rintro z (((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))
      · exact optimalParts_np2_vertex_mem x' Y' w hN nY nE hS.w_eq
          (by rw [hFF]; exact optimalParts_np2_x_mem x Y w _ i) (k := N) (by simp)
      · exact optimalParts_np2_vertex_mem x' Y' w hN nY nE hS.w_eq
          (by rw [hFF]; exact optimalParts_np2_Y_mem x Y w _ j) (k := nY j)
          (by rw [optimalParts_np2_wN hS j])
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  let σV : logVertexAlgebra x' Y' e N nY nE ≃ₐ[D] logVertexAlgebra x Y e N nY nE :=
    Subalgebra.equivOfEq _ _ hV
  let γ0 : logGr x' Y' e N nY nE ≃+* logGr x Y e N nY nE :=
    Ideal.quotientEquiv _ _ σV.toRingEquiv (by
      rw [Ideal.map_span, Set.image_singleton]
      congr 2)
  have hγmk : ∀ z, γ0 (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (σV z) := fun z =>
    Ideal.quotientEquiv_mk _ _ _ _ z
  have hγalg : ∀ d : D, γ0 (algebraMap D (logGr x' Y' e N nY nE) d) =
      algebraMap D (logGr x Y e N nY nE) d := by
    intro d
    show γ0 (Ideal.Quotient.mk _ (algebraMap D _ d)) = Ideal.Quotient.mk _ (algebraMap D _ d)
    rw [hγmk]
    congr 1
  have hK : RingHom.ker (algebraMap D (logGr x' Y' e N nY nE)) =
      RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
    ext d
    simp only [RingHom.mem_ker]
    rw [← hγalg, map_eq_zero_iff _ γ0.injective]
  let α : logConeBase x' Y' e N nY nE ≃+* logConeBase x Y e N nY nE := Ideal.quotEquivOfEq hK
  refine ⟨γ0, α, fun i => ?_, ?_⟩
  · rw [logConeX, hγmk]
    have hσx : σV (logVertexX x' Y' e N nY nE i) =
        logVertexX x Y e N nY nE i - logPartsNp4Vtx x Y e σ (c i) := by
      apply Subtype.ext
      rw [Subalgebra.coe_sub, logPartsNp4_vtx_coe σ N (c i) (hc i)]
      show Laurent.monomial (fun _ => -(N : ℤ)) (x' i) =
        Laurent.monomial (fun _ => -(N : ℤ)) (x i) -
          Laurent.monomial (fun _ => -(N : ℤ)) (logPartsLift x Y e σ (c i))
      rw [hx' i]
      exact AddMonoidAlgebra.single_sub _ _ _
    rw [hσx, map_sub, logPartsNp4_vtx_mk σ hσ]
    rfl
  · have hGl : ∀ j, γ0 (logConeGen x' Y' e N nY nE (Sum.inl j)) =
        logConeGen x Y e N nY nE (Sum.inl j) + logConeMap x Y e N nY nE (h j) := by
      intro j
      rw [logConeGen, logConeGen, hγmk]
      have hσy : σV (logVertexY x' Y' e N nY nE j) =
          logVertexY x Y e N nY nE j + logPartsNp4Vtx x Y e σ (h j) := by
        apply Subtype.ext
        rw [Subalgebra.coe_add, logPartsNp4_vtx_coe σ (nY j) (h j) (hh j)]
        show Laurent.monomial (fun _ => -(nY j : ℤ)) (Y' j) =
          Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j) +
            Laurent.monomial (fun _ => -(nY j : ℤ)) (logPartsLift x Y e σ (h j))
        rw [hY' j]
        exact AddMonoidAlgebra.single_add _ _ _
      rw [hσy, map_add, logPartsNp4_vtx_mk σ hσ]
    have hGr : ∀ j, γ0 (logConeGen x' Y' e N nY nE (Sum.inr j)) =
        logConeGen x Y e N nY nE (Sum.inr j) := by
      intro j
      rw [logConeGen, logConeGen, hγmk]
      rfl
    have : γ0.toRingHom.comp (logConeMap x' Y' e N nY nE) =
        (logConeMap x Y e N nY nE).comp ((logPartsNp4Sub h).toRingHom.comp
          (MvPolynomial.map (α : _ →+* _))) := by
      apply MvPolynomial.ringHom_ext
      · intro cb
        obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective cb
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, logPartsNp4Sub,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        simp only [logConeMap, MvPolynomial.eval₂Hom_C]
        rw [RingHom.kerLift_mk, hγalg]
        exact (RingHom.kerLift_mk _ d).symm
      · intro v
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, logPartsNp4Sub,
          MvPolynomial.aeval_X]
        rcases v with j | j
        · simp only [Sum.elim_inl, RingHom.map_add]
          simp only [logConeMap, MvPolynomial.eval₂Hom_X'] at hGl ⊢
          exact hGl j
        · simp only [Sum.elim_inr]
          simp only [logConeMap, MvPolynomial.eval₂Hom_X']
          exact hGr j
    exact fun p => RingHom.congr_fun this p

private theorem logPartsNp4_cone_solved {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F)
    (h : Fin a → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (c : Fin m → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hh : ∀ j, h j ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr) ∧
      (h j).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) (nY j))
    (hc : ∀ i, (c i).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) N)
    (hP : ∀ i l, 1 ≤ l → l ≤ F.deg → ∃ P : MvPolynomial (Fin a) (logConeBase x Y e N nY nE),
      P.IsWeightedHomogeneous nY (l * N) ∧
      (Polynomial.taylor (c i) (F.f i)).coeff (F.deg - l) =
        MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inl j) + h j) P)
    (σ : logConeBase x Y e N nY nE → D) (hσ : ∀ β, Ideal.Quotient.mk _ (σ β) = β)
    {x' : Fin m → D} {Y' : Fin a → D}
    (hx' : ∀ i, x' i = x i - logPartsLift x Y e σ (c i))
    (hY' : ∀ j, Y' j = Y j + logPartsLift x Y e σ (h j))
    (hFF : ∀ r, logFiltration (e := e) x' Y' w (fun j => (nE j : ℝ) / N) r =
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) r)
    [IsDomain (logConeBase x' Y' e N nY nE)] :
    ∃ F' : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x' Y' e N nY nE)) (Fin m),
      IsLogConeSystem x' Y' e N nY nE F' ∧ ∀ (ε' : Fin s → ℝ) i l, 1 ≤ l → l ≤ F'.deg →
        (F'.f i).coeff (F'.deg - l) ∈ logTermSpan x' Y' e w N nY nE ε' l := by
  classical
  obtain ⟨γ0, α, hX, hcomp0⟩ := logPartsNp4_transport g hS h c (fun j => (hh j).2) hc σ hσ hx' hY'
    hFF
  have hnoeth : IsNoetherianRing (logConeBase x Y e N nY nE) := by
    have := hS.germ.isNoetherianRing
    infer_instance
  have hsurj := logPartsNp4_sub_surj h nY (fun j => nE j.1) (fun j => j.2) hh
  have hinj := logPartsNp4_inj_of_surj (logPartsNp4Sub h).toRingHom hsurj
  let θE := RingEquiv.ofBijective (logPartsNp4Sub h).toRingHom ⟨hinj, hsurj⟩
  let β := (MvPolynomial.mapEquiv (LogConeVar a nE) α).trans θE
  obtain ⟨F', h1, h2, h3, h4⟩ := logPartsNp4_cone_shift β γ0 (logConeMap x Y e N nY nE)
    (logConeMap x' Y' e N nY nE) hcomp0 (logConeX x Y e N nY nE)
    (logConeX x' Y' e N nY nE) c hX F hF.deg_eq hF.map_eq
  refine ⟨F', ⟨h1, h2⟩, fun ε' i l hl hlμ => ?_⟩
  obtain ⟨P, hPhom, hPeq⟩ := hP i l hl (h3 ▸ hlμ)
  have hmm := (MvPolynomial.mapEquiv (Fin a) α).apply_symm_apply P
  rw [MvPolynomial.mapEquiv_apply] at hmm
  have hcoef : (F'.f i).coeff (F'.deg - l) =
      MvPolynomial.rename Sum.inl ((MvPolynomial.mapEquiv (Fin a) α).symm P) := by
    apply β.injective
    rw [h4, h3, hPeq]
    show _ = logPartsNp4Sub h (MvPolynomial.map (α : _ →+* _)
      (MvPolynomial.rename Sum.inl ((MvPolynomial.mapEquiv (Fin a) α).symm P)))
    rw [MvPolynomial.map_rename, hmm, logPartsNp4Sub, MvPolynomial.aeval_rename]
    rfl
  rw [hcoef]
  refine logPartsNp4_rename_mem hS.N_pos hS.w_eq _ l _ fun n hn => hPhom ?_
  rw [MvPolynomial.mapEquiv_symm, MvPolynomial.mapEquiv_apply, MvPolynomial.coeff_map] at hn
  intro h0'
  rw [h0', map_zero] at hn
  exact hn rfl

end SolveLiftParts

theorem logParts_solve_lift {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    [IsDomain (logConeBase x Y e N nY nE)]
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F)
    (h : Fin a → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (c : Fin m → MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hh : ∀ j, h j ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr) ∧
      (h j).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) (nY j))
    (hc : ∀ i, c i ∈ Ideal.span (MvPolynomial.X '' Set.range Sum.inr) ∧
      (c i).IsWeightedHomogeneous (Sum.elim nY fun j' => nE j'.1) N)
    (hP : ∀ i l, 1 ≤ l → l ≤ F.deg → ∃ P : MvPolynomial (Fin a) (logConeBase x Y e N nY nE),
      P.IsWeightedHomogeneous nY (l * N) ∧
      (Polynomial.taylor (c i) (F.f i)).coeff (F.deg - l) =
        MvPolynomial.aeval (fun j => MvPolynomial.X (Sum.inl j) + h j) P)
    (σ : logConeBase x Y e N nY nE → D) (hσ : ∀ β, Ideal.Quotient.mk _ (σ β) = β)
    (hL' : IsLogGermLift (e := e) g (x - fun i => logPartsLift x Y e σ (c i))
      (Y + fun j => logPartsLift x Y e σ (h j)) u w) :
    ∃ t : ℝ, 1 < t ∧ (fun j => (nE j : ℝ) / N / t) ∈
      logOmega (e := e) (x - fun i => logPartsLift x Y e σ (c i))
        (Y + fun j => logPartsLift x Y e σ (h j)) w := by
  classical
  have hN := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hwR : ∀ j, ((nY j : ℕ) : ℝ) / N = (w j : ℝ) := fun j => by
    rw [hS.w_eq j]; push_cast; ring
  have hx' : ∀ i, (x - fun i => logPartsLift x Y e σ (c i)) i ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) 1 := fun i => by
    have := logPartsNp4_lift_mem hN hS.w_eq σ N (c i) (hc i).2
    rw [div_self hNr.ne'] at this
    exact sub_mem (optimalParts_np2_x_mem x Y w _ i) this
  have hY' : ∀ j, (Y + fun j => logPartsLift x Y e σ (h j)) j ∈
      logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / N) (w j) := fun j => by
    have := logPartsNp4_lift_mem hN hS.w_eq σ (nY j) (h j) (hh j).2
    rw [hwR j] at this
    exact add_mem (optimalParts_np2_Y_mem x Y w _ j) this
  obtain ⟨hΩ', -, hFF⟩ := logCompare_change g hS hNg hg hL' hx' hY'
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => ((w j : ℚ) : ℝ)) (fun j => (nE j : ℝ) / N) := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
      rw [← hwR j]
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul]
      field_simp
  have hS' : IsLogConeSetting (e := e) g p₀ N₀ (x - fun i => logPartsLift x Y e σ (c i))
      (Y + fun j => logPartsLift x Y e σ (h j)) u w N nY nE :=
    { germ := hS.germ
      preLift := IsLogGermLift.isLogPreLift g hS.germ hL'
      N_pos := hN
      nY_pos := hS.nY_pos
      mem := fun i => by
        rw [hweights, valuativeLevel_smul_weights _ _ _ hNr, div_self hNr.ne']
        exact hΩ'.2 i
      allowed := hS.allowed
      lift := hL'
      w_eq := hS.w_eq }
  have hdom' := logPartsNp3_isDomain hS'.toIsLogConeData
  obtain ⟨F', hF', hcoef⟩ := logPartsNp4_cone_solved g hS F hF h c hh (fun i => (hc i).2) hP σ hσ
    (x' := x - fun i => logPartsLift x Y e σ (c i)) (Y' := Y + fun j => logPartsLift x Y e σ (h j))
    (fun i => rfl) (fun j => rfl) hFF
  obtain ⟨h0, h0pos, hmove⟩ := logCompare_move g hS'
  obtain ⟨δ, hδpos, hδle, hδhalf⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ h0 ∧ δ ≤ 1 / 2 :=
    ⟨min h0 (1 / 2), lt_min h0pos (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have h1δ : 0 < 1 - δ := by linarith
  refine ⟨1 / (1 - δ), ?_, ?_⟩
  · rw [lt_div_iff₀ h1δ]
    linarith
  have hε' : (fun j => (nE j : ℝ) / N / (1 / (1 - δ))) = fun j => (nE j : ℝ) / N * (1 - δ) := by
    funext j
    rw [div_div_eq_mul_div, div_one]
  rw [hε']
  refine hmove _ (fun j => mul_nonneg (by positivity) h1δ.le) (fun j => ?_)
    (fun j hj => mul_pos (div_pos (by exact_mod_cast hj) hNr) h1δ) F' hF' (hcoef _)
  have : 0 ≤ (nE j : ℝ) / N := by positivity
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) this

end OptimalParts

end LargeCharacteristic.Mixed

end
