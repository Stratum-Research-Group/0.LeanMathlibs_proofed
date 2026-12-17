import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeminormPointLocalization
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LevelSubalgebra

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {σ : Type}

section
variable (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (B : Subalgebra g.vE.integer (MvPowerSeries σ K))
  (θ : K →ₐ[g.Eb] MvPowerSeries σ K) (u : MvPolynomial σ A →+* B)

theorem exists_levelPolynomial_sub_mem (hch : IsChartDefinedOverForm L A) (hC : ∀ a : A, (u (MvPolynomial.C a) : MvPowerSeries σ K) = θ a) (P : Ideal B)
    (hP : ∀ (c : g.Eb) (b : B), g.vE c < 1 → (b : MvPowerSeries σ K) = C (algebraMap g.Eb K c) → b ∈ P)
    (n : MvPolynomial σ A) : ∃ n' : MvPolynomial σ (L.restrictSubalgebra A), u n - u (MvPolynomial.map (L.restrictSubalgebraHom A) n') ∈ P := by
  induction n using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨N, c, b, hcb, hrep⟩ := ChartDefinedOverForm.exists_sum_repr_of_mem_baseChangeSubalgebra L (L.restrictSubalgebra A) (a : K) (hch ▸ a.2)
    choose c' hc'E hc' using fun i => g.full (c i) (hcb i).1
    have hc'1 : ∀ i, g.vE (c' i) ≤ 1 := fun i => by
      have : c' i = c i - (c i - c' i) := by ring
      rw [this]; exact (g.vE.map_sub _ _).trans (max_le (hcb i).1 (hc' i).le)
    have hinc : L.incl (∑ i, algebraMap L.E L.FormField ⟨c' i, L.le (hc'E i)⟩ * b i) = ∑ i, algebraMap g.Eb K (c' i) * L.incl (b i) := by
      simp only [map_sum, map_mul, L.compat]
    let a' : L.restrictSubalgebra A := ⟨∑ i, algebraMap L.E L.FormField ⟨c' i, L.le (hc'E i)⟩ * b i, by
      show L.incl _ ∈ A
      rw [hinc]
      exact A.sum_mem fun i _ => A.mul_mem (ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one A (hc'1 i)) (hcb i).2⟩
    have hdiff : a - L.restrictSubalgebraHom A a' =
        ∑ i, (⟨algebraMap g.Eb K (c i - c' i), ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one A (hc' i).le⟩ : A) * ⟨L.incl (b i), (hcb i).2⟩ := by
      apply Subtype.ext
      have : ∀ z : Fin N → A, ((∑ j, z j : A) : K) = ∑ j, (z j : K) := fun z => map_sum A.val z _
      rw [this]
      show (a : K) - L.incl (∑ i, algebraMap L.E L.FormField ⟨c' i, L.le (hc'E i)⟩ * b i) = ∑ i, algebraMap g.Eb K (c i - c' i) * L.incl (b i)
      rw [hinc, hrep, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sub]; ring
    refine ⟨MvPolynomial.C a', ?_⟩
    rw [MvPolynomial.map_C, ← RingHom.map_sub, ← RingHom.map_sub, hdiff, RingHom.map_finsetSum, RingHom.map_finsetSum]
    refine P.sum_mem fun i _ => ?_
    rw [map_mul, map_mul]
    exact P.mul_mem_right _ (hP (c i - c' i) _ (hc' i) (by rw [hC, map_algebraMap_eq_C]))
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    have := P.add_mem hp' hq'
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_add]
    convert this using 1
    ring
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    refine ⟨p' * MvPolynomial.X i, ?_⟩
    rw [map_mul (MvPolynomial.map (L.restrictSubalgebraHom A)), MvPolynomial.map_X, map_mul, map_mul, ← sub_mul]
    exact P.mul_mem_right _ hp'

theorem exists_fraction_mem_comap_of_exists_fraction (hch : IsChartDefinedOverForm L A) (hC : ∀ a : A, (u (MvPolynomial.C a) : MvPowerSeries σ K) = θ a)
    (u' : MvPolynomial σ (L.restrictSubalgebra A) →+* levelSubalgebra L B) (hcomm : (levelSubalgebraHom L B).comp u' = u.comp (MvPolynomial.map (L.restrictSubalgebraHom A))) (P : Ideal B)
    (hP : ∀ (c : g.Eb) (b : B), g.vE c < 1 → (b : MvPowerSeries σ K) = C (algebraMap g.Eb K c) → b ∈ P) (b' : levelSubalgebra L B)
    (h : ∃ n d, u d ∉ P ∧ u d * levelSubalgebraHom L B b' - u n ∈ P) :
    ∃ n' d', u' d' ∉ P.comap (levelSubalgebraHom L B) ∧ u' d' * b' - u' n' ∈ P.comap (levelSubalgebraHom L B) := by
  obtain ⟨n, d, hd, hn⟩ := h
  obtain ⟨n', hn'⟩ := exists_levelPolynomial_sub_mem L A B θ u hch hC P hP n
  obtain ⟨d', hd'⟩ := exists_levelPolynomial_sub_mem L A B θ u hch hC P hP d
  have e : ∀ x, levelSubalgebraHom L B (u' x) = u (MvPolynomial.map (L.restrictSubalgebraHom A) x) := fun x => RingHom.congr_fun hcomm x
  refine ⟨n', d', ?_, ?_⟩
  · rw [Ideal.mem_comap, e]
    intro h
    exact hd (by have := P.add_mem hd' h; rwa [sub_add_cancel] at this)
  · rw [Ideal.mem_comap, RingHom.map_sub, map_mul, e, e]
    have : u (MvPolynomial.map (L.restrictSubalgebraHom A) d') * levelSubalgebraHom L B b' - u (MvPolynomial.map (L.restrictSubalgebraHom A) n') =
        (u d * levelSubalgebraHom L B b' - u n) - (u d - u (MvPolynomial.map (L.restrictSubalgebraHom A) d')) * levelSubalgebraHom L B b' +
          (u n - u (MvPolynomial.map (L.restrictSubalgebraHom A) n')) := by ring
    rw [this]
    exact P.add_mem (P.sub_mem hn (P.mul_mem_right _ hd')) hn'
end

theorem mem_of_valuation_lt_one_of_radius_mem (A : Subalgebra g.vE.integer K) (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) (s : MvPolynomial σ A →+* B)
    (hsC : ∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries σ K) = C (a : K)) (T : K) (hTA : T ∈ A) (ϖ : g.Eb) (hϖ0 : ϖ ≠ 0) (hϖ1 : g.vE ϖ ≤ 1)
    (hrad : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ∃ n : ℕ, algebraMap g.Eb K ϖ ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {T})
    (P : Ideal B) (hPp : P.IsPrime) (hPT : ∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ P) :
    ∀ (c : g.Eb) (b : B), g.vE c < 1 → (b : MvPowerSeries σ K) = C (algebraMap g.Eb K c) → b ∈ P := by
  let p₀ : Ideal A := P.comap (s.comp MvPolynomial.C)
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime _ _
  have hT : (⟨T, hTA⟩ : A) ∈ p₀ := hPT _ (hsC _)
  obtain ⟨n, hn⟩ := hrad (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p₀) ⟨p₀, hp₀, rfl⟩
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hn
  obtain ⟨a, b, hb, hab⟩ := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.mem_localizationAt_iff hp₀).mp x.2
  have hb0 : (b : K) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.SeminormPoints.coe_ne_zero_of_notMem hb
  let w : A := ⟨algebraMap g.Eb K ϖ, ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one A hϖ1⟩
  have h1 : b * w ^ n = a * ⟨T, hTA⟩ := by
    apply Subtype.ext
    show (b : K) * algebraMap g.Eb K ϖ ^ n = (a : K) * T
    rw [← hx]
    show (b : K) * ((x : K) * T) = _
    rw [hab]; field_simp
  have hw : w ∈ p₀ := by
    have h2 : b * w ^ n ∈ p₀ := by rw [h1]; exact p₀.mul_mem_left _ hT
    exact hp₀.mem_of_pow_mem n ((hp₀.mem_or_mem h2).resolve_left hb)
  intro c b' hc hb'
  have hv0 : 0 < g.vE ϖ := by rw [pos_iff_ne_zero]; exact (g.vE.ne_zero_iff).mpr hϖ0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hv0 hc
  have hq : g.vE (c ^ N / ϖ) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ hv0).mpr hN.le
  let cc : A := ⟨algebraMap g.Eb K c, ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one A hc.le⟩
  have h3 : cc ^ N = w * ⟨algebraMap g.Eb K (c ^ N / ϖ), ChartDefinedOverForm.algebraMap_mem_of_valuation_le_one A hq⟩ := by
    apply Subtype.ext
    show algebraMap g.Eb K c ^ N = algebraMap g.Eb K ϖ * algebraMap g.Eb K (c ^ N / ϖ)
    rw [← map_pow, ← map_mul]; congr 1; field_simp
  have hcc : cc ∈ p₀ := hp₀.mem_of_pow_mem N (by rw [h3]; exact p₀.mul_mem_right _ hw)
  have : b' = s (MvPolynomial.C cc) := Subtype.ext (by rw [hb', hsC])
  rw [this]; exact hcc

theorem exists_levelForm_of_etale_structureMaps (hS : IntegersSplitOverLevelIntegers.{u}) (hLD : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K)
    (τ : K →ₐ[g.Eb] MvPowerSeries σ K) (τ' : L.FormField →+* MvPowerSeries σ L.FormField)
    (hτ : ∀ y, powerSeriesMap L (τ' y) = τ (L.incl y)) (hid : ∀ y, constantCoeff (τ' y) = y) (T : K) (T' : L.FormField) (hT : L.incl T' = T)
    (A : Subalgebra g.vE.integer K) (hch : IsChartDefinedOverForm L A) (B : Subalgebra g.vE.integer (MvPowerSeries σ K)) (hcar : IsCarrierDefinedOverForm L B)
    (s t : MvPolynomial σ A →+* B) (hTA : T ∈ A) (hB : ∀ b ∈ B, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A : Set K) b)
    (hsX : ∀ i, (s (MvPolynomial.X i) : MvPowerSeries σ K) = X i) (htX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i)
    (hsC : ∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries σ K) = C (a : K)) (htC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a)
    (hs : s.Etale) (ht : t.Etale)
    (hres : ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ q) → ∀ b : B,
      (∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) ∧ (∃ n d, t d ∉ q ∧ t d * b - t n ∈ q))
    (hvert : ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ q) →
      ∀ (c : g.Eb) (b : B), g.vE c < 1 → (b : MvPowerSeries σ K) = C (algebraMap g.Eb K c) → b ∈ q) :
    T' ∈ L.restrictSubalgebra A ∧ ∃ (B' : Subalgebra L.valuation.integer (MvPowerSeries σ L.FormField)) (s' t' : MvPolynomial σ (L.restrictSubalgebra A) →+* B'),
      (∀ b ∈ B', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (L.restrictSubalgebra A : Set L.FormField) b) ∧ (∀ i, (s' (MvPolynomial.X i) : MvPowerSeries σ L.FormField) = X i) ∧
      (∀ i, (t' (MvPolynomial.X i) : MvPowerSeries σ L.FormField) = X i) ∧
      (∀ a : L.restrictSubalgebra A, (s' (MvPolynomial.C a) : MvPowerSeries σ L.FormField) = C (a : L.FormField)) ∧
      (∀ a : L.restrictSubalgebra A, (t' (MvPolynomial.C a) : MvPowerSeries σ L.FormField) = τ' a) ∧ s'.Etale ∧ t'.Etale ∧
      ∀ q : Ideal B', q.IsPrime → (∀ b : B', (b : MvPowerSeries σ L.FormField) = C T' → b ∈ q) → ∀ b : B',
        (∃ n d, s' d ∉ q ∧ s' d * b - s' n ∈ q) ∧ (∃ n d, t' d ∉ q ∧ t' d * b - t' n ∈ q) := by
  let θ : K →ₐ[g.Eb] MvPowerSeries σ K := (Algebra.ofId K (MvPowerSeries σ K)).restrictScalars g.Eb
  have hθ : ∀ f, θ f = C f := fun f => by
    show algebraMap K (MvPowerSeries σ K) f = C f
    rw [MvPowerSeries.algebraMap_apply]; rfl
  have hsC' : ∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries σ K) = θ a := fun a => by rw [hsC, hθ]
  obtain ⟨s', hs'X, hs'C, hs', hscomm, hlie⟩ := exists_etale_levelForm_and_lies_over L A B θ (C : L.FormField →+* MvPowerSeries σ L.FormField) s hS hLD hch hcar
    (fun y => by rw [map_C, hθ]) (fun y => constantCoeff_C y) hsX hsC' hs
  obtain ⟨t', ht'X, ht'C, ht', htcomm, -⟩ := exists_etale_levelForm_and_lies_over L A B τ τ' t hS hLD hch hcar hτ hid htX htC ht
  refine ⟨by show L.incl T' ∈ A; rw [hT]; exact hTA, levelSubalgebra L B, s', t', ?_, hs'X, ht'X, hs'C, ht'C, hs', ht', ?_⟩
  · intro b hb d
    show L.incl (coeff d b) ∈ A
    rw [← coeff_map]
    exact hB _ hb d
  · intro Q hQ hQT b
    obtain ⟨P, hP, rfl⟩ := hlie Q hQ
    have hPT : ∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ P := by
      intro b hb
      have hm : (C T' : MvPowerSeries σ L.FormField) ∈ levelSubalgebra L B := by
        show powerSeriesMap L (C T') ∈ B
        rw [map_C, hT, ← hb]; exact b.2
      have h1 := hQT ⟨C T', hm⟩ rfl
      rw [Ideal.mem_comap] at h1
      have : levelSubalgebraHom L B ⟨C T', hm⟩ = b := Subtype.ext (by rw [levelSubalgebraHom_apply_coe, hb]; show powerSeriesMap L (C T') = _; rw [map_C, hT])
      rwa [this] at h1
    have hv := hvert P hP hPT
    obtain ⟨h1, h2⟩ := hres P hP hPT (levelSubalgebraHom L B b)
    exact ⟨exists_fraction_mem_comap_of_exists_fraction L A B θ s hch hsC' s' hscomm P hv b h1, exists_fraction_mem_comap_of_exists_fraction L A B τ t hch htC t' htcomm P hv b h2⟩

end Desingularization.SemistableReduction.LevelIdeals.LevelSubalgebra
