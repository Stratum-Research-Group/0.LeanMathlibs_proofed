import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussSectionNormEstimates
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PPowerSpan
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalPBasisCoordinates
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussSectionLogNorm
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem exists_div_pow_notMem_span_int {r : ℕ} (w : Fin r → ℝ) {p : ℕ} (hp : 1 < p) (μ : ℝ) (hμ : μ ≠ 0) :
    ∃ e0 : ℕ, ∀ e, e0 ≤ e → μ / (p : ℝ) ^ e ∉ Submodule.span ℤ (Set.range w) := by
  classical
  by_contra hcon
  push Not at hcon
  set Λ := Submodule.span ℤ (Set.range w) with hΛ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_trans zero_lt_one hp)
  have hall : ∀ e : ℕ, μ / (p : ℝ) ^ e ∈ Λ := by
    intro e
    obtain ⟨e', he', hmem⟩ := hcon e
    have : μ / (p : ℝ) ^ e = ((p : ℤ) ^ (e' - e)) • (μ / (p : ℝ) ^ e') := by
      rw [zsmul_eq_mul]; push_cast
      have hpe : (p : ℝ) ^ e' = (p : ℝ) ^ (e' - e) * (p : ℝ) ^ e := by
        rw [← pow_add, Nat.sub_add_cancel he']
      rw [hpe]; field_simp
    rw [this]; exact Λ.smul_mem _ hmem
  have : Module.Finite ℤ Λ := Module.Finite.span_of_finite ℤ (Set.finite_range w)
  let b := Module.Free.chooseBasis ℤ Λ
  set x : Λ := ⟨μ, by simpa using hall 0⟩ with hx
  have hdvd : ∀ (e : ℕ) i, ((p : ℤ) ^ e) ∣ b.repr x i := by
    intro e i
    set y : Λ := ⟨μ / (p : ℝ) ^ e, hall e⟩
    have hxy : x = ((p : ℤ) ^ e) • y := by
      apply Subtype.ext
      simp only [hx, SetLike.val_smul, y, zsmul_eq_mul]
      push_cast
      field_simp
    rw [hxy, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  have hzero : ∀ i, b.repr x i = 0 := by
    intro i
    set c := b.repr x i
    by_contra hc
    have hlt : c.natAbs < p ^ c.natAbs := Nat.lt_pow_self hp
    have := Int.natAbs_dvd_natAbs.2 (hdvd c.natAbs i)
    rw [Int.natAbs_pow, Int.natAbs_natCast] at this
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hc) this) (not_le.2 hlt)
  have : x = 0 := b.repr.injective (by ext i; simp [hzero i])
  exact hμ (congrArg Subtype.val this)

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

private lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 < C) (h : ∀ i ∈ s, ‖f i‖ < C) :
    ‖∑ i ∈ s, f i‖ < C := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hC
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hC
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private abbrev sectionValue (π : Multiplicative ℝ →* Pˣ) (γ : ℝ) : P := ((π (Multiplicative.ofAdd γ) : Pˣ) : P)

private lemma section_div_pow_eq (π : Multiplicative ℝ →* Pˣ) (p : ℕ) (hp : p ≠ 0) (γ : ℝ) :
    sectionValue π (γ / p) ^ p = sectionValue π γ := by
  simp only [sectionValue]
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  congr 3
  field_simp

private lemma apply_le_iSup_fin {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : f i ≤ ⨆ i, f i :=
  le_ciSup (Finite.bddAbove_range f) i

private lemma exists_pair_eq_of_norm_sum_lt_iSup (π : Multiplicative ℝ →* Pˣ) (hπ : ∀ a, ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a))
    {n : ℕ} (a : Fin n → P) (γ : Fin n → ℝ)
    (hlt : ‖∑ i, a i * sectionValue π (γ i)‖ < ⨆ i, ‖a i‖ * Real.exp (γ i)) :
    ∃ i i', i ≠ i' ∧ a i ≠ 0 ∧ a i' ≠ 0 ∧ ‖a i‖ * Real.exp (γ i) = ‖a i'‖ * Real.exp (γ i') := by
  classical
  set f : Fin n → ℝ := fun i => ‖a i‖ * Real.exp (γ i) with hf
  have hn : Nonempty (Fin n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  obtain ⟨i0, hi0⟩ := Finite.exists_max f
  have hM : (⨆ i, f i) = f i0 := le_antisymm (ciSup_le hi0) (apply_le_iSup_fin f i0)
  have hMpos : 0 < f i0 := by rw [← hM]; exact (norm_nonneg _).trans_lt hlt
  have hnorm : ∀ i, ‖a i * sectionValue π (γ i)‖ = f i := fun i => by
    rw [norm_mul, hπ, toAdd_ofAdd]
  have ha0 : ∀ i, f i = f i0 → a i ≠ 0 := fun i hi h0 => by
    have h1 : f i = 0 := by simp [hf, h0]
    rw [h1] at hi
    exact (ne_of_lt hMpos) hi
  by_contra hno
  push Not at hno
  have hrest : ‖∑ i ∈ Finset.univ.erase i0, a i * sectionValue π (γ i)‖ < f i0 := by
    refine norm_sum_lt_of_forall_lt _ _ hMpos fun i hi => ?_
    rw [hnorm]
    refine lt_of_le_of_ne (hi0 i) fun heq => ?_
    exact hno i0 i (Finset.ne_of_mem_erase hi).symm (ha0 i0 rfl) (ha0 i heq) heq.symm
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i * sectionValue π (γ i)) (Finset.mem_univ i0)
  have : ‖∑ i, a i * sectionValue π (γ i)‖ = f i0 := by
    rw [← hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hnorm]; exact hrest.ne'), hnorm,
      max_eq_left hrest.le]
  rw [this, hM] at hlt
  exact lt_irrefl _ hlt

variable {p : ℕ} [hp : Fact p.Prime] [CharP P p]

private lemma exists_norm_sum_div_lt_of_norm_sum_lt (K₂ K' : Subfield P) (hle : K₂ ≤ K') {j : ℕ} (t : Fin j → P) (ht0 : ∀ i, t i ≠ 0)
    (hexp : ∀ x ∈ K₂, ∃ b : (Fin j → Fin p) → P, (∀ I, b I ∈ K₂) ∧ x = ∑ I, monomial p t I * b I ^ p)
    (horth : ∀ c : (Fin j → Fin p) → P, (∀ I, c I ∈ K') → ∀ J,
      ‖monomial p t J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p t I * c I ^ p‖)
    (π : Multiplicative ℝ →* Pˣ) (hπK : ∀ a, ((π a : Pˣ) : P) ∈ K')
    {n : ℕ} (a : Fin n → P) (ha : ∀ i, a i ∈ K₂) (γ : Fin n → ℝ)
    (hlt : ‖∑ i, a i * sectionValue π (γ i)‖ < ⨆ i, ‖a i‖ * Real.exp (γ i)) :
    ∃ b : Fin n → P, (∀ i, b i ∈ K₂) ∧
      ‖∑ i, b i * sectionValue π (γ i / p)‖ < ⨆ i, ‖b i‖ * Real.exp (γ i / p) := by
  classical
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  set f : Fin n → ℝ := fun i => ‖a i‖ * Real.exp (γ i) with hf
  have hn : Nonempty (Fin n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  obtain ⟨i0, hi0⟩ := Finite.exists_max f
  have hM : (⨆ i, f i) = f i0 := le_antisymm (ciSup_le hi0) (apply_le_iSup_fin f i0)
  choose B hBK hB using fun i => hexp (a i) (ha i)
  have : Nonempty (Fin j → Fin p) := ⟨fun _ => ⟨0, hp.out.pos⟩⟩
  obtain ⟨I0, hI0⟩ := Finite.exists_max fun I => ‖monomial p t I * B i0 I ^ p‖
  have ha0le : ‖a i0‖ ≤ ‖monomial p t I0 * B i0 I0 ^ p‖ := by
    rw [hB i0]
    exact norm_sum_le_of_forall_le _ _ (norm_nonneg _) fun I _ => hI0 I
  refine ⟨fun i => B i I0, fun i => hBK i I0, ?_⟩
  set c : (Fin j → Fin p) → P := fun I => ∑ i, B i I * sectionValue π (γ i / p) with hc
  have hcK : ∀ I, c I ∈ K' := fun I => K'.sum_mem fun i _ => K'.mul_mem (hle (hBK i I)) (hπK _)
  have hS : ∑ i, a i * sectionValue π (γ i) = ∑ I, monomial p t I * c I ^ p := by
    have hcp : ∀ I, c I ^ p = ∑ i, B i I ^ p * sectionValue π (γ i) := by
      intro I
      rw [hc, sum_pow_char]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, section_div_pow_eq π p hp0]
    simp only [hcp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hO := horth c hcK I0
  rw [← hS] at hO
  set M0 := ⨆ i, ‖B i I0‖ * Real.exp (γ i / p) with hM0
  have hmon : 0 < ‖monomial p t I0‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht0 i))
  have hkey : f i0 ≤ ‖monomial p t I0‖ * M0 ^ p := by
    have h1 : ‖B i0 I0‖ * Real.exp (γ i0 / p) ≤ M0 := apply_le_iSup_fin (fun i => ‖B i I0‖ * Real.exp (γ i / p)) i0
    have h2 : (‖B i0 I0‖ * Real.exp (γ i0 / p)) ^ p ≤ M0 ^ p :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) h1 p
    have h3 : (‖B i0 I0‖ * Real.exp (γ i0 / p)) ^ p = ‖B i0 I0‖ ^ p * Real.exp (γ i0) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      field_simp
    calc f i0 = ‖a i0‖ * Real.exp (γ i0) := rfl
      _ ≤ ‖monomial p t I0 * B i0 I0 ^ p‖ * Real.exp (γ i0) :=
          mul_le_mul_of_nonneg_right ha0le (Real.exp_pos _).le
      _ = ‖monomial p t I0‖ * (‖B i0 I0‖ * Real.exp (γ i0 / p)) ^ p := by
          rw [h3, norm_mul, norm_pow]; ring
      _ ≤ ‖monomial p t I0‖ * M0 ^ p := mul_le_mul_of_nonneg_left h2 hmon.le
  have hlt2 : ‖monomial p t I0‖ * ‖c I0‖ ^ p < ‖monomial p t I0‖ * M0 ^ p :=
    lt_of_le_of_lt hO (lt_of_lt_of_le (by rw [← hM]; exact hlt) hkey)
  have hlt3 : ‖c I0‖ ^ p < M0 ^ p := lt_of_mul_lt_mul_left hlt2 hmon.le
  have hM0n : 0 ≤ M0 :=
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (apply_le_iSup_fin (fun i => ‖B i I0‖ * Real.exp (γ i / p)) i0)
  show ‖c I0‖ < M0
  exact lt_of_pow_lt_pow_left₀ p hM0n hlt3

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

private lemma exists_log_norm_eq_div_pow_of_norm_sum_lt (K₂ K' : Subfield P) (hle : K₂ ≤ K') {j : ℕ} (t : Fin j → P) (ht0 : ∀ i, t i ≠ 0)
    (hexp : ∀ x ∈ K₂, ∃ b : (Fin j → Fin p) → P, (∀ I, b I ∈ K₂) ∧ x = ∑ I, monomial p t I * b I ^ p)
    (horth : ∀ c : (Fin j → Fin p) → P, (∀ I, c I ∈ K') → ∀ J,
      ‖monomial p t J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p t I * c I ^ p‖)
    (π : Multiplicative ℝ →* Pˣ) (hπK : ∀ a, ((π a : Pˣ) : P) ∈ K')
    (hπ : ∀ a, ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a)) (e : ℕ) :
    ∀ {n : ℕ} (a : Fin n → P), (∀ i, a i ∈ K₂) → ∀ γ : Fin n → ℝ,
      ‖∑ i, a i * sectionValue π (γ i)‖ < ⨆ i, ‖a i‖ * Real.exp (γ i) →
      ∃ i i', i ≠ i' ∧ ∃ z ∈ K₂, z ≠ 0 ∧ Real.log ‖z‖ = (γ i - γ i') / (p : ℝ) ^ e := by
  induction e with
  | zero =>
    intro n a ha γ hlt
    obtain ⟨i, i', hii, hai, hai', heq⟩ := exists_pair_eq_of_norm_sum_lt_iSup π hπ a γ hlt
    refine ⟨i, i', hii, a i' / a i, K₂.div_mem (ha i') (ha i), div_ne_zero hai' hai, ?_⟩
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hai') (norm_ne_zero_iff.2 hai), pow_zero, div_one]
    have h := congrArg Real.log heq
    rw [Real.log_mul (norm_ne_zero_iff.2 hai) (Real.exp_pos _).ne',
      Real.log_mul (norm_ne_zero_iff.2 hai') (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
    linarith
  | succ e ih =>
    intro n a ha γ hlt
    obtain ⟨b, hb, hlt'⟩ := exists_norm_sum_div_lt_of_norm_sum_lt K₂ K' hle t ht0 hexp horth π hπK a ha γ hlt
    obtain ⟨i, i', hii, z, hz, hz0, hlog⟩ := ih b hb (fun i => γ i / p) hlt'
    refine ⟨i, i', hii, z, hz, hz0, ?_⟩
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [hlog, pow_succ]
    field_simp

theorem isGaussSection_of_isMonomialOrthogonal (K₂ K' : Subfield P) (hle : K₂ ≤ K') {j : ℕ} (t : Fin j → P) (ht0 : ∀ i, t i ≠ 0)
    (hexp : ∀ x ∈ K₂, ∃ b : (Fin j → Fin p) → P, (∀ I, b I ∈ K₂) ∧ x = ∑ I, monomial p t I * b I ^ p)
    (horth : ∀ c : (Fin j → Fin p) → P, (∀ I, c I ∈ K') → ∀ J,
      ‖monomial p t J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p t I * c I ^ p‖)
    (π : Multiplicative ℝ →* Pˣ) (hπK : ∀ a, ((π a : Pˣ) : P) ∈ K')
    (hπ : ∀ a, ‖((π a : Pˣ) : P)‖ = Real.exp (Multiplicative.toAdd a))
    (hsep : ∀ δ : ℝ, δ ≠ 0 → ∃ e0 : ℕ, ∀ e, e0 ≤ e → ∀ z ∈ K₂, z ≠ 0 → Real.log ‖z‖ ≠ δ / (p : ℝ) ^ e) :
    IsGaussSection K₂ π := by
  classical
  intro n a γ hγ
  have hle' : ‖∑ i, (a i : P) * sectionValue π (γ i)‖ ≤ ⨆ i, ‖(a i : P)‖ * Real.exp (γ i) := by
    refine norm_sum_le_of_forall_le _ _ ?_ fun i _ => ?_
    · rcases isEmpty_or_nonempty (Fin n) with h | h
      · rw [Real.iSup_of_isEmpty]
      · obtain ⟨i⟩ := h
        exact (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans
          (apply_le_iSup_fin (fun i => ‖(a i : P)‖ * Real.exp (γ i)) i)
    · rw [norm_mul, hπ, toAdd_ofAdd]; exact apply_le_iSup_fin (fun i => ‖(a i : P)‖ * Real.exp (γ i)) i
  refine le_antisymm hle' (not_lt.1 fun hlt => ?_)
  let E : Fin n × Fin n → ℕ := fun q =>
    if h : γ q.1 - γ q.2 ≠ 0 then Classical.choose (hsep _ h) else 0
  obtain ⟨i, i', hii, z, hz, hz0, hlog⟩ :=
    exists_log_norm_eq_div_pow_of_norm_sum_lt K₂ K' hle t ht0 hexp horth π hπK hπ (Finset.univ.sup E) (fun i => (a i : P))
      (fun i => (a i).2) γ hlt
  have hδ : γ i - γ i' ≠ 0 := sub_ne_zero.2 fun h => hii (hγ h)
  have hEle : E (i, i') ≤ Finset.univ.sup E := Finset.le_sup (Finset.mem_univ _)
  have hEq : E (i, i') = Classical.choose (hsep _ hδ) := dif_pos hδ
  rw [hEq] at hEle
  exact Classical.choose_spec (hsep _ hδ) _ hEle z hz hz0 hlog

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

private lemma exists_norm_mul_pow_eq_of_sum_eq_zero (d : ℕ) (c : ℕ → P) (y : P) (hy : y ≠ 0) (hc : ∃ i ≤ d, c i ≠ 0)
    (h0 : ∑ i ∈ Finset.range (d + 1), c i * y ^ i = 0) :
    ∃ i k, i ≤ d ∧ k ≤ d ∧ i ≠ k ∧ c i ≠ 0 ∧ c k ≠ 0 ∧ ‖c i‖ * ‖y‖ ^ i = ‖c k‖ * ‖y‖ ^ k := by
  classical
  set f : ℕ → ℝ := fun i => ‖c i‖ * ‖y‖ ^ i with hf
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.range (d + 1)) f ⟨0, by simp⟩
  obtain ⟨i1, hi1, hci1⟩ := hc
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hpos : 0 < f k0 :=
    lt_of_lt_of_le (mul_pos (norm_pos_iff.2 hci1) (pow_pos hypos _)) (hmax i1 (by simp; omega))
  have hnz : ∀ i, f i = f k0 → c i ≠ 0 := fun i hi h => by
    have : f i = 0 := by simp [hf, h]
    rw [this] at hi; exact (ne_of_lt hpos) hi
  by_contra hno
  push Not at hno
  have hrest : ‖∑ i ∈ (Finset.range (d + 1)).erase k0, c i * y ^ i‖ < f k0 := by
    refine norm_sum_lt_of_forall_lt _ _ hpos fun i hi => ?_
    have hir := Finset.mem_of_mem_erase hi
    rw [norm_mul, norm_pow]
    refine lt_of_le_of_ne (hmax i hir) fun heq => ?_
    exact hno i k0 (by simpa using hir) (by simpa using hk0) (Finset.ne_of_mem_erase hi) (hnz i heq)
      (hnz k0 rfl) heq
  have hsplit := Finset.add_sum_erase (Finset.range (d + 1)) (fun i => c i * y ^ i) hk0
  have hn : ‖c k0 * y ^ k0‖ = f k0 := by rw [norm_mul, norm_pow]
  have : ‖∑ i ∈ Finset.range (d + 1), c i * y ^ i‖ = f k0 := by
    rw [← hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hn]; exact hrest.ne'), hn,
      max_eq_left hrest.le]
  rw [h0, norm_zero] at this
  exact (ne_of_lt hpos) this

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_factorial_mul_log_norm_mem_of_isIntegral (K' : Subfield P) (B : Subfield K') (θ : K') (hθ : IsIntegral B θ) (Λ : Submodule ℤ ℝ)
    (hBΛ : ∀ c : K', c ∈ B → c ≠ 0 → Real.log ‖(c : P)‖ ∈ Λ) :
    ∃ m : ℕ, ∀ y ∈ B ⊔ Subfield.closure {θ}, y ≠ 0 → (m.factorial : ℝ) * Real.log ‖(y : P)‖ ∈ Λ := by
  classical
  set L := IntermediateField.adjoin B {θ} with hL
  have hfd : FiniteDimensional B L := IntermediateField.adjoin.finiteDimensional hθ
  refine ⟨Module.finrank B L, fun y hy hy0 => ?_⟩
  have hyL : y ∈ L := by
    have hle : B ⊔ Subfield.closure {θ} ≤ L.toSubfield := by
      refine sup_le (fun b hb => ?_) (Subfield.closure_le.2 ?_)
      · exact (L.algebraMap_mem ⟨b, hb⟩ : _)
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact IntermediateField.mem_adjoin_simple_self B x
    exact hle hy
  set y' : L := ⟨y, hyL⟩ with hy'
  have : Module.Free B L := Module.Free.of_divisionRing B L
  have hint : IsIntegral B y' := IsIntegral.of_finite B y'
  set f := minpoly B y' with hfdef
  have hdeg : f.natDegree ≤ Module.finrank B L := minpoly.natDegree_le y'
  have hf0 : f ≠ 0 := minpoly.ne_zero hint
  have hroot : Polynomial.aeval y f = 0 := by
    have h2 := Polynomial.aeval_algHom_apply L.val y' f
    rw [minpoly.aeval, map_zero] at h2
    simpa [hy'] using h2
  rw [Polynomial.aeval_eq_sum_range] at hroot
  have hP : ∑ i ∈ Finset.range (f.natDegree + 1), (((f.coeff i : B) : K') : P) * (y : P) ^ i = 0 := by
    have h3 := congrArg K'.subtype hroot
    rw [map_sum, map_zero] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subfield.subtype_apply, Algebra.smul_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rfl
  have hyP : (y : P) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hcP : ∃ i ≤ f.natDegree, (((f.coeff i : B) : K') : P) ≠ 0 := by
    refine ⟨f.natDegree, le_rfl, fun h => hf0 ?_⟩
    have : f.coeff f.natDegree = 0 := Subtype.ext (Subtype.ext h)
    exact Polynomial.leadingCoeff_eq_zero.1 this
  obtain ⟨i, k', hi, hk, hik, hci, hck, heq⟩ := exists_norm_mul_pow_eq_of_sum_eq_zero f.natDegree _ (y : P) hyP hcP hP
  have hciK : ((f.coeff i : B) : K') ≠ 0 := fun h => hci (by rw [h]; rfl)
  have hckK : ((f.coeff k' : B) : K') ≠ 0 := fun h => hck (by rw [h]; rfl)
  have hli := hBΛ _ (f.coeff i).2 hciK
  have hlk := hBΛ _ (f.coeff k').2 hckK
  have hlog := congrArg Real.log heq
  have hyn : ‖(y : P)‖ ≠ 0 := norm_ne_zero_iff.2 hyP
  rw [Real.log_mul (norm_ne_zero_iff.2 hci) (pow_ne_zero _ hyn),
    Real.log_mul (norm_ne_zero_iff.2 hck) (pow_ne_zero _ hyn), Real.log_pow, Real.log_pow] at hlog
  set D : ℤ := (k' : ℤ) - i with hD
  have hD0 : D ≠ 0 := by rw [hD]; omega
  have hDmem : (D : ℝ) * Real.log ‖(y : P)‖ ∈ Λ := by
    have : (D : ℝ) * Real.log ‖(y : P)‖ =
        Real.log ‖((f.coeff i : B) : P)‖ - Real.log ‖((f.coeff k' : B) : P)‖ := by
      rw [hD]; push_cast; linarith
    rw [this]; exact Λ.sub_mem hli hlk
  have hdvd : D ∣ ((Module.finrank B L).factorial : ℤ) := by
    rw [← Int.natAbs_dvd]
    exact Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 hD0) (by omega))
  obtain ⟨q, hq⟩ := hdvd
  have : ((Module.finrank B L).factorial : ℝ) * Real.log ‖(y : P)‖ = q • ((D : ℝ) * Real.log ‖(y : P)‖) := by
    rw [zsmul_eq_mul]
    have : ((Module.finrank B L).factorial : ℝ) = ((D * q : ℤ) : ℝ) := by exact_mod_cast hq
    rw [this]; push_cast; ring
  rw [this]
  exact Λ.smul_mem q hDmem

end

open scoped NNReal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section
variable {p : ℕ} {K P : Type u} [Field K] [NormedField P] {v : Valuation K ℝ≥0}

noncomputable def layoutGenerators {n : ℕ} (t : Fin n → K) (e0 d0 r : ℕ) : Fin d0 ⊕ Fin r → K :=
  Sum.elim (fun l : Fin d0 => extendByZero t (e0 + (l : ℕ))) (fun l : Fin r => extendByZero t (e0 + d0 + (l : ℕ)))

theorem log_norm_eval₂_mem_span_log_norm (G : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.Ground p K v) (η : K →+* P) (hη : ∀ g, ‖η g‖ = v g) {n : ℕ} (t : Fin n → K) (e0 d0 r : ℕ)
    (hgauss : ∀ c : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K, (∀ ab, c ab ∈ G.kap) → ∀ hc : c ≠ 0,
      v (c.sum fun ab x => x * (∏ i : Fin d0, extendByZero t (e0 + (i : ℕ)) ^ ab.1 i) *
          ∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i) =
        c.support.sup' (Finsupp.support_nonempty_iff.mpr hc)
          fun ab => v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i))
    (F : MvPolynomial (Fin d0 ⊕ Fin r) G.kap) (hF : η (MvPolynomial.eval₂ G.kap.subtype (layoutGenerators t e0 d0 r) F) ≠ 0) :
    Real.log ‖η (MvPolynomial.eval₂ G.kap.subtype (layoutGenerators t e0 d0 r) F)‖ ∈
      Submodule.span ℤ (Set.range fun l : Fin r => Real.log ‖η (extendByZero t (e0 + d0 + (l : ℕ)))‖) := by
  classical
  set E : (Fin d0 ⊕ Fin r →₀ ℕ) ≃ (Fin d0 →₀ ℕ) × (Fin r →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp with hE
  set mon : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) → K → K := fun ab x =>
    x * (∏ i : Fin d0, extendByZero t (e0 + (i : ℕ)) ^ ab.1 i) * ∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i with hmon
  set c : ((Fin d0 →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K :=
    ∑ d ∈ F.support, Finsupp.single (E d) ((F.coeff d : G.kap) : K) with hc
  have hcmem : ∀ ab, c ab ∈ G.kap := fun ab => by
    rw [hc, Finsupp.finsetSum_apply]
    refine G.kap.sum_mem fun d _ => ?_
    rw [Finsupp.single_apply]; split_ifs
    · exact (F.coeff d).2
    · exact G.kap.zero_mem
  have hsum : c.sum mon = MvPolynomial.eval₂ G.kap.subtype (layoutGenerators t e0 d0 r) F := by
    rw [hc, ← Finsupp.sum_finsetSum_index (fun ab => by simp [hmon]) (fun ab x y => by simp only [hmon]; ring),
      MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finsupp.sum_single_index (by simp [hmon])]
    simp only [hmon, hE, Fintype.prod_sum_type, layoutGenerators, Sum.elim_inl, Sum.elim_inr, Subfield.subtype_apply,
      Finsupp.fst_sumFinsuppEquivProdFinsupp, Finsupp.snd_sumFinsuppEquivProdFinsupp]
    ring
  have hc0 : c ≠ 0 := by
    intro h0
    apply hF
    rw [← hsum, h0, Finsupp.sum_zero_index, map_zero]
  have hg := hgauss c hcmem hc0
  obtain ⟨ab, -, hab⟩ := Finset.exists_mem_eq_sup' (Finsupp.support_nonempty_iff.mpr hc0)
    (fun ab => v (∏ i : Fin r, extendByZero t (e0 + d0 + (i : ℕ)) ^ ab.2 i))
  have hval : ‖η (MvPolynomial.eval₂ G.kap.subtype (layoutGenerators t e0 d0 r) F)‖ =
      ∏ i : Fin r, ‖η (extendByZero t (e0 + d0 + (i : ℕ)))‖ ^ ab.2 i := by
    rw [hη, ← hsum, hg, hab, map_prod]
    push_cast
    simp only [map_pow, NNReal.coe_pow, hη]
  have hne : ∀ i : Fin r, ‖η (extendByZero t (e0 + d0 + (i : ℕ)))‖ ^ ab.2 i ≠ 0 := by
    have h1 : (∏ i : Fin r, ‖η (extendByZero t (e0 + d0 + (i : ℕ)))‖ ^ ab.2 i) ≠ 0 := by
      rw [← hval]; exact norm_ne_zero_iff.2 hF
    exact fun i => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ _)
  rw [hval, Real.log_prod (fun i _ => hne i)]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Real.log_pow, ← Int.cast_natCast, ← zsmul_eq_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussSectionLogNorm

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GaussSectionLogNorm

section
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PBasisConstructions.PPowerSpan
variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]

theorem separableExtensionGaussIsometric [CharP k p] : SeparableExtensionGaussIsometric k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs hjn π hπ B K₂ θ tK htK hB hcl hsep hK₂ happ hkap
    htKm
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨tK2, htK2, hPB, -⟩ := separableExtensionHasOrthoPBasis_of_isOrthoPBasis k p (isOrthoPBasisBaseGenerators k p) K P v G η n t s e' j hj hη hF hsj Y he hjs
    B K₂ θ tK htK hB hcl hsep hK₂ hkap htKm
  obtain ⟨-, hOr⟩ := isPBasis_and_orthogonal_of_existsOrthonormalPBasisCoordinates k p (existsOrthonormalPBasisCoordinates k p) K P v G η n t s e' j hj hη hF hsj Y he hjs hjn
    tK htK
  obtain ⟨e0, d0, r, he0, hs, -, -, hgauss⟩ := hF.lay
  subst he
  have he0' : e0 = G.e := by omega
  subst he0'
  set Λ : Submodule ℤ ℝ := Submodule.span ℤ (Set.range fun l : Fin r => Real.log ‖η (extendByZero t (G.e + d0 + (l : ℕ)))‖)
    with hΛ
  set S : Set Y.T.K' := {y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
      {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))} with hS
  have hring : ∀ u ∈ Subring.closure S, ∃ F : MvPolynomial (Fin d0 ⊕ Fin r) G.kap,
      (u : P) = η (MvPolynomial.eval₂ G.kap.subtype (layoutGenerators t G.e d0 r) F) := by
    intro u hu
    induction hu using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨x', hx', hxe⟩ | ⟨i, hi1, hi2, hxe⟩
      · exact ⟨MvPolynomial.C ⟨x', hx'⟩, by rw [hxe, MvPolynomial.eval₂_C]; rfl⟩
      · have htn : t (Fin.castLE hj i) = extendByZero t i := by
          rw [extendByZero, dif_pos (by omega)]; rfl
        by_cases hl : (i : ℕ) - G.e < d0
        · refine ⟨MvPolynomial.X (Sum.inl ⟨(i : ℕ) - G.e, hl⟩), ?_⟩
          rw [hxe, MvPolynomial.eval₂_X, layoutGenerators, Sum.elim_inl, htn]
          congr 2
          show (i : ℕ) = G.e + ((i : ℕ) - G.e)
          omega
        · refine ⟨MvPolynomial.X (Sum.inr ⟨(i : ℕ) - G.e - d0, by omega⟩), ?_⟩
          rw [hxe, MvPolynomial.eval₂_X, layoutGenerators, Sum.elim_inr, htn]
          congr 2
          show (i : ℕ) = G.e + d0 + ((i : ℕ) - G.e - d0)
          omega
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨F1, h1⟩ := hx
      obtain ⟨F2, h2⟩ := hy
      refine ⟨F1 + F2, ?_⟩
      show (x : P) + (y : P) = _
      rw [h1, h2, MvPolynomial.eval₂_add, map_add]
    | neg x _ hx =>
      obtain ⟨F1, h1⟩ := hx
      refine ⟨-F1, ?_⟩
      show -(x : P) = _
      rw [h1, MvPolynomial.eval₂_neg, map_neg]
    | mul x y _ _ hx hy =>
      obtain ⟨F1, h1⟩ := hx
      obtain ⟨F2, h2⟩ := hy
      refine ⟨F1 * F2, ?_⟩
      show (x : P) * (y : P) = _
      rw [h1, h2, MvPolynomial.eval₂_mul, map_mul]
  have hlogS : ∀ u ∈ Subring.closure S, (u : P) ≠ 0 → Real.log ‖(u : P)‖ ∈ Λ := by
    intro u hu hu0
    obtain ⟨F, hF'⟩ := hring u hu
    rw [hF'] at hu0 ⊢
    exact log_norm_eval₂_mem_span_log_norm G η.toRingHom (fun g => hη g) t G.e d0 r hgauss F hu0
  have hBΛ : ∀ c : Y.T.K', c ∈ B → c ≠ 0 → Real.log ‖(c : P)‖ ∈ Λ := by
    intro c hc hc0
    have hcS : c ∈ closure ((Subfield.closure S : Subfield Y.T.K') : Set Y.T.K') := by
      rw [← hB]; exact hc
    have hcpos : 0 < ‖(c : P)‖ := norm_pos_iff.2 fun h => hc0 (Subtype.ext h)
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hcS ‖(c : P)‖ hcpos
    have hlt : ‖(c : P) - (b : P)‖ < ‖(c : P)‖ := by rw [dist_eq_norm] at hdist; exact hdist
    have hbn : ‖(b : P)‖ = ‖(c : P)‖ := by
      have e : (b : P) = (c : P) + -((c : P) - (b : P)) := by ring
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hlt.ne'), norm_neg,
        max_eq_left hlt.le]
    obtain ⟨u, hu, w, hw, huw⟩ := Subfield.mem_closure_iff.1 hb
    have hb0 : (b : P) ≠ 0 := fun h => by rw [h, norm_zero] at hbn; exact hcpos.ne' hbn.symm
    have hbP : (b : P) = (u : P) / (w : P) := by rw [← huw]; exact map_div₀ Y.T.K'.subtype u w
    have hw0 : (w : P) ≠ 0 := fun h => hb0 (by rw [hbP, h, div_zero])
    have hu0 : (u : P) ≠ 0 := fun h => hb0 (by rw [hbP, h, zero_div])
    rw [← hbn, hbP, norm_div, Real.log_div (norm_ne_zero_iff.2 hu0) (norm_ne_zero_iff.2 hw0)]
    exact Λ.sub_mem (hlogS u hu hu0) (hlogS w hw hw0)
  obtain ⟨m, hm⟩ := exists_factorial_mul_log_norm_mem_of_isIntegral Y.T.K' B θ hsep.isIntegral Λ hBΛ
  have hsepΛ : ∀ δ : ℝ, δ ≠ 0 → ∃ e1 : ℕ, ∀ e, e1 ≤ e → ∀ z ∈ K₂.map Y.T.K'.subtype, z ≠ 0 →
      Real.log ‖z‖ ≠ δ / (p : ℝ) ^ e := by
    intro δ hδ
    have hμ : (m.factorial : ℝ) * δ ≠ 0 := mul_ne_zero (by exact_mod_cast m.factorial_ne_zero) hδ
    obtain ⟨e1, he1⟩ := exists_div_pow_notMem_span_int _ hp.out.one_lt _ hμ
    refine ⟨e1, fun e he z hz hz0 heq => he1 e he ?_⟩
    obtain ⟨y, hy, rfl⟩ := hz
    have hy0 : y ≠ 0 := fun h => hz0 (by rw [h]; rfl)
    have hmem := hm y (hK₂ ▸ hy) hy0
    rw [mul_div_assoc, ← heq]
    exact hmem
  have ht0 : ∀ i, (tK i : P) ≠ 0 := fun i h => ne_zero_of_isPBasis hF.pb _ ((map_eq_zero η).1 (by rw [← htK]; exact h))
  refine isGaussSection_of_isMonomialOrthogonal (K₂.map Y.T.K'.subtype) Y.T.K' (fun x hx => by obtain ⟨y, _, rfl⟩ := hx; exact y.2)
    (fun i => (tK i : P)) ht0 ?_ (fun c hc J => hOr (fun I => ⟨c I, hc I⟩) J) π (fun a => Y.T.le₁ (hπ a).1)
    (fun a => (hπ a).2) hsepΛ
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨a, ha, -⟩ := hPB ⟨y, hy⟩
  refine ⟨fun I => ((a I : Y.T.K') : P), fun I => ⟨a I, (a I).2, rfl⟩, ?_⟩
  have h1 := congrArg (fun z : K₂ => ((z : Y.T.K') : P)) ha
  simp only at h1
  rw [Subfield.subtype_apply, h1]
  push_cast
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [monomial, htK2, htK]

theorem residueAlgIndependentNormalizedGenerators [CharP k p] : ResidueAlgIndependentNormalizedGenerators k p := residueAlgIndependent_of_separableExtensionGaussIsometric k p (separableExtensionGaussIsometric k p)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
