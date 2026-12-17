import Foliation.AllRanks.Global.InvariantIdeals.SeidenbergBlowupCharts

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Abs

variable {L : Type*} [Field L]

lemma dlog_pow (D : L → L) (hmul : ∀ x y, D (x * y) = x * D y + y * D x) {s : L} (hs : s ≠ 0) :
    ∀ n : ℕ, D (s ^ n) / s ^ n = n * (D s / s)
  | 0 => by simp [leibniz_map_one D hmul]
  | n + 1 => by
    rw [pow_succ, dlog_mul D hmul (pow_ne_zero n hs) hs, dlog_pow D hmul hs n]
    push_cast; ring

lemma val_nonneg_mul (μ : AddValuation L (WithTop ℤ)) {x y : L} (hx : 0 ≤ μ x) (hy : 0 ≤ μ y) : 0 ≤ μ (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

lemma val_nonneg_add (μ : AddValuation L (WithTop ℤ)) {x y : L} (hx : 0 ≤ μ x) (hy : 0 ≤ μ y) : 0 ≤ μ (x + y) :=
  le_trans (le_min hx hy) (AddValuation.map_add μ _ _)

lemma val_nonneg_sub (μ : AddValuation L (WithTop ℤ)) {x y : L} (hx : 0 ≤ μ x) (hy : 0 ≤ μ y) : 0 ≤ μ (x - y) :=
  le_trans (le_min hx hy) (AddValuation.map_sub μ _ _)

lemma exists_val_eq_coe (μ : AddValuation L (WithTop ℤ)) {x : L} (hx : x ≠ 0) : ∃ n : ℤ, μ x = n := by
  have h1 : μ x ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hx
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h1
  exact ⟨n, hn.symm⟩

lemma val_pos_mul_uniformizer (μ : AddValuation L (WithTop ℤ)) {w s : L} (hs : μ s = ((1 : ℤ) : WithTop ℤ))
    (hw : 0 ≤ μ w) : 0 < μ (w * s) := by
  rw [AddValuation.map_mul, hs]
  cases h : μ w with
  | top => simp
  | coe b =>
    rw [h] at hw
    have hb : (0 : ℤ) ≤ b := by exact_mod_cast hw
    rw [← WithTop.coe_add]
    exact_mod_cast (by omega : (0 : ℤ) < b + 1)

theorem dlog_uniformizer_nonneg (μ : AddValuation L (WithTop ℤ)) (D : L → L) (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hO : ∀ x, 0 ≤ μ x → 0 ≤ μ (D x)) (hnat : ∀ n : ℕ, 0 < n → μ (n : L) = 0)
    (s : L) (hs : μ s = ((1 : ℤ) : WithTop ℤ)) (a : L) (ha0 : a ≠ 0) (ha : 0 < μ a) (hDa : 0 ≤ μ (D a / a)) :
    0 ≤ μ (D s / s) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hs
    exact WithTop.top_ne_coe hs
  obtain ⟨m, hm⟩ := exists_val_eq_coe μ ha0
  have hmpos : (0 : ℤ) < m := by rw [hm] at ha; exact_mod_cast ha
  set M : ℕ := m.toNat with hMdef
  have hMm : (M : ℤ) = m := Int.toNat_of_nonneg hmpos.le
  have hMpos : 0 < M := by omega
  set u := a / s ^ M with hudef
  have hsM : s ^ M ≠ 0 := pow_ne_zero M hs0
  have hu0 : u ≠ 0 := div_ne_zero ha0 hsM
  have hμsM : μ (s ^ M) = ((M : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, hs, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  have hμu : μ u = 0 := by
    rw [hudef, AddValuation.map_div, hm, hμsM, ← WithTop.LinearOrderedAddCommGroup.coe_sub, hMm, sub_self]
    rfl
  have hDu : 0 ≤ μ (D u / u) := by
    rw [AddValuation.map_div, hμu, sub_zero]
    exact hO u (by rw [hμu])
  have hau : a = u * s ^ M := by rw [hudef, div_mul_cancel₀ a hsM]
  have hdl : D a / a = D u / u + (M : L) * (D s / s) := by
    rw [hau, dlog_mul D hmul hu0 hsM, dlog_pow D hmul hs0 M]
  have hkey : (M : L) * (D s / s) = D a / a - D u / u := by rw [hdl]; ring
  have h1 : 0 ≤ μ ((M : L) * (D s / s)) := by rw [hkey]; exact val_nonneg_sub μ hDa hDu
  rw [AddValuation.map_mul, hnat M hMpos, zero_add] at h1
  exact h1

theorem map_maximalIdeal_of_dlog_uniformizer (μ : AddValuation L (WithTop ℤ)) (D : L → L) (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (hO : ∀ x, 0 ≤ μ x → 0 ≤ μ (D x)) (s : L) (hs : μ s = ((1 : ℤ) : WithTop ℤ)) (hDs : 0 ≤ μ (D s / s)) :
    ∀ x, 0 < μ x → 0 < μ (D x) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hs
    exact WithTop.top_ne_coe hs
  intro x hx
  by_cases hx0 : x = 0
  · have h0 : D 0 = 0 := by
      have := hmul 0 0
      simpa using this
    rw [hx0, h0, AddValuation.map_zero]
    exact WithTop.coe_lt_top 0
  obtain ⟨n, hn⟩ := exists_val_eq_coe μ hx0
  have hnpos : (0 : ℤ) < n := by rw [hn] at hx; exact_mod_cast hx
  set y := x / s with hydef
  have hy : 0 ≤ μ y := by
    rw [hydef, AddValuation.map_div, hn, hs, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
    exact_mod_cast (by omega : (0 : ℤ) ≤ n - 1)
  have hxy : x = y * s := by rw [hydef, div_mul_cancel₀ x hs0]
  have hDx : D x = (y * (D s / s) + D y) * s := by
    rw [hxy, hmul]
    field_simp
  rw [hDx]
  apply val_pos_mul_uniformizer μ hs
  exact val_nonneg_add μ (val_nonneg_mul μ hy hDs) (hO y hy)

end Abs

section Rees

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem self_le_localizationAt (A : Subalgebra k E) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt_of_not_mem {A : Subalgebra k E} {p : Ideal A} (b : A) (hb : b ∉ p) : (b : E)⁻¹ ∈ localizationAt A p :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k E} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : E) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]; exact p.zero_mem

theorem mem_localizationAt_iff_div {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) {x : E} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = (a : E) / b := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  constructor
  · intro hx
    unfold localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap c => exact ⟨algebraMap k A c, 1, h1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hb')]
      push_cast; ring
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      rw [div_mul_div_comm]; push_cast; try rfl
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact (localizationAt A p).mul_mem (self_le_localizationAt A p a.2) (inv_mem_localizationAt_of_not_mem b hb)

theorem localizationAt_ideal_eq_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) :
    Statement.RationalCharts.localizationAt A p = localizationAt A p := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro z ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact (localizationAt A p).mul_mem (self_le_localizationAt A p a.2) (inv_mem_localizationAt_of_not_mem b hb)
  · apply Algebra.adjoin_le
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin ⟨⟨z, hz⟩, 1, h1, by simp⟩
    · exact Algebra.subset_adjoin ⟨1, b, hb, by simp⟩

theorem derivation_mem_localizationAt {A : Subalgebra k E} {p : Ideal A} (hp : p.IsPrime) (θ : Derivation k E E)
    (hθ : ∀ x ∈ A, θ x ∈ A) : ∀ x ∈ localizationAt A p, θ x ∈ localizationAt A p := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff_div hp).1 hx
  have hb0 := coe_ne_zero_of_not_mem hb
  rw [derivation_div θ _ _ hb0]
  have hbinv := inv_mem_localizationAt_of_not_mem b hb
  have ha := self_le_localizationAt A p a.2
  have hθa := self_le_localizationAt A p (hθ _ a.2)
  have hθb := self_le_localizationAt A p (hθ _ b.2)
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hθa hbinv)
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ha hbinv) (Subalgebra.mul_mem _ hθb hbinv))

theorem blowupChart_le_normalizedBlowupChart (C : Subalgebra k E) (I : Set E) (hI : I ⊆ C) (a : E) (ha : a ∈ spanIn C I) :
    blowupChart C I a ≤ normalizedBlowupChart C I a := by
  intro y hy
  unfold normalizedBlowupChart
  rw [← fractionFieldIn_blowupChart C I hI a ha]
  exact le_normalizationIn _ _ le_rfl hy

theorem mem_valuationLogDerivations_of_isReesValuation [CharZero k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (C : Subalgebra k E) (hfg : C.FG) (P I : Set E) (hI : I ⊆ C) (hS : IsIdealSpanStable K F C P I)
    (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) (hμ : IsReesValuation C I μ) :
    foliationLogDerivationExtensions K F C P ⊆ valuationLogDerivations (fractionFieldIn C) μ := by
  intro θ hθ
  obtain ⟨-, hθC, -⟩ := (mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ
  have hθI : ∀ x ∈ spanIn C I, θ x ∈ spanIn C I := hS θ hθ
  obtain ⟨hdiv, a, ha, ha0, Q, hQ, -, haQ, hO⟩ := hμ
  rw [localizationAt_ideal_eq_localizationAt hQ] at hO
  have hθN := derivation_mem_normalizedBlowupChart C hfg I hI a ha ha0 θ hθC hθI
  have hθO := derivation_mem_localizationAt hQ θ hθN
  have hDP : θ ∈ derivationsPreserving (fractionFieldIn C) := fun x hx => der_mem_fractionFieldIn C θ hθC hx

  have memO : ∀ x : fractionFieldIn C, 0 ≤ μ x ↔ (x : E) ∈ localizationAt (normalizedBlowupChart C I a) Q := by
    intro x
    constructor
    · intro h
      have h' : (x : E) ∈ valuationRingIn (fractionFieldIn C) μ := ⟨x.2, h⟩
      rw [hO] at h'
      exact h'
    · intro h
      have h' : (x : E) ∈ (localizationAt (normalizedBlowupChart C I a) Q : Set E) := h
      rw [← hO] at h'
      obtain ⟨h'', hv⟩ := h'
      exact hv
  set D := restrictDerivationFun (fractionFieldIn C) θ hDP with hDdef
  have hmulD : ∀ x y, D (x * y) = x * D y + y * D x := restrictDerivationFun_mul (fractionFieldIn C) θ hDP
  have hOD : ∀ x, 0 ≤ μ x → 0 ≤ μ (D x) := by
    intro x hx
    rw [memO] at hx ⊢
    exact hθO _ hx
  have hnat : ∀ n : ℕ, 0 < n → μ (n : fractionFieldIn C) = 0 := by
    intro n hn
    have := hdiv.1 (n : k) (by exact_mod_cast hn.ne')
    simpa using this
  obtain ⟨s, hs⟩ := hdiv.2.1 1
  have haC : a ∈ C := spanIn_sub C hI ha
  set aK : fractionFieldIn C := ⟨a, mem_fractionFieldIn_of_mem C haC⟩ with haKdef
  have haK0 : aK ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have haN : a ∈ normalizedBlowupChart C I a := le_normalizedBlowupChart C I hI a ha haC
  have haQ' : (⟨a, haN⟩ : normalizedBlowupChart C I a) ∈ Q := haQ _ rfl
  have haO : 0 ≤ μ aK := (memO aK).2 (self_le_localizationAt _ Q haN)
  have hapos : 0 < μ aK := by
    rcases lt_or_eq_of_le haO with h | h
    · exact h
    · exfalso
      have hinv : 0 ≤ μ aK⁻¹ := by rw [AddValuation.map_inv, ← h, neg_zero]
      rw [memO] at hinv
      obtain ⟨c, b, hb, hcb⟩ := (mem_localizationAt_iff_div hQ).1 hinv
      apply hb
      have hb0 := coe_ne_zero_of_not_mem hb
      have e : (b : E) = a * c := by
        have : (a : E)⁻¹ = (c : E) / b := hcb
        field_simp at this
        linear_combination this
      have : b = ⟨a, haN⟩ * c := Subtype.ext (by rw [e]; rfl)
      rw [this]
      exact Q.mul_mem_right c haQ'
  have hDa : 0 ≤ μ (D aK / aK) := by
    rw [memO]
    have h1 : θ a / a ∈ blowupChart C I a := div_mem_blowupChart C I a (hθI a ha)
    have h2 := self_le_localizationAt _ Q (blowupChart_le_normalizedBlowupChart C I hI a ha h1)
    simpa [hDdef, restrictDerivationFun, haKdef] using h2
  have hDs := dlog_uniformizer_nonneg μ D hmulD hOD hnat s hs aK haK0 hapos hDa
  have hm := map_maximalIdeal_of_dlog_uniformizer μ D hmulD hOD s hs hDs
  refine ⟨hDP, ?_, ?_⟩
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hOD ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this
  · rintro x ⟨hx, hv⟩
    refine ⟨hDP x hx, ?_⟩
    have := hm ⟨x, hx⟩ hv
    simpa [hDdef, restrictDerivationFun] using this

end Rees

section L6a

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

open Statement.CompleteModels

theorem generators_subset_admissibleCover {A A₁ : Subalgebra k E} {P : Set E} (hPA : P ⊆ A) (hadm : IsAdmissibleCover A A₁ P) : P ⊆ A₁ := by
  obtain ⟨-, L, h, -, rfl, -⟩ := hadm
  exact fun x hx => le_normalizationIn A L h (hPA hx)

theorem stableIdeal_blowup_logarithmic : StableIdealBlowupLogDerivations.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood I hI hcos hS
  obtain ⟨hfg, hnorm⟩ := admissibleCover_fg_integrallyClosed hA hgood.1
  have hPA₁ : P ⊆ A₁ := generators_subset_admissibleCover hPA hgood.1
  refine ⟨fun a ha ha0 θ hθ => ⟨?_, ?_⟩, fun μ hμ => mem_valuationLogDerivations_of_isReesValuation K F A₁ hfg P I hI hS μ hμ,
    fun n _ => isIntegralClosureStable_idealPowSet K F A₁ P I hfg hnorm hI hS n⟩
  · obtain ⟨-, hθC, -⟩ := (mem_foliationLogDerivationExtensions_iff K F A₁ P θ).1 hθ
    exact derivation_mem_normalizedBlowupChart A₁ hfg I hI a ha ha0 θ hθC (hS θ hθ)
  · obtain ⟨-, hθC, hθP⟩ := (mem_foliationLogDerivationExtensions_iff K F A₁ P θ).1 hθ
    exact derivation_mem_spanIn (normalizedBlowupChart A₁ I a) P θ (derivation_mem_normalizedBlowupChart A₁ hfg I hI a ha ha0 θ hθC (hS θ hθ))
      (fun p hp => spanIn_mono_ring (le_normalizedBlowupChart A₁ I hI a ha) (hθP p (hPA₁ hp) (Submodule.subset_span hp)))

end L6a

end Foliation.AllRanks.Global.InvariantIdeals
