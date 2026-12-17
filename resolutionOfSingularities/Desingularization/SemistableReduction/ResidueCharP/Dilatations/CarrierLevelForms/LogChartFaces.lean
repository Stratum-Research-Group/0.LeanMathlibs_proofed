import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TermIdealSpanFlatness
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r s : ℕ}

def IsFace (Q F : Set (k × (Fin r → ℤ))) : Prop :=
  F ⊆ nonzeroPairs Q ∧ ((1 : k), (0 : Fin r → ℤ)) ∈ F ∧ ∀ q ∈ nonzeroPairs Q, ∀ q' ∈ nonzeroPairs Q, (pairMul q q' ∈ F ↔ q ∈ F ∧ q' ∈ F)

def FacePrimesArePrime (Q : Set (k × (Fin r → ℤ))) (e : Fin r → Kˣ) (S : Subalgebra vk.integer K) : Prop :=
  ∀ F', IsFace Q F' → unitFace Q e S ⊆ F' → (1 : K) ∉ termIdealSpan e (nonzeroPairs Q \ F') S ∧
    ∀ x ∈ S, ∀ y ∈ S, x * y ∈ termIdealSpan e (nonzeroPairs Q \ F') S → x ∈ termIdealSpan e (nonzeroPairs Q \ F') S ∨ y ∈ termIdealSpan e (nonzeroPairs Q \ F') S

def IsSaturated (Q 𝔟 F : Set (k × (Fin r → ℤ))) : Prop := ∀ q ∈ nonzeroPairs Q, ∀ u ∈ F, pairMul q u ∈ 𝔟 → q ∈ 𝔟

structure ChartHypotheses (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (Q : Set (k × (Fin r → ℤ))) (e : Fin r → Kˣ) (z : Fin s → K) (S : Subalgebra vk.integer K) : Prop where
  mon : IsValuedMonoid vk Q
  ind : LinearIndependent k (basisElem e z)
  le : monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) ≤ S
  flat : FlatEquational (monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K)) S
  loc : span S (nonunitsIn S) = nonunitsIn S
  noeth : IsNoetherianRing S

variable {Q 𝔞 𝔟 : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {z : Fin s → K} {S S' : Subalgebra vk.integer K}

theorem isUnitIn_one : IsUnitIn S (1 : K) := ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩

theorem isUnitIn_mul {a b : K} (ha : IsUnitIn S a) (hb : IsUnitIn S b) : IsUnitIn S (a * b) :=
  ⟨S.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact S.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_mono {a : K} (h : S ≤ S') (ha : IsUnitIn S a) : IsUnitIn S' a := ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem unitFace_mono (h : S ≤ S') : unitFace Q e S ⊆ unitFace Q e S' := fun _ hq => ⟨hq.1, isUnitIn_mono h hq.2⟩

theorem one_mem_unitFace (hQ : IsValuedMonoid vk Q) : ((1 : k), (0 : Fin r → ℤ)) ∈ unitFace Q e S :=
  ⟨one_mem_nonzeroPairs hQ, by rw [monomialTerm_one]; exact isUnitIn_one⟩

theorem pairMul_mem_unitFace (hQ : IsValuedMonoid vk Q) {u u' : k × (Fin r → ℤ)} (h : u ∈ unitFace Q e S) (h' : u' ∈ unitFace Q e S) : pairMul u u' ∈ unitFace Q e S :=
  ⟨pairMul_mem_nonzeroPairs hQ h.1 h'.1, by rw [monomialTerm_pairMul]; exact isUnitIn_mul h.2 h'.2⟩

theorem mem_span_of_le {T : Set K} (h : S ≤ S') {x : K} (hx : x ∈ span S T) : x ∈ span S' T := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span h
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ (⟨c, h c.2⟩ : S') hx

theorem monomialTerm_mul_mem_termIdealSpan_of_mem_colon (hQ : IsValuedMonoid vk Q) (h𝔟 : IsMonoidIdeal Q 𝔟) {q : k × (Fin r → ℤ)} (hq : q ∈ nonzeroPairs Q) {y : K} (hy : y ∈ termIdealSpan e (colon Q 𝔟 q) S) :
    monomialTerm e q * y ∈ termIdealSpan e 𝔟 S := by
  induction hy using Submodule.span_induction with
  | mem x h =>
    obtain ⟨q'', hq'', rfl⟩ := h
    rw [← monomialTerm_pairMul]; exact monomialTerm_mem_termIdealSpan hq''.2
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem_termIdealSpan hx hy
  | smul c x _ hx =>
    have : monomialTerm e q * (c • x) = (c : K) * (monomialTerm e q * x) := by rw [Subalgebra.smul_def]; ring
    rw [this]; exact mul_mem_termIdealSpan c.2 hx

theorem exists_monomialTerm_mul_sub_mem_termIdealSpan (C : ChartHypotheses vk Q e z S) (h𝔟 : IsMonoidIdeal Q 𝔟) {q₀ : k × (Fin r → ℤ)} {x : K}
    (hx : x ∈ termIdealSpan e {q' | q' ∈ nonzeroPairs Q ∧ (q' ∈ 𝔟 ∨ ∃ u ∈ unitFace Q e S', ∃ q'' ∈ nonzeroPairs Q, pairMul q' u = pairMul q₀ q'')} S) :
    ∃ u ∈ unitFace Q e S', ∃ y ∈ S, monomialTerm e u * x - monomialTerm e q₀ * y ∈ termIdealSpan e 𝔟 S := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨q', ⟨-, hq' | ⟨u, hu, q'', hq'', he⟩⟩, rfl⟩ := h
    · refine ⟨(1, 0), one_mem_unitFace C.mon, 0, S.zero_mem, ?_⟩
      rw [monomialTerm_one, one_mul, mul_zero, sub_zero]; exact monomialTerm_mem_termIdealSpan hq'
    · refine ⟨u, hu, monomialTerm e q'', C.le (monomialTerm_mem_monoidTermAlgebra hq''.1), ?_⟩
      rw [mul_comm, ← monomialTerm_pairMul, ← monomialTerm_pairMul, he, sub_self]; exact Submodule.zero_mem _
  | zero => exact ⟨(1, 0), one_mem_unitFace C.mon, 0, S.zero_mem, by rw [mul_zero, mul_zero, sub_zero]; exact Submodule.zero_mem _⟩
  | add x₁ x₂ _ _ h1 h2 =>
    obtain ⟨u₁, hu₁, y₁, hy₁, h₁⟩ := h1
    obtain ⟨u₂, hu₂, y₂, hy₂, h₂⟩ := h2
    refine ⟨pairMul u₁ u₂, pairMul_mem_unitFace C.mon hu₁ hu₂, monomialTerm e u₂ * y₁ + monomialTerm e u₁ * y₂,
      S.add_mem (S.mul_mem (C.le (monomialTerm_mem_monoidTermAlgebra hu₂.1.1)) hy₁) (S.mul_mem (C.le (monomialTerm_mem_monoidTermAlgebra hu₁.1.1)) hy₂), ?_⟩
    have : monomialTerm e (pairMul u₁ u₂) * (x₁ + x₂) - monomialTerm e q₀ * (monomialTerm e u₂ * y₁ + monomialTerm e u₁ * y₂) =
        monomialTerm e u₂ * (monomialTerm e u₁ * x₁ - monomialTerm e q₀ * y₁) + monomialTerm e u₁ * (monomialTerm e u₂ * x₂ - monomialTerm e q₀ * y₂) := by
      rw [monomialTerm_pairMul]; ring
    rw [this]
    exact add_mem_termIdealSpan (mul_mem_termIdealSpan (C.le (monomialTerm_mem_monoidTermAlgebra hu₂.1.1)) h₁) (mul_mem_termIdealSpan (C.le (monomialTerm_mem_monoidTermAlgebra hu₁.1.1)) h₂)
  | smul c x _ hx =>
    obtain ⟨u, hu, y, hy, h⟩ := hx
    refine ⟨u, hu, (c : K) * y, S.mul_mem c.2 hy, ?_⟩
    have : monomialTerm e u * (c • x) - monomialTerm e q₀ * ((c : K) * y) = (c : K) * (monomialTerm e u * x - monomialTerm e q₀ * y) := by
      rw [Subalgebra.smul_def]; ring
    rw [this]; exact mul_mem_termIdealSpan c.2 h

noncomputable def termIdeal (e : Fin r → Kˣ) (𝔟 : Set (k × (Fin r → ℤ))) (S : Subalgebra vk.integer K) : Ideal S :=
  (Submodule.span S {x | ∃ q ∈ 𝔟, x = monomialTerm e q}).comap (Algebra.linearMap S K)

theorem termIdeal_mono (h : 𝔞 ⊆ 𝔟) : termIdeal e 𝔞 S ≤ termIdeal e 𝔟 S := fun _ hx => termIdealSpan_mono h hx

theorem mem_termIdealSpan_of_isUnitIn_mul_mem (C : ChartHypotheses vk Q e z S) (hPr : FacePrimesArePrime Q e S) (hSS' : S ≤ S') (hloc' : span S' (nonunitsIn S') = nonunitsIn S') :
    ∀ 𝔟, IsMonoidIdeal Q 𝔟 → IsSaturated Q 𝔟 (unitFace Q e S') → ∀ b ∈ S, IsUnitIn S' b → ∀ x ∈ S, b * x ∈ termIdealSpan e 𝔟 S → x ∈ termIdealSpan e 𝔟 S := by
  have hN : IsNoetherian S S := C.noeth
  have hQ := C.mon
  suffices H : ∀ I : Ideal S, ∀ 𝔟, IsMonoidIdeal Q 𝔟 → IsSaturated Q 𝔟 (unitFace Q e S') → termIdeal e 𝔟 S = I →
      ∀ b ∈ S, IsUnitIn S' b → ∀ x ∈ S, b * x ∈ termIdealSpan e 𝔟 S → x ∈ termIdealSpan e 𝔟 S from fun 𝔟 h1 h2 => H _ 𝔟 h1 h2 rfl
  intro I
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  intro 𝔟 h𝔟 hsat hJ b hb hbU x hx hbx
  have hsatS : ∀ q ∈ nonzeroPairs Q, ∀ u ∈ unitFace Q e S, pairMul q u ∈ 𝔟 → q ∈ 𝔟 := fun q hq u hu h => hsat q hq u (unitFace_mono hSS' hu) h
  by_cases hall : ∀ q ∈ nonzeroPairs Q, q ∈ 𝔟
  · have h1 : (1 : K) ∈ termIdealSpan e 𝔟 S := by rw [← monomialTerm_one (k := k) e]; exact monomialTerm_mem_termIdealSpan (hall _ (one_mem_nonzeroPairs hQ))
    rw [← mul_one x]; exact mul_mem_termIdealSpan hx h1
  push Not at hall
  obtain ⟨_, ⟨q₀, hq₀, hq₀b, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {I' | ∃ q ∈ nonzeroPairs Q, q ∉ 𝔟 ∧ I' = termIdeal e (colon Q 𝔟 q) S} (by obtain ⟨q, hq, hqb⟩ := hall; exact ⟨_, q, hq, hqb, rfl⟩)
  have hinj : ∀ q₁ ∈ nonzeroPairs Q, termIdeal e (colon Q 𝔟 q₀) S = termIdeal e (colon Q 𝔟 q₁) S → ∀ q₂ ∈ colon Q 𝔟 q₁, q₂ ∈ colon Q 𝔟 q₀ := by
    intro q₁ _ hJ q₂ hq₂
    have h1 : (⟨monomialTerm e q₂, C.le (monomialTerm_mem_monoidTermAlgebra hq₂.1.1)⟩ : S) ∈ termIdeal e (colon Q 𝔟 q₀) S := by
      rw [hJ]; exact monomialTerm_mem_termIdealSpan hq₂
    obtain ⟨u, hu, hpu⟩ := exists_unitFace_pairMul_mem_of_monomialTerm_mem hQ C.ind (isMonoidIdeal_colon hQ h𝔟 q₀) C.le C.flat C.loc hq₂.1 h1
    refine ⟨hq₂.1, hsatS _ (pairMul_mem_nonzeroPairs hQ hq₀ hq₂.1) u hu ?_⟩
    rw [pairMul_assoc]; exact hpu.2
  have hkey : ∀ q₁ ∈ nonzeroPairs Q, pairMul q₀ q₁ ∉ 𝔟 → ∀ q₂ ∈ nonzeroPairs Q, pairMul (pairMul q₀ q₁) q₂ ∈ 𝔟 → pairMul q₀ q₂ ∈ 𝔟 := by
    intro q₁ hq₁ hn q₂ hq₂ h
    have hle : termIdeal e (colon Q 𝔟 q₀) S ≤ termIdeal e (colon Q 𝔟 (pairMul q₀ q₁)) S := by
      refine termIdeal_mono fun q'' hq'' => ⟨hq''.1, ?_⟩
      rw [pairMul_assoc, pairMul_comm q₁, ← pairMul_assoc]; exact h𝔟.2 _ hq''.2 _ hq₁
    have heq : termIdeal e (colon Q 𝔟 q₀) S = termIdeal e (colon Q 𝔟 (pairMul q₀ q₁)) S :=
      hle.eq_of_not_lt (hmax _ ⟨_, pairMul_mem_nonzeroPairs hQ hq₀ hq₁, hn, rfl⟩)
    exact (hinj _ (pairMul_mem_nonzeroPairs hQ hq₀ hq₁) heq q₂ ⟨hq₂, h⟩).2
  have hface : IsFace Q (nonzeroPairs Q \ colon Q 𝔟 q₀) := by
    refine ⟨Set.diff_subset, ⟨one_mem_nonzeroPairs hQ, fun h => hq₀b (by rw [← pairMul_one q₀]; exact h.2)⟩, fun q hq q' hq' => ⟨?_, ?_⟩⟩
    · rintro ⟨-, hn⟩
      refine ⟨⟨hq, fun h => hn ⟨pairMul_mem_nonzeroPairs hQ hq hq', ?_⟩⟩, ⟨hq', fun h => hn ⟨pairMul_mem_nonzeroPairs hQ hq hq', ?_⟩⟩⟩
      · rw [← pairMul_assoc]; exact h𝔟.2 _ h.2 _ hq'
      · rw [pairMul_comm q, ← pairMul_assoc]; exact h𝔟.2 _ h.2 _ hq
    · rintro ⟨⟨-, hn⟩, ⟨-, hn'⟩⟩
      refine ⟨pairMul_mem_nonzeroPairs hQ hq hq', fun h => hn' ⟨hq', hkey q hq (fun h' => hn ⟨hq, h'⟩) q' hq' ?_⟩⟩
      rw [pairMul_assoc]; exact h.2
  have hdiff : nonzeroPairs Q \ (nonzeroPairs Q \ colon Q 𝔟 q₀) = colon Q 𝔟 q₀ := Set.diff_diff_cancel_left fun _ h => h.1
  have hunits : unitFace Q e S ⊆ nonzeroPairs Q \ colon Q 𝔟 q₀ :=
    fun u hu => ⟨hu.1, fun h => hq₀b (hsatS _ hq₀ u hu h.2)⟩
  obtain ⟨-, hprime⟩ := hPr _ hface hunits
  rw [hdiff] at hprime
  set 𝔟₁ := {q' | q' ∈ nonzeroPairs Q ∧ (q' ∈ 𝔟 ∨ ∃ u ∈ unitFace Q e S', ∃ q'' ∈ nonzeroPairs Q, pairMul q' u = pairMul q₀ q'')} with h𝔟₁def
  have h𝔟₁ : IsMonoidIdeal Q 𝔟₁ := by
    refine ⟨fun _ h => h.1, fun q' hq' p hp => ⟨pairMul_mem_nonzeroPairs hQ hq'.1 hp, ?_⟩⟩
    rcases hq'.2 with h | ⟨u, hu, q'', hq'', he⟩
    · exact Or.inl (h𝔟.2 _ h _ hp)
    · refine Or.inr ⟨u, hu, pairMul q'' p, pairMul_mem_nonzeroPairs hQ hq'' hp, ?_⟩
      rw [pairMul_assoc, pairMul_comm p, ← pairMul_assoc, he, pairMul_assoc]
  have hsat₁ : IsSaturated Q 𝔟₁ (unitFace Q e S') := by
    intro q' hq' u' hu' h
    refine ⟨hq', ?_⟩
    rcases h.2 with h | ⟨u, hu, q'', hq'', he⟩
    · exact Or.inl (hsat _ hq' _ hu' h)
    · exact Or.inr ⟨pairMul u' u, pairMul_mem_unitFace hQ hu' hu, q'', hq'', by rw [← pairMul_assoc, he]⟩
  have hsub : 𝔟 ⊆ 𝔟₁ := fun q hq => ⟨h𝔟.1 hq, Or.inl hq⟩
  have hq₀₁ : q₀ ∈ 𝔟₁ := ⟨hq₀, Or.inr ⟨(1, 0), one_mem_unitFace hQ, (1, 0), one_mem_nonzeroPairs hQ, rfl⟩⟩
  have hlt : I < termIdeal e 𝔟₁ S := by
    rw [← hJ]
    refine lt_of_le_of_ne (termIdeal_mono hsub) fun heq => hq₀b ?_
    have h1 : (⟨monomialTerm e q₀, C.le (monomialTerm_mem_monoidTermAlgebra hq₀.1)⟩ : S) ∈ termIdeal e 𝔟 S := by rw [heq]; exact monomialTerm_mem_termIdealSpan hq₀₁
    obtain ⟨u, hu, hpu⟩ := exists_unitFace_pairMul_mem_of_monomialTerm_mem hQ C.ind h𝔟 C.le C.flat C.loc hq₀ h1
    exact hsatS _ hq₀ u hu hpu
  have hx₁ : x ∈ termIdealSpan e 𝔟₁ S := IH _ hlt 𝔟₁ h𝔟₁ hsat₁ rfl b hb hbU x hx (termIdealSpan_mono hsub hbx)
  obtain ⟨u, hu, y, hy, hd⟩ := exists_monomialTerm_mul_sub_mem_termIdealSpan (S' := S') C h𝔟 hx₁
  have hby : monomialTerm e q₀ * (b * y) ∈ termIdealSpan e 𝔟 S := by
    have : monomialTerm e q₀ * (b * y) = monomialTerm e u * (b * x) - b * (monomialTerm e u * x - monomialTerm e q₀ * y) := by ring
    rw [this]
    exact sub_mem_termIdealSpan (mul_mem_termIdealSpan (C.le (monomialTerm_mem_monoidTermAlgebra hu.1.1)) hbx) (mul_mem_termIdealSpan hb hd)
  rcases hprime b hb y hy (mem_termIdealSpan_colon_of_monomialTerm_mul_mem hQ C.ind h𝔟 C.le C.flat hq₀ (S.mul_mem hb hy) hby) with hbP | hyP
  · exfalso
    have hsub' : termIdealSpan e (colon Q 𝔟 q₀) S ⊆ nonunitsIn S' := by
      intro w hw
      rw [← hloc']
      refine mem_span_of_le hSS' (Submodule.span_mono ?_ hw)
      rintro _ ⟨q'', hq'', rfl⟩
      exact ⟨hSS' (C.le (monomialTerm_mem_monoidTermAlgebra hq''.1.1)), fun hU => hq₀b (hsat _ hq₀ q'' ⟨hq''.1, hU⟩ hq''.2)⟩
    exact (hsub' hbP).2 hbU
  · have h1 : monomialTerm e u * x ∈ termIdealSpan e 𝔟 S := by
      have : monomialTerm e u * x = (monomialTerm e u * x - monomialTerm e q₀ * y) + monomialTerm e q₀ * y := by ring
      rw [this]; exact add_mem_termIdealSpan hd (monomialTerm_mul_mem_termIdealSpan_of_mem_colon hQ h𝔟 hq₀ hyP)
    have h2 := mem_termIdealSpan_colon_of_monomialTerm_mul_mem hQ C.ind h𝔟 C.le C.flat hu.1 hx h1
    refine termIdealSpan_mono ?_ h2
    intro q'' hq''
    refine hsat _ hq''.1 u hu ?_
    rw [pairMul_comm]; exact hq''.2

theorem inter_termIdealSpan_eq (C : ChartHypotheses vk Q e z S) (hPr : FacePrimesArePrime Q e S) (hSS' : S ≤ S') (hloc' : span S' (nonunitsIn S') = nonunitsIn S')
    (hL : ∀ {T : Set K} {x : K}, x ∈ span S' T → ∃ b ∈ S, IsUnitIn S' b ∧ b * x ∈ span S T)
    (h𝔞 : IsMonoidIdeal Q 𝔞) :
    (S : Set K) ∩ termIdealSpan e 𝔞 S' = termIdealSpan e {q | q ∈ nonzeroPairs Q ∧ ∃ u ∈ unitFace Q e S', pairMul q u ∈ 𝔞} S := by
  have hQ := C.mon
  have hid : IsMonoidIdeal Q {q | q ∈ nonzeroPairs Q ∧ ∃ u ∈ unitFace Q e S', pairMul q u ∈ 𝔞} := by
    refine ⟨fun _ h => h.1, fun q hq p hp => ⟨pairMul_mem_nonzeroPairs hQ hq.1 hp, ?_⟩⟩
    obtain ⟨u, hu, h⟩ := hq.2
    refine ⟨u, hu, ?_⟩
    rw [pairMul_assoc, pairMul_comm p, ← pairMul_assoc]; exact h𝔞.2 _ h _ hp
  have hsat : IsSaturated Q {q | q ∈ nonzeroPairs Q ∧ ∃ u ∈ unitFace Q e S', pairMul q u ∈ 𝔞} (unitFace Q e S') := by
    intro q hq u' hu' h
    obtain ⟨u, hu, h⟩ := h.2
    exact ⟨hq, pairMul u' u, pairMul_mem_unitFace hQ hu' hu, by rw [← pairMul_assoc]; exact h⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hx'⟩
    obtain ⟨b, hb, hbU, hbx⟩ := hL hx'
    refine mem_termIdealSpan_of_isUnitIn_mul_mem C hPr hSS' hloc' _ hid hsat b hb hbU x hx (termIdealSpan_mono ?_ hbx)
    exact fun q hq => ⟨h𝔞.1 hq, (1, 0), one_mem_unitFace hQ, by rw [pairMul_one]; exact hq⟩
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨q, ⟨hq, u, hu, hqu⟩, rfl⟩ := h
      refine ⟨C.le (monomialTerm_mem_monoidTermAlgebra hq.1), ?_⟩
      have : monomialTerm e q = (monomialTerm e u)⁻¹ * monomialTerm e (pairMul q u) := by
        rw [monomialTerm_pairMul, mul_comm (monomialTerm e q), ← mul_assoc, inv_mul_cancel₀ hu.2.2.1, one_mul]
      rw [this]; exact Submodule.smul_mem _ (⟨_, hu.2.2.2⟩ : S') (monomialTerm_mem_termIdealSpan hqu)
    | zero => exact ⟨S.zero_mem, Submodule.zero_mem _⟩
    | add x y _ _ hx hy => exact ⟨S.add_mem hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
    | smul c x _ hx => exact ⟨by rw [Subalgebra.smul_def]; exact S.mul_mem c.2 hx.1, Submodule.smul_mem _ (⟨c, hSS' c.2⟩ : S') hx.2⟩

end Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness
