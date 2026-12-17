import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecOfAway
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_valuation_uniformizer_pow_mul_le_one (c : k) : ∃ N : ℕ, vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ N * c) ≤ 1 := by
  by_cases hc : vk c = 0
  · exact ⟨0, by simp [hc]⟩
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hc)) (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk))
  refine ⟨n, ?_⟩
  rw [map_mul, map_pow]
  exact ((NNReal.lt_inv_iff_mul_lt hc).1 hn).le

theorem algebraMap_uniformizer_mem (A : Subalgebra vk.integer K) : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ A := by
  have h : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ∈ vk.integer := (Valuation.mem_integer_iff _ _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le
  exact A.algebraMap_mem (⟨_, h⟩ : vk.integer)

theorem exists_uniformizer_pow_mul_algebraMap_mem (A : Subalgebra vk.integer K) (c : k) :
    ∃ N : ℕ, algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N * algebraMap k K c ∈ A := by
  obtain ⟨N, hN⟩ := exists_valuation_uniformizer_pow_mul_le_one (vk := vk) c
  refine ⟨N, ?_⟩
  have h : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ N * c ∈ vk.integer := (Valuation.mem_integer_iff _ _).2 hN
  have := A.algebraMap_mem (⟨_, h⟩ : vk.integer)
  rw [← map_pow, ← map_mul]; exact this

theorem exists_uniformizer_pow_mul_mem_of_mem_adjoin {A : Subalgebra vk.integer K} {s : Set K} (hs : s ⊆ A) {x : K}
    (hx : x ∈ Algebra.adjoin k s) : ∃ N : ℕ, algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N * x ∈ A := by
  have hp := algebraMap_uniformizer_mem (vk := vk) A
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by simpa using hs hx⟩
  | algebraMap c => exact exists_uniformizer_pow_mul_algebraMap_mem A c
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨N + M, by convert add_mem (mul_mem (pow_mem hp M) hN) (mul_mem (pow_mem hp N) hM) using 1; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨N + M, by convert mul_mem hN hM using 1; ring⟩

theorem exists_finite_subset_uniformizer_pow_mul_mem_span {A : Subalgebra vk.integer K} (hA : A.FG) {T : Set K} (hT : T ⊆ A) :
    ∃ T₁ ⊆ T, T₁.Finite ∧ ∀ f ∈ T, ∃ N : ℕ,
      algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N * f ∈ (Submodule.span A T₁ : Set K) := by
  classical
  obtain ⟨s, hsA⟩ := hA
  have hs : (s : Set K) ⊆ A := fun x hx => hsA ▸ Algebra.subset_adjoin hx
  obtain ⟨B, hB⟩ : ∃ B : Subalgebra k K, B = Algebra.adjoin k (s : Set K) := ⟨_, rfl⟩
  have hAB : ∀ x ∈ A, x ∈ B := by
    intro x hx
    rw [← hsA] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hB ▸ Algebra.subset_adjoin hy
    | algebraMap c => exact B.algebraMap_mem (c : k)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have : IsNoetherianRing B := isNoetherianRing_of_fg ⟨s, hB.symm⟩
  let T' : Set B := {x | (x : K) ∈ T}
  obtain ⟨F₀, hF₀, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T').1 (IsNoetherian.noetherian (Ideal.span T'))
  have hle : Ideal.span T' ≤ Ideal.span (F₀ : Set B) := hspan.le
  refine ⟨(fun x : B => (x : K)) '' (F₀ : Set B), ?_, (F₀.finite_toSet).image _, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hF₀ hx
  intro f hf
  have hfB : (⟨f, hAB f (hT hf)⟩ : B) ∈ Ideal.span (F₀ : Set B) := hle (Ideal.subset_span hf)
  have hp := algebraMap_uniformizer_mem (vk := vk) A
  suffices H : ∀ y : B, y ∈ Ideal.span (F₀ : Set B) → ∃ N : ℕ,
      algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N * (y : K) ∈ (Submodule.span A ((fun x : B => (x : K)) '' (F₀ : Set B)) : Set K) from H _ hfB
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span ⟨x, hx, rfl⟩⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (N + M) * ((x + y : B) : K) =
        (⟨_, pow_mem hp M⟩ : A) • (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N * (x : K)) +
        (⟨_, pow_mem hp N⟩ : A) • (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ M * (y : K)) := by
      simp only [Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul, AddMemClass.coe_add]; ring
    rw [this]; exact add_mem (Submodule.smul_mem _ _ hN) (Submodule.smul_mem _ _ hM)
  | smul a x _ hx =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := exists_uniformizer_pow_mul_mem_of_mem_adjoin (vk := vk) hs (by rw [← hB]; exact a.2)
    refine ⟨M + N, ?_⟩
    have : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ (M + N) * ((a • x : B) : K) =
        (⟨_, hM⟩ : A) • (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ^ N * (x : K)) := by
      simp only [Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul, AddMemClass.coe_add]; ring
    rw [this]; exact Submodule.smul_mem _ _ hN

theorem algebraMap_integer_apply (x : vk.integer) : algebraMap vk.integer K x = algebraMap k K (x : k) := rfl

def valuationLtOneIdeal : Ideal vk.integer where
  carrier := {c | vk (c : k) < 1}
  add_mem' {a b} ha hb := lt_of_le_of_lt (vk.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show vk ((c : k) * (x : k)) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hx

instance instIsMaximalValuationLtOneIdeal : (valuationLtOneIdeal (vk := vk)).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · change vk ((1 : vk.integer) : k) < 1 at h; simp at h
  · have h1 : vk (x : k) = 1 := le_antisymm x.2 (not_lt.1 hx)
    have hx0 : (x : k) ≠ 0 := fun h => by simp [h] at h1
    have hy : (x : k)⁻¹ ∈ vk.integer := by
      rw [Valuation.mem_integer_iff, map_inv₀, h1, inv_one]
    have : (1 : vk.integer) = ⟨_, hy⟩ * x := Subtype.ext (by simp [inv_mul_cancel₀ hx0])
    rw [this]; exact J.mul_mem_left _ hxJ

theorem mem_ideal_of_mem_span_of_forall_mem {A : Subalgebra vk.integer K} {T₁ : Set K} (p : Ideal A)
    (hT₁ : ∀ t ∈ T₁, ∃ h : t ∈ A, (⟨t, h⟩ : A) ∈ p) {z : K} (hz : z ∈ (Submodule.span A T₁ : Set K)) :
    ∃ h : z ∈ A, (⟨z, h⟩ : A) ∈ p := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hT₁ x hx
  | zero => exact ⟨zero_mem _, p.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx, hpx⟩ := hx
    obtain ⟨hy, hpy⟩ := hy
    exact ⟨add_mem hx hy, p.add_mem hpx hpy⟩
  | smul a x _ hx =>
    obtain ⟨hx, hpx⟩ := hx
    exact ⟨mul_mem a.2 hx, p.mul_mem_left a hpx⟩

theorem exists_finite_subset_forall_prime_uniformizer_mem {A : Subalgebra vk.integer K} (hA : A.FG) {T : Set K} (hT : T ⊆ A) :
    ∃ T₂ ⊆ T, T₂.Finite ∧ ∀ p : Ideal A, p.IsPrime →
      (⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), algebraMap_uniformizer_mem A⟩ : A) ∈ p →
      (∀ t ∈ T₂, ∃ h : t ∈ A, (⟨t, h⟩ : A) ∈ p) → ∀ f (hf : f ∈ T), (⟨f, hT hf⟩ : A) ∈ p := by
  classical
  obtain ⟨s, hsA⟩ := hA
  have hs : ∀ x ∈ (s : Set K), x ∈ A := fun x hx => hsA ▸ Algebra.subset_adjoin hx
  let I : Ideal A := Ideal.map (algebraMap vk.integer A) (valuationLtOneIdeal (vk := vk))
  let φ : (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) →+* A ⧸ I :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp (algebraMap vk.integer A))
      (fun c hc => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hc))
  let _ : Algebra (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (A ⧸ I) := φ.toAlgebra
  let S : Finset (A ⧸ I) := s.attach.image (fun x => Ideal.Quotient.mk I ⟨x.1, hs x.1 x.2⟩)
  have hgen : ∀ x (hx : x ∈ Algebra.adjoin vk.integer (s : Set K)),
      Ideal.Quotient.mk I ⟨x, hsA ▸ hx⟩ ∈ Algebra.adjoin (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (S : Set (A ⧸ I)) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩))
    | algebraMap c =>
      have : Ideal.Quotient.mk I ⟨algebraMap vk.integer K c, hsA ▸ Subalgebra.algebraMap_mem _ c⟩ =
          algebraMap (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (A ⧸ I) (Ideal.Quotient.mk _ c) := by
        show _ = φ (Ideal.Quotient.mk _ c)
        rw [Ideal.Quotient.lift_mk]; rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add x y hx' hy' hx hy =>
      have : Ideal.Quotient.mk I ⟨x + y, hsA ▸ add_mem hx' hy'⟩ =
          Ideal.Quotient.mk I ⟨x, hsA ▸ hx'⟩ + Ideal.Quotient.mk I ⟨y, hsA ▸ hy'⟩ := by rw [← RingHom.map_add]; rfl
      rw [this]; exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : Ideal.Quotient.mk I ⟨x * y, hsA ▸ mul_mem hx' hy'⟩ =
          Ideal.Quotient.mk I ⟨x, hsA ▸ hx'⟩ * Ideal.Quotient.mk I ⟨y, hsA ▸ hy'⟩ := by rw [← map_mul]; rfl
      rw [this]; exact mul_mem hx hy
  have hft : Algebra.FiniteType (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) (A ⧸ I) := by
    refine ⟨⟨S, eq_top_iff.2 fun y _ => ?_⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : (a : K) ∈ Algebra.adjoin vk.integer (s : Set K) := hsA.symm ▸ a.2
    exact hgen a ha
  have hκ : IsNoetherianRing (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) := by
    letI := Ideal.Quotient.field (valuationLtOneIdeal (vk := vk)); infer_instance
  have hN : IsNoetherianRing (A ⧸ I) := Algebra.FiniteType.isNoetherianRing (vk.integer ⧸ valuationLtOneIdeal (vk := vk)) _
  let TA : Set (A ⧸ I) := {y | ∃ f, ∃ hf : f ∈ T, y = Ideal.Quotient.mk I ⟨f, hT hf⟩}
  obtain ⟨F₀, hF₀', hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset TA).1 (IsNoetherian.noetherian (Ideal.span TA))
  have hle : Ideal.span TA ≤ Ideal.span (F₀ : Set (A ⧸ I)) := hspan.le
  have hF₀ : ∀ y ∈ (F₀ : Set (A ⧸ I)), y ∈ TA := fun y hy => hF₀' hy
  choose! pick hpickT hpick using hF₀
  refine ⟨pick '' (F₀ : Set (A ⧸ I)), fun x ⟨y, hy, hxy⟩ => hxy ▸ hpickT y hy, F₀.finite_toSet.image _, ?_⟩
  intro p hp hϖ hin f hf
  have h0 : 0 < vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)))
  have hIp : I ≤ p := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    change vk (c : k) < 1 at hc
    rw [Ideal.mem_comap]
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one h0 hc
    have hy : (c : k) ^ n / Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ∈ vk.integer := by
      rw [Valuation.mem_integer_iff, map_div₀, map_pow]
      exact div_le_one_of_le₀ hn.le h0.le
    have hcn : algebraMap vk.integer A c ^ n =
        (⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), algebraMap_uniformizer_mem A⟩ : A) * algebraMap vk.integer A ⟨_, hy⟩ := by
      apply Subtype.ext
      show (algebraMap vk.integer K c) ^ n = algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) * algebraMap vk.integer K ⟨_, hy⟩
      rw [algebraMap_integer_apply, algebraMap_integer_apply, ← map_pow, ← map_mul]; congr 1
      field_simp [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)]
    exact hp.mem_of_pow_mem n (hcn ▸ p.mul_mem_right _ hϖ)
  have hmk : ∀ a : A, Ideal.Quotient.mk I a ∈ p.map (Ideal.Quotient.mk I) ↔ a ∈ p :=
    fun a => Ideal.mem_quotient_iff_mem hIp
  have hF₀p : (F₀ : Set (A ⧸ I)) ⊆ p.map (Ideal.Quotient.mk I) := by
    intro y hy
    obtain ⟨h, hp'⟩ := hin (pick y) ⟨y, hy, rfl⟩
    rw [hpick y hy]
    exact (hmk _).2 hp'
  have hfm : Ideal.Quotient.mk I ⟨f, hT hf⟩ ∈ p.map (Ideal.Quotient.mk I) :=
    (Ideal.span_le.2 hF₀p) (hle (Ideal.subset_span ⟨f, hf, rfl⟩))
  exact (hmk _).1 hfm

theorem exists_finite_subset_forall_isUnitIn {A : Subalgebra vk.integer K} {T : Set K} (hA : IsAffineChart A) (hT : T ⊆ A) :
    ∃ T' ⊆ T, T'.Finite ∧ ∀ R ∈ spec A, (∃ f ∈ T, IsUnitIn R f) → ∃ f ∈ T', IsUnitIn R f := by
  classical
  obtain ⟨T₁, hT₁T, hT₁f, hT₁⟩ := exists_finite_subset_uniformizer_pow_mul_mem_span (vk := vk) hA.1 hT
  obtain ⟨T₂, hT₂T, hT₂f, hT₂⟩ := exists_finite_subset_forall_prime_uniformizer_mem (vk := vk) hA.1 hT
  refine ⟨T₁ ∪ T₂, Set.union_subset hT₁T hT₂T, hT₁f.union hT₂f, ?_⟩
  rintro R ⟨p, hp, rfl⟩ ⟨f, hf, hu⟩
  have hfp : (⟨f, hT hf⟩ : A) ∉ p := fun h => not_isUnitIn_localizationAt_of_mem hp h hu
  by_contra hno
  push_neg at hno
  have hin : ∀ g ∈ T₁ ∪ T₂, ∃ h : g ∈ A, (⟨g, h⟩ : A) ∈ p := fun g hg =>
    ⟨hT (Set.union_subset hT₁T hT₂T hg), by_contra fun hg' => hno g hg (isUnitIn_localizationAt hg')⟩
  by_cases hϖ : (⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), algebraMap_uniformizer_mem A⟩ : A) ∈ p
  · exact hfp (hT₂ p hp hϖ (fun t ht => hin t (Or.inr ht)) f hf)
  · obtain ⟨N, hN⟩ := hT₁ f hf
    obtain ⟨_, hm⟩ := mem_ideal_of_mem_span_of_forall_mem p (fun t ht => hin t (Or.inl ht)) hN
    have hm' : (⟨algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk), algebraMap_uniformizer_mem A⟩ : A) ^ N * ⟨f, hT hf⟩ ∈ p := hm
    exact (hp.mem_or_mem hm').elim (fun h => hϖ (hp.mem_of_pow_mem _ h)) hfp

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
