import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChartFace
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r s : ℕ}

def pairMul (q q' : k × (Fin r → ℤ)) : k × (Fin r → ℤ) := (q.1 * q'.1, q.2 + q'.2)

theorem pairMul_comm (q q' : k × (Fin r → ℤ)) : pairMul q q' = pairMul q' q := by
  simp only [pairMul, mul_comm, add_comm]

theorem pairMul_assoc (q q' q'' : k × (Fin r → ℤ)) : pairMul (pairMul q q') q'' = pairMul q (pairMul q' q'') := by
  simp only [pairMul, mul_assoc, add_assoc]

theorem pairMul_one (q : k × (Fin r → ℤ)) : pairMul q (1, 0) = q := by
  simp only [pairMul, mul_one, add_zero]

theorem monomialTerm_pairMul (e : Fin r → Kˣ) (q q' : k × (Fin r → ℤ)) : monomialTerm e (pairMul q q') = monomialTerm e q * monomialTerm e q' := by
  simp only [monomialTerm, pairMul, map_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]
  ring

theorem monomialTerm_one (e : Fin r → Kˣ) : monomialTerm e ((1 : k), (0 : Fin r → ℤ)) = 1 := by
  simp [monomialTerm]

theorem monomialTerm_ne_zero (e : Fin r → Kˣ) {q : k × (Fin r → ℤ)} (h : q.1 ≠ 0) : monomialTerm e q ≠ 0 :=
  mul_ne_zero (by simpa using h) (Units.ne_zero _)

structure IsValuedMonoid (vk : Valuation k NNReal) (Q : Set (k × (Fin r → ℤ))) : Prop where
  mul : ∀ q ∈ Q, ∀ q' ∈ Q, pairMul q q' ∈ Q
  int : ∀ c : k, vk c ≤ 1 → (c, (0 : Fin r → ℤ)) ∈ Q

def nonzeroPairs (Q : Set (k × (Fin r → ℤ))) : Set (k × (Fin r → ℤ)) := {q | q ∈ Q ∧ q.1 ≠ 0}

def IsMonoidIdeal (Q 𝔟 : Set (k × (Fin r → ℤ))) : Prop := 𝔟 ⊆ nonzeroPairs Q ∧ ∀ q ∈ 𝔟, ∀ q' ∈ nonzeroPairs Q, pairMul q q' ∈ 𝔟

def colon (Q 𝔟 : Set (k × (Fin r → ℤ))) (q : k × (Fin r → ℤ)) : Set (k × (Fin r → ℤ)) := {q' | q' ∈ nonzeroPairs Q ∧ pairMul q q' ∈ 𝔟}

variable {Q 𝔞 𝔟 : Set (k × (Fin r → ℤ))}

theorem one_mem_nonzeroPairs (hQ : IsValuedMonoid vk Q) : ((1 : k), (0 : Fin r → ℤ)) ∈ nonzeroPairs Q :=
  ⟨hQ.int 1 (by simp), one_ne_zero⟩

theorem pairMul_mem_nonzeroPairs (hQ : IsValuedMonoid vk Q) {q q' : k × (Fin r → ℤ)} (h : q ∈ nonzeroPairs Q) (h' : q' ∈ nonzeroPairs Q) : pairMul q q' ∈ nonzeroPairs Q :=
  ⟨hQ.mul q h.1 q' h'.1, mul_ne_zero h.2 h'.2⟩

theorem isMonoidIdeal_nonzeroPairs (hQ : IsValuedMonoid vk Q) : IsMonoidIdeal Q (nonzeroPairs Q) := ⟨subset_rfl, fun _ h _ h' => pairMul_mem_nonzeroPairs hQ h h'⟩

theorem isMonoidIdeal_colon (hQ : IsValuedMonoid vk Q) (h𝔟 : IsMonoidIdeal Q 𝔟) (q : k × (Fin r → ℤ)) : IsMonoidIdeal Q (colon Q 𝔟 q) :=
  ⟨fun _ h => h.1, fun q₁ h₁ q₂ h₂ => ⟨pairMul_mem_nonzeroPairs hQ h₁.1 h₂, by rw [← pairMul_assoc]; exact h𝔟.2 _ h₁.2 _ h₂⟩⟩

theorem isMonoidIdeal_inter (h𝔞 : IsMonoidIdeal Q 𝔞) (h𝔟 : IsMonoidIdeal Q 𝔟) : IsMonoidIdeal Q (𝔞 ∩ 𝔟) :=
  ⟨fun _ h => h𝔞.1 h.1, fun q h q' h' => ⟨h𝔞.2 q h.1 q' h', h𝔟.2 q h.2 q' h'⟩⟩

theorem add_mem_of_isMonoidIdeal (hQ : IsValuedMonoid vk Q) (h𝔟 : IsMonoidIdeal Q 𝔟) {c₁ c₂ : k} {a : Fin r → ℤ} (h₁ : (c₁, a) ∈ 𝔟) (h₂ : (c₂, a) ∈ 𝔟)
    (h0 : c₁ + c₂ ≠ 0) : (c₁ + c₂, a) ∈ 𝔟 := by
  have key : ∀ {d₁ d₂ : k}, (d₁, a) ∈ 𝔟 → vk d₂ ≤ vk d₁ → d₁ + d₂ ≠ 0 → (d₁ + d₂, a) ∈ 𝔟 := by
    intro d₁ d₂ hd hle hne
    have hd0 : d₁ ≠ 0 := (h𝔟.1 hd).2
    have hv : vk ((d₁ + d₂) / d₁) ≤ 1 := by
      rw [map_div₀]
      have hpos : 0 < vk d₁ := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 hd0
      rw [div_le_one hpos]
      exact (vk.map_add d₁ d₂).trans (max_le le_rfl hle)
    have := h𝔟.2 _ hd ((d₁ + d₂) / d₁, 0) ⟨hQ.int _ hv, div_ne_zero hne hd0⟩
    simp only [pairMul, add_zero] at this
    rwa [mul_div_cancel₀ _ hd0] at this
  rcases le_total (vk c₂) (vk c₁) with h | h
  · exact key h₁ h h0
  · rw [add_comm]; exact key h₂ h (by rwa [add_comm])

abbrev BasisIndex (r s : ℕ) := (Fin r → ℤ) × ((Fin s ⊕ Fin 0) →₀ ℕ)

noncomputable def varMonomial (z : Fin s → K) (β : (Fin s ⊕ Fin 0) →₀ ℕ) : K := β.prod fun i n => Sum.elim z (Fin.elim0 : Fin 0 → K) i ^ n

noncomputable def basisElem (e : Fin r → Kˣ) (z : Fin s → K) (i : BasisIndex r s) : K := laurentMonomial e i.1 * varMonomial z i.2

theorem varMonomial_zero (z : Fin s → K) : varMonomial z 0 = 1 := by simp [varMonomial]

theorem varMonomial_add (z : Fin s → K) (β β' : (Fin s ⊕ Fin 0) →₀ ℕ) : varMonomial z (β + β') = varMonomial z β * varMonomial z β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem monomialTerm_mul_varMonomial (e : Fin r → Kˣ) (z : Fin s → K) (q : k × (Fin r → ℤ)) (β : (Fin s ⊕ Fin 0) →₀ ℕ) :
    monomialTerm e q * varMonomial z β = q.1 • basisElem e z (q.2, β) := by
  simp only [monomialTerm, basisElem, laurentMonomial, Algebra.smul_def, mul_assoc]

noncomputable def termSpan (vk : Valuation k NNReal) (e : Fin r → Kˣ) (z : Fin s → K) (𝔟 : Set (k × (Fin r → ℤ))) : Submodule vk.integer K :=
  Submodule.span vk.integer {x | ∃ q ∈ 𝔟, ∃ β, x = monomialTerm e q * varMonomial z β}

def CoeffsMem (𝔟 : Set (k × (Fin r → ℤ))) (φ : BasisIndex r s →₀ k) : Prop := ∀ i, φ i = 0 ∨ (φ i, i.1) ∈ 𝔟

variable {e : Fin r → Kˣ} {z : Fin s → K}

theorem exists_coeffsMem_eq_linearCombination (hQ : IsValuedMonoid vk Q) (h𝔟 : IsMonoidIdeal Q 𝔟) {x : K} (hx : x ∈ termSpan vk e z 𝔟) :
    ∃ φ : BasisIndex r s →₀ k, CoeffsMem 𝔟 φ ∧ x = Finsupp.linearCombination k (basisElem e z) φ := by
  classical
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨q, hq, β, rfl⟩ := h
    refine ⟨Finsupp.single (q.2, β) q.1, fun i => ?_, ?_⟩
    · by_cases hi : (q.2, β) = i
      · subst hi; right; simpa using hq
      · left; exact Finsupp.single_eq_of_ne' hi
    · rw [Finsupp.linearCombination_single, monomialTerm_mul_varMonomial]
  | zero => exact ⟨0, fun i => Or.inl rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    obtain ⟨ψ, hψ, rfl⟩ := hy
    refine ⟨φ + ψ, fun i => ?_, by rw [map_add]⟩
    rw [Finsupp.add_apply]
    rcases hφ i with h1 | h1
    · rw [h1, zero_add]; exact hψ i
    rcases hψ i with h2 | h2
    · rw [h2, add_zero]; exact Or.inr h1
    by_cases h0 : φ i + ψ i = 0
    · exact Or.inl h0
    · exact Or.inr (add_mem_of_isMonoidIdeal hQ h𝔟 h1 h2 h0)
  | smul c x _ hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    refine ⟨(c : k) • φ, fun i => ?_, by rw [map_smul]; rfl⟩
    rw [Finsupp.smul_apply, smul_eq_mul]
    rcases hφ i with h1 | h1
    · left; rw [h1, mul_zero]
    by_cases h0 : (c : k) = 0
    · left; rw [h0, zero_mul]
    right
    have := h𝔟.2 _ h1 ((c : k), 0) ⟨hQ.int _ c.2, h0⟩
    simp only [pairMul, add_zero] at this
    rwa [mul_comm] at this

theorem linearCombination_mem_termSpan {φ : BasisIndex r s →₀ k} (h : CoeffsMem 𝔟 φ) : Finsupp.linearCombination k (basisElem e z) φ ∈ termSpan vk e z 𝔟 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rcases h i with h0 | h1
  · exact absurd h0 (Finsupp.mem_support_iff.1 hi)
  · exact Submodule.subset_span ⟨_, h1, i.2, (monomialTerm_mul_varMonomial e z (φ i, i.1) i.2).symm⟩

theorem mul_mem_termSpan (h𝔟 : IsMonoidIdeal Q 𝔟) {x y : K} (hx : x ∈ termSpan vk e z (nonzeroPairs Q)) (hy : y ∈ termSpan vk e z 𝔟) : x * y ∈ termSpan vk e z 𝔟 := by
  have h := Submodule.mul_mem_mul hx hy
  rw [termSpan, termSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨q, hq, β, rfl⟩, _, ⟨q', hq', β', rfl⟩, rfl⟩
  exact ⟨pairMul q' q, h𝔟.2 q' hq' q hq, β + β', by simp only [monomialTerm_pairMul, varMonomial_add]; ring⟩

theorem mem_termSpan_nonzeroPairs_of_mem_monoidTermAlgebra (hQ : IsValuedMonoid vk Q) {x : K} (hx : x ∈ monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K)) : x ∈ termSpan vk e z (nonzeroPairs Q) := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, _⟩
    · by_cases h0 : q.1 = 0
      · have : monomialTerm e q = 0 := by simp [monomialTerm, h0]
        rw [this]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨q, ⟨hq, h0⟩, 0, by rw [varMonomial_zero, mul_one]⟩
    · exact Submodule.subset_span ⟨(1, 0), one_mem_nonzeroPairs hQ, Finsupp.single (Sum.inl i) 1, by simp [monomialTerm_one, varMonomial]⟩
    · exact i.elim0
  | algebraMap c =>
    by_cases h0 : (c : k) = 0
    · have : algebraMap vk.integer K c = 0 := by
        change algebraMap k K (c : k) = 0
        rw [h0, map_zero]
      rw [this]; exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨((c : k), 0), ⟨hQ.int _ c.2, h0⟩, 0, ?_⟩
      rw [varMonomial_zero, mul_one]
      change algebraMap k K (c : k) = _
      simp [monomialTerm]
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mul_mem_termSpan (isMonoidIdeal_nonzeroPairs hQ) hx hy

theorem varMonomial_mem_monoidTermAlgebra (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (z : Fin s → K) (β : (Fin s ⊕ Fin 0) →₀ ℕ) :
    varMonomial z β ∈ monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) := by
  refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _
  rcases i with i | i
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact i.elim0

theorem monomialTerm_mem_monoidTermAlgebra {q : k × (Fin r → ℤ)} (hq : q ∈ Q) : monomialTerm e q ∈ monoidTermAlgebra (vk := vk) e Q z (Fin.elim0 : Fin 0 → K) :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))

theorem monomialTerm_mul_linearCombination (q : k × (Fin r → ℤ)) (φ : BasisIndex r s →₀ k) :
    monomialTerm e q * Finsupp.linearCombination k (basisElem e z) φ =
      Finsupp.linearCombination k (basisElem e z) (q.1 • φ.mapDomain fun i => ((q.2, 0) : BasisIndex r s) + i) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ ψ h1 h2 => rw [map_add, mul_add, h1, h2, Finsupp.mapDomain_add, smul_add, map_add]
  | single i c =>
    rw [Finsupp.mapDomain_single, Finsupp.smul_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    simp only [monomialTerm, basisElem, laurentMonomial, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_mul, Prod.fst_add, Prod.snd_add, zero_add, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib, Units.val_mul]
    ring

theorem mem_termSpan_colon_of_monomialTerm_mul_mem (hQ : IsValuedMonoid vk Q) (hI : LinearIndependent k (basisElem e z)) (h𝔟 : IsMonoidIdeal Q 𝔟) {q : k × (Fin r → ℤ)} (hq0 : q.1 ≠ 0) {p : K}
    (hp : p ∈ termSpan vk e z (nonzeroPairs Q)) (h : monomialTerm e q * p ∈ termSpan vk e z 𝔟) : p ∈ termSpan vk e z (colon Q 𝔟 q) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_coeffsMem_eq_linearCombination hQ (isMonoidIdeal_nonzeroPairs hQ) hp
  obtain ⟨ψ, hψ, hψe⟩ := exists_coeffsMem_eq_linearCombination hQ h𝔟 h
  rw [monomialTerm_mul_linearCombination] at hψe
  have heq := hI hψe
  refine linearCombination_mem_termSpan fun i => ?_
  rcases hφ i with h0 | h1
  · exact Or.inl h0
  right
  refine ⟨h1, ?_⟩
  have hv : ψ (((q.2, 0) : BasisIndex r s) + i) = q.1 * φ i := by
    rw [← heq, Finsupp.smul_apply, Finsupp.mapDomain_apply_of_injective (add_right_injective _), smul_eq_mul]
  rcases hψ (((q.2, 0) : BasisIndex r s) + i) with h2 | h2
  · rw [hv] at h2; exact absurd h2 (mul_ne_zero hq0 h1.2)
  · rw [hv] at h2; exact h2

theorem mem_termSpan_inter (hQ : IsValuedMonoid vk Q) (hI : LinearIndependent k (basisElem e z)) (h𝔞 : IsMonoidIdeal Q 𝔞) (h𝔟 : IsMonoidIdeal Q 𝔟) {p : K}
    (h1 : p ∈ termSpan vk e z 𝔞) (h2 : p ∈ termSpan vk e z 𝔟) : p ∈ termSpan vk e z (𝔞 ∩ 𝔟) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_coeffsMem_eq_linearCombination hQ h𝔞 h1
  obtain ⟨ψ, hψ, hψe⟩ := exists_coeffsMem_eq_linearCombination hQ h𝔟 h2
  have heq := hI hψe
  refine linearCombination_mem_termSpan fun i => ?_
  rcases hφ i with h0 | h1
  · exact Or.inl h0
  rcases hψ i with h2 | h2
  · left; rw [heq]; exact h2
  · right; rw [← heq] at h2; exact ⟨h1, h2⟩

end Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness
