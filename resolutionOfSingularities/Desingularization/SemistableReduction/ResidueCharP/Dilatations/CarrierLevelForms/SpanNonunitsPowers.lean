import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ComapIdealPowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AwaySubalgebra
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {A R ξ : Subalgebra vk.integer K}

theorem span_coe_span (h : A ≤ R) (S : Set K) : Submodule.span R ((Submodule.span A S : Submodule A K) : Set K) = Submodule.span R S :=
  le_antisymm (Submodule.span_le.2 fun _ hy => mem_span_of_le h hy) (Submodule.span_mono subset_span)

theorem span_coe_mul (h : A ≤ R) (P Q : Submodule A K) : Submodule.span R ((P * Q : Submodule A K) : Set K) = Submodule.span R (P : Set K) * Submodule.span R (Q : Set K) := by
  apply le_antisymm
  · refine Submodule.span_le.2 fun y hy => ?_
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem p hp q hq => exact Submodule.mul_mem_mul (subset_span hp) (subset_span hq)
    | add x _ y _ hx hy => exact Submodule.add_mem _ hx hy
  · rw [Submodule.span_mul_span]
    exact Submodule.span_mono (Set.mul_subset_iff.2 fun p hp q hq => Submodule.mul_mem_mul hp hq)

theorem span_coe_pow (h : A ≤ R) (P : Submodule A K) : ∀ n : ℕ, Submodule.span R ((P ^ n : Submodule A K) : Set K) = Submodule.span R (P : Set K) ^ n
  | 0 => by
    rw [pow_zero, pow_zero]
    apply le_antisymm
    · refine Submodule.span_le.2 fun y hy => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hy
      exact Submodule.mem_one.2 ⟨⟨a, h a.2⟩, rfl⟩
    · intro y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hy
      have : (algebraMap R K r) = (r : K) * 1 := by rw [mul_one]; rfl
      rw [this]
      exact mul_mem_span r.2 (subset_span (Submodule.mem_one.2 ⟨1, by simp⟩))
  | n + 1 => by rw [pow_succ, span_coe_mul h, span_coe_pow h P n, pow_succ]

theorem span_le_one_of_subset {S : Set K} (hS : S ⊆ A) : (Submodule.span A S : Submodule A K) ≤ 1 := fun y hy =>
  Submodule.mem_one.2 ⟨⟨y, mem_subalgebra_of_mem_span_of_subset hS hy⟩, rfl⟩

theorem pow_add_mul_le_pow_mul {P Q : Submodule A K} (hP : P ≤ 1) (a b : ℕ) : P ^ (a + b) * Q ≤ P ^ a * Q := by
  rw [pow_add, mul_assoc]
  refine Submodule.mul_le.2 fun p hp q hq => Submodule.mul_mem_mul hp ?_
  have : P ^ b * Q ≤ Q := by
    calc P ^ b * Q ≤ 1 * Q := Submodule.mul_le.2 fun p' hp' q' hq' => Submodule.mul_mem_mul (pow_le_one' hP b hp') hq'
      _ = Q := one_mul Q
  exact this hq

theorem exists_pow_mul_le_span_nonunits_mul_of_forall_spec [hN : IsNoetherianRing A] (hAξ : A ≤ ξ) (hξ : IsLocalSubalgebra ξ) {SJ SM : Set K} (hSJ : SJ ⊆ A) (hSM : SM ⊆ A) (hSMf : SM.Finite) {x : K}
    (kill : ∀ R ∈ spec A, R ≤ ξ → (1 : K) ∈ Submodule.span R SJ → ∀ f ∈ Submodule.span R SM, f / x ∈ nonunitsIn ξ → f ∈ Submodule.span R {y | ∃ i ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R, ∃ m ∈ Submodule.span R SM, y = i * m})
    (𝔫 : Submodule A K) (h𝔫 : ∀ f ∈ 𝔫, f ∈ Submodule.span A SM ∧ f / x ∈ nonunitsIn ξ) :
    ∃ e₂ : ℕ, Submodule.span A SJ ^ e₂ * 𝔫 ≤ Submodule.span A {y | ∃ i ∈ A, i ∈ nonunitsIn ξ ∧ ∃ m ∈ SM, y = i * m} := by
  set G : Set K := {y | ∃ i ∈ A, i ∈ nonunitsIn ξ ∧ ∃ m ∈ SM, y = i * m}
  have h𝔧 : ∀ y ∈ Submodule.span A SJ, ∃ a : A, algebraMap A K a = y := fun y hy => ⟨⟨y, mem_subalgebra_of_mem_span_of_subset hSJ hy⟩, rfl⟩
  set Q : Ideal A := (Submodule.span A G).colon 𝔫
  have hfg : 𝔫.FG := by
    have h1 : (Submodule.span A SM).FG := Submodule.fg_span hSMf
    have : Module.Finite A (Submodule.span A SM) := Module.Finite.iff_fg.2 h1
    have h2 : (𝔫.comap (Submodule.span A SM).subtype).FG := IsNoetherian.noetherian _
    have h3 := h2.map (Submodule.span A SM).subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 fun f hf => (h𝔫 f hf).1] at h3
  obtain ⟨T, hT⟩ := hfg
  have hrad : comapIdeal (Submodule.span A SJ) ≤ Q.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨hQp, hp⟩ => ?_
    by_contra hle
    obtain ⟨a, ha, hap⟩ := Set.not_subset.1 hle
    have hRs : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
    have hAR : A ≤ localizationAt A p := le_of_mem_spec hRs
    by_cases hle' : ∀ t : A, (t : K) ∈ nonunitsIn ξ → t ∈ p
    · have hRξ : localizationAt A p ≤ ξ := by
        rw [localizationAt, Algebra.adjoin_le_iff]
        rintro y (hy | ⟨b, hb, rfl⟩)
        · exact hAξ hy
        · by_contra hn
          exact hb (hle' b ⟨hAξ b.2, fun hu => hn hu.2.2⟩)
      have hau : IsUnitIn (localizationAt A p) (a : K) := isUnitIn_localizationAt hap
      have h1 : (1 : K) ∈ Submodule.span (localizationAt A p) SJ := by
        have := mul_mem_span hau.2.2 (mem_span_of_le hAR (show (a : K) ∈ Submodule.span A SJ from ha))
        rwa [inv_mul_cancel₀ hau.2.1] at this
      have key : ∀ t ∈ T, ∃ b : A, IsUnitIn (localizationAt A p) (b : K) ∧ (b : K) * t ∈ Submodule.span A G := by
        intro t ht
        have htn : t ∈ 𝔫 := hT ▸ subset_span ht
        obtain ⟨hm1, hm2⟩ := h𝔫 t htn
        have h2 := kill _ hRs hRξ h1 t (mem_span_of_le hAR hm1) hm2
        have h3 : t ∈ Submodule.span (localizationAt A p) G := by
          refine (Submodule.span_le.2 ?_) h2
          rintro _ ⟨i, ⟨hiR, hiξ⟩, m, hm, rfl⟩
          have hi : i ∈ nonunitsIn ξ := hiξ hRξ
          obtain ⟨a', ha', b', hb', hbu, rfl⟩ := (isLocalizationOf_localizationAt hp).2 i hiR
          have ha'n : a' ∈ nonunitsIn ξ := by
            have := mul_mem_nonunitsIn hξ (hRξ hbu.1) hi
            rwa [mul_div_cancel₀ _ hbu.2.1] at this
          have hmG : ∀ m ∈ Submodule.span (localizationAt A p) SM, a' * m ∈ Submodule.span (localizationAt A p) G := by
            intro m hm
            induction hm using Submodule.span_induction with
            | mem s hs => exact subset_span ⟨a', ha', ha'n, s, hs, rfl⟩
            | zero => rw [mul_zero]; exact Submodule.zero_mem _
            | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
            | smul r y _ hy =>
              have : a' * (r • y) = (r : K) * (a' * y) := by rw [Subalgebra.smul_def, smul_eq_mul]; ring
              rw [this]; exact mul_mem_span r.2 hy
          have : a' / b' * m = b'⁻¹ * (a' * m) := by rw [div_eq_mul_inv]; ring
          rw [this]
          exact mul_mem_span hbu.2.2 (hmG m hm)
        obtain ⟨b, hbA, hbu, hb⟩ := (mem_span_iff_of_isLocalizationOf (isLocalizationOf_localizationAt hp)).1 h3
        exact ⟨⟨b, hbA⟩, hbu, hb⟩
      classical
      choose! bf hbf using key
      set b : A := ∏ t ∈ T, bf t
      have hbu : IsUnitIn (localizationAt A p) (b : K) := by
        have : ∀ s : Finset K, s ⊆ T → IsUnitIn (localizationAt A p) ((∏ t ∈ s, bf t : A) : K) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simpa using isU_one (localizationAtPrime A p)
          | insert t s hts ih =>
            intro hs
            rw [Finset.prod_insert hts]
            exact IsUnitIn.mul (hbf t (hs (Finset.mem_insert_self _ _))).1 (ih ((Finset.subset_insert _ _).trans hs))
        exact this T le_rfl
      have hbQ : b ∈ Q := by
        rw [Submodule.mem_colon]
        intro f hf
        rw [← hT] at hf
        induction hf using Submodule.span_induction with
        | mem t ht =>
          rw [Algebra.smul_def]
          have : (algebraMap A K b) * t = ((∏ t' ∈ T.erase t, bf t' : A) : K) * ((bf t : K) * t) := by
            show (b : K) * t = _
            rw [show b = bf t * ∏ t' ∈ T.erase t, bf t' from (Finset.mul_prod_erase T bf ht).symm, Subalgebra.coe_mul]; ring
          rw [this]
          exact mul_mem_span (∏ t' ∈ T.erase t, bf t').2 (hbf t ht).2
        | zero => rw [smul_zero]; exact Submodule.zero_mem _
        | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
        | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy
      exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.not_isUnitIn_localizationAt_of_mem hp (hQp hbQ) hbu
    · push_neg at hle'
      obtain ⟨t, htm, htp⟩ := hle'
      have htQ : t ∈ Q := by
        rw [Submodule.mem_colon]
        intro f hf
        obtain ⟨hm1, -⟩ := h𝔫 f hf
        clear hf
        rw [Algebra.smul_def]
        show (t : K) * f ∈ Submodule.span A G
        induction hm1 using Submodule.span_induction with
        | mem s hs => exact subset_span ⟨t, t.2, htm, s, hs, rfl⟩
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
        | smul r y _ hy =>
          have : (t : K) * (r • y) = (r : K) * ((t : K) * y) := by rw [Subalgebra.smul_def, smul_eq_mul]; ring
          rw [this]; exact mul_mem_span r.2 hy
      exact htp (hQp htQ)
  obtain ⟨e₂, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨e₂, ?_⟩
  rw [← comapIdeal_pow_smul h𝔧]
  refine (Submodule.smul_le (R := A) (A := A) (M := K)).2 fun r hr f hf => ?_
  have := (Submodule.mem_colon.1 (he hr)) f hf
  exact this

end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
