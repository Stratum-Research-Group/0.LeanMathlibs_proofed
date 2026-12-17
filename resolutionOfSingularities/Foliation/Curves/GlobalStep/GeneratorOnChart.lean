import Foliation.Curves.GlobalStep.LcLocusDerivations

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subalgebra_le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isUnitIn_finset_prod {R : Subalgebra k K} (T : Finset K) (b : K → K) (h : ∀ t ∈ T, IsUnitIn R (b t)) :
    IsUnitIn R (∏ t ∈ T, b t) := by
  refine ⟨R.prod_mem fun t ht => (h t ht).1, Finset.prod_ne_zero_iff.2 fun t ht => (h t ht).2.1, ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact R.prod_mem fun t ht => (h t ht).2.2

theorem derivation_eq_zero_of_vanish_on_generators (D : Derivation k K K) (T0 : Finset K) (hfr : ∀ x : K, ∃ a ∈ Algebra.adjoin k (T0 : Set K),
    ∃ b ∈ Algebra.adjoin k (T0 : Set K), b ≠ 0 ∧ x = a / b) (h : ∀ t ∈ T0, D t = 0) : D = 0 := by
  have h0 : ∀ a ∈ Algebra.adjoin k (T0 : Set K), D a = 0 := by
    intro a ha
    have := Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (s := (T0 : Set K))
      (fun t ht => by simpa using h t ht) ha
    simpa using this
  ext x
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  rw [div_eq_mul_inv, Derivation.leibniz, derivation_apply_inv, h0 a ha, h0 b hb]
  simp

variable [Desingularization.PerfectBaseField k]

theorem exists_chart_isLocalGeneratorAt_of_point_generator (D : Derivation k K K) {X : Model k K} {R A0 : Subalgebra k K}
    (hA0 : IsAffineChart A0) (hRA0 : R ∈ spec A0) (hA0X : spec A0 ⊆ X)
    (T0 : Finset K) (hT0 : Algebra.adjoin k (T0 : Set K) = A0) {l0 : K} (hl0 : l0 ≠ 0)
    (hl0R : ∀ t ∈ T0, l0 * D t ∈ R) (hgen : ∀ c : K, (∀ t ∈ T0, c * (l0 * D t) ∈ R) → c ∈ R)
    (hy : ∃ t ∈ T0, D t ≠ 0) :
    ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ X ∧
      (∀ a ∈ A, (l0 • D) a ∈ A) ∧ ∀ R' ∈ spec A, IsLocalGeneratorAt k D R' l0 := by
  classical
  have hB := ChartProperties.subalgebraSpectrumProperties k
  set θ : Derivation k K K := l0 • D with hθdef

  obtain ⟨f1, hf1A, hf1U, hT1⟩ := hB.spread hRA0 (T := (fun t => l0 * D t) '' (T0 : Set K))
    (Set.toFinite _) (by rintro _ ⟨t, ht, rfl⟩; exact hl0R t ht)
  obtain ⟨hA1, hA1spec⟩ := hB.away_chart hA0 hf1A hf1U.2.1
  set A1 := away A0 f1 with hA1def
  have hRA1 : R ∈ spec A1 := by rw [hA1spec]; exact ⟨hRA0, hf1U⟩
  have hA0A1 : A0 ≤ A1 := subalgebra_le_away A0 f1
  have hθA0 : ∀ a ∈ A0, θ a ∈ A1 := by
    intro a ha
    rw [← hT0] at ha
    refine derivation_mapsTo_of_adjoin θ (T0 : Set K) A1 (by rw [hT0]; exact hA0A1) (fun t ht => ?_) a ha
    rw [hθdef, derivation_field_smul_apply]; exact hT1 ⟨t, ht, rfl⟩
  have hθA1 : ∀ a ∈ A1, θ a ∈ A1 := derivation_mapsTo_away θ A0 hf1A hθA0

  let g : K → K := fun t => l0 * D t
  let M : Submodule A1 K :=
    { carrier := {c | ∀ t ∈ T0, c * g t ∈ A1}
      add_mem' := fun {a b} ha hb t ht => by rw [add_mul]; exact A1.add_mem (ha t ht) (hb t ht)
      zero_mem' := fun t _ => by rw [zero_mul]; exact A1.zero_mem
      smul_mem' := fun c x hx t ht => by
        rw [Algebra.smul_def, mul_assoc]; exact A1.mul_mem c.2 (hx t ht) }
  have hMmem : ∀ c, c ∈ M ↔ ∀ t ∈ T0, c * g t ∈ A1 := fun c => Iff.rfl
  obtain ⟨t0, ht0, hDt0⟩ := hy
  have hg0 : g t0 ≠ 0 := mul_ne_zero hl0 hDt0
  let N : Submodule A1 K := Submodule.span A1 {(g t0)⁻¹}
  have hMN : M ≤ N := by
    intro c hc
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨c * g t0, (hMmem c).1 hc t0 ht0⟩, ?_⟩
    rw [Algebra.smul_def]
    change c * g t0 * (g t0)⁻¹ = c
    field_simp
  haveI : IsNoetherianRing A1 := (hB.chart hA1).1
  have hMfg : M.FG := by
    haveI : IsNoetherian A1 N := isNoetherian_of_fg_of_noetherian N (Submodule.fg_span_singleton _)
    have h1 : (M.comap N.subtype).FG := IsNoetherian.noetherian _
    have h2 := h1.map N.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hMN] at h2
  obtain ⟨G, hG⟩ := hMfg
  have hA1R : A1 ≤ R := Localizations.le_of_mem_spec hRA1
  have hGR : ((G : Set K)) ⊆ R := by
    intro m hm
    have hmM : m ∈ M := hG ▸ Submodule.subset_span hm
    exact hgen m fun t ht => hA1R ((hMmem m).1 hmM t ht)

  obtain ⟨f2, hf2A, hf2U, hG2⟩ := hB.spread hRA1 (G.finite_toSet) hGR
  have hf20 : f2 ≠ 0 := hf2U.2.1
  obtain ⟨hA2, hA2spec⟩ := hB.away_chart hA1 hf2A hf20
  set A2 := away A1 f2 with hA2def
  have hA1A2 : A1 ≤ A2 := subalgebra_le_away A1 f2
  have hθA2 : ∀ a ∈ A2, θ a ∈ A2 := derivation_mapsTo_away θ A1 hf2A (fun a ha => hA1A2 (hθA1 a ha))
  have hMA2 : ∀ c ∈ M, c ∈ A2 := by
    intro c hc
    rw [← hG] at hc
    refine Submodule.span_induction (p := fun x _ => x ∈ A2) (fun x hx => hG2 hx) A2.zero_mem
      (fun x y _ _ hx hy => A2.add_mem hx hy) (fun a x _ hx => ?_) hc
    rw [Algebra.smul_def]; exact A2.mul_mem (hA1A2 a.2) hx
  refine ⟨A2, hA2, by rw [hA2spec]; exact ⟨hRA1, hf2U⟩, ?_, hθA2, ?_⟩
  · intro R' hR'
    rw [hA2spec] at hR'
    have h1 := hR'.1
    rw [hA1spec] at h1
    exact hA0X h1.1
  · intro R' hR'
    have hR'2 := hR'
    rw [hA2spec] at hR'2
    obtain ⟨-, hLoc⟩ := hB.spec_iff.1 hR'
    have hθR' := derivation_mapsTo_of_isLocalizationOf θ hLoc hθA2
    refine ⟨fun a ha => by rw [← derivation_field_smul_apply]; exact hθR' a ha, ?_⟩
    intro l' hl'
    refine ⟨l' / l0, ?_, by field_simp⟩
    set c := l' / l0 with hc
    have hA2R' : A2 ≤ R' := hLoc.1
    have hT0R' : ∀ t ∈ T0, t ∈ R' := fun t ht =>
      hA2R' (hA1A2 (hA0A1 (hT0 ▸ Algebra.subset_adjoin ht)))
    have hct : ∀ t ∈ T0, c * g t ∈ R' := by
      intro t ht
      have : c * g t = l' * D t := by simp only [hc, g]; field_simp
      rw [this]; exact hl' t (hT0R' t ht)
    have hb : ∀ t ∈ T0, ∃ b ∈ A2, IsUnitIn R' b ∧ b * (c * g t) ∈ A2 := by
      intro t ht
      obtain ⟨a, ha, b, hb, hu, he⟩ := hLoc.2 _ (hct t ht)
      refine ⟨b, hb, hu, ?_⟩
      rw [he, mul_div_cancel₀ _ hu.2.1]; exact ha
    choose! bt hbtA hbtU hbtM using hb
    set σ := ∏ t ∈ T0, bt t with hσ
    have hσU : IsUnitIn R' σ := isUnitIn_finset_prod T0 bt hbtU
    have hσA : σ ∈ A2 := A2.prod_mem fun t ht => hbtA t ht
    have hσt : ∀ t ∈ T0, σ * c * g t ∈ A2 := by
      intro t ht
      rw [hσ, ← Finset.mul_prod_erase T0 bt ht]
      have : bt t * (∏ s ∈ T0.erase t, bt s) * c * g t =
          (∏ s ∈ T0.erase t, bt s) * (bt t * (c * g t)) := by ring
      rw [this]
      exact A2.mul_mem (A2.prod_mem fun s hs => hbtA s (Finset.mem_of_mem_erase hs)) (hbtM t ht)
    have hn : ∀ t ∈ T0, ∃ n : ℕ, f2 ^ n * (σ * c * g t) ∈ A1 := fun t ht =>
      (hB.mem_away hf2A hf20).1 (hσt t ht)
    choose! nt hnt using hn
    set N0 := ∑ t ∈ T0, nt t
    have hM' : f2 ^ N0 * σ * c ∈ M := by
      intro t ht
      have hle : nt t ≤ N0 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
      have hpow : f2 ^ N0 = f2 ^ (N0 - nt t) * f2 ^ nt t := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have e : f2 ^ N0 * σ * c * (l0 * D t) =
          f2 ^ (N0 - nt t) * (f2 ^ nt t * (σ * c * (l0 * D t))) := by rw [hpow]; ring
      show f2 ^ N0 * σ * c * (l0 * D t) ∈ A1
      rw [e]
      exact A1.mul_mem (A1.pow_mem hf2A _) (hnt t ht)
    have hA2' : f2 ^ N0 * σ * c ∈ R' := hA2R' (hMA2 _ hM')
    have hf2U' : IsUnitIn R' f2 := hR'2.2
    have : c = (f2 ^ N0 * σ * c) * (f2⁻¹ ^ N0 * σ⁻¹) := by
      calc c = c * ((f2 ^ N0 * (f2 ^ N0)⁻¹) * (σ * σ⁻¹)) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hf20), mul_inv_cancel₀ hσU.2.1]; ring
        _ = (f2 ^ N0 * σ * c) * (f2⁻¹ ^ N0 * σ⁻¹) := by rw [inv_pow]; ring
    rw [this]
    exact R'.mul_mem hA2' (R'.mul_mem (R'.pow_mem hf2U'.2.2 _) hσU.2.2)

end Foliation.Curves.GlobalStep
