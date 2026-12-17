import Foliation.Curves.GlobalStep.GenericCombination

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Polynomial Pointwise

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem exists_mem_span_pow_card_mem_spanIn_norm [CharZero k] [Desingularization.PerfectBaseField k] [FiniteDimensional K L] [IsGalois K L]
    (At : Subalgebra k L) {G : Set L} (hGf : G.Finite)
    (hG0 : ∃ g ∈ G, g ≠ 0) (hG : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G)
    (O : Subalgebra k L) (hO : IsValuationSubalgebra O) :
    ∃ t : L, t ∈ Submodule.span At G ∧
      ∀ x ∈ G ^ Fintype.card (L ≃ₐ[K] L), x ∈ spanIn O {algebraMap K L (Algebra.norm K t)} := by
  classical
  have : Infinite k := CharZero.infinite k
  obtain ⟨hOloc, -, hOgen⟩ := Localizations.isLocal_isNormal_spanIn_principal_of_isValuation k hO
  have : IsLocalRing O := Localizations.isLocalSubalgebra_iff_isLocalRing.1 hOloc
  obtain ⟨m, e, he⟩ := hGf.fin_embedding
  obtain ⟨g, hgG, hg0⟩ := hG0
  obtain ⟨g0, hg0G, hspan⟩ := hOgen G hGf ⟨g, hgG⟩
  have hdiv : ∀ x ∈ G, ∃ o ∈ O, x = o * g0 := by
    intro x hx
    have : x ∈ spanIn O {g0} := by rw [← hspan]; exact Submodule.subset_span hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨a, a.2, by rw [← ha, Subalgebra.smul_def, smul_eq_mul]⟩
  have hg00 : g0 ≠ 0 := by
    rintro rfl
    obtain ⟨o, -, ho⟩ := hdiv g hgG
    exact hg0 (by rw [ho, mul_zero])
  have hdivO : ∀ x ∈ G, x / g0 ∈ O := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := hdiv x hx
    rwa [mul_div_assoc, div_self hg00, mul_one]
  have heG : ∀ i, e i ∈ G := fun i => he ▸ Set.mem_range_self i
  let u : (L ≃ₐ[K] L) → Fin m → L := fun σ i => σ (e i) / g0
  have hu : ∀ σ i, u σ i ∈ O := fun σ i => hdivO _ (hG σ _ (heG i))
  have h1 : ∀ σ, ∃ i0, u σ i0 = 1 := by
    intro σ
    have : σ.symm g0 ∈ Set.range e := by rw [he]; exact hG σ.symm g0 hg0G
    obtain ⟨i0, hi0⟩ := this
    exact ⟨i0, by simp only [u, hi0, AlgEquiv.apply_symm_apply, div_self hg00]⟩
  obtain ⟨c, hc⟩ := exists_scalar_sum_mul_pow_isUnitIn O u hu h1
  set cl : L := algebraMap k L c with hcl
  have hσc : ∀ σ : L ≃ₐ[K] L, σ cl = cl := by
    intro σ; rw [hcl, IsScalarTower.algebraMap_apply k K L, σ.commutes]
  let t : L := ∑ i, e i * cl ^ (i : ℕ)
  have hσt : ∀ σ : L ≃ₐ[K] L, σ t = g0 * ∑ i, u σ i * cl ^ (i : ℕ) := by
    intro σ
    simp only [t, _root_.map_sum, _root_.map_mul, _root_.map_pow, hσc, Finset.mul_sum, u]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hσt0 : ∀ σ : L ≃ₐ[K] L, σ t ≠ 0 := fun σ => by
    rw [hσt]; exact mul_ne_zero hg00 (hc σ).2.1
  have hxσt : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, x / σ t ∈ O := by
    intro σ x hx
    rw [hσt, div_mul_eq_div_div]
    rw [div_eq_mul_inv]
    exact mul_mem (hdivO x hx) (hc σ).2.2
  have hclO : cl ∈ O := Subalgebra.algebraMap_mem O c
  have htσt : ∀ σ : L ≃ₐ[K] L, t / σ t ∈ O := by
    intro σ
    simp only [t, Finset.sum_div]
    refine Subalgebra.sum_mem O fun i _ => ?_
    rw [mul_div_right_comm]
    exact mul_mem (hxσt σ _ (heG i)) (pow_mem hclO _)
  refine ⟨t, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => ?_
    have : e i * cl ^ (i : ℕ) = (⟨cl ^ (i : ℕ), pow_mem (Subalgebra.algebraMap_mem At c) _⟩ : At) • e i := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (heG i))
  · have ht0 : t ≠ 0 := by simpa using hσt0 1
    have hpow : ∀ n : ℕ, ∀ x ∈ G ^ n, ∃ o ∈ O, x = o * t ^ n := by
      intro n
      induction n with
      | zero => intro x hx; rw [pow_zero, Set.mem_one] at hx; exact ⟨1, one_mem O, by rw [hx]; simp⟩
      | succ n ih =>
        intro x hx
        rw [pow_succ] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
        obtain ⟨o, ho, rfl⟩ := ih a ha
        have hb' : b / t ∈ O := by simpa using hxσt 1 b hb
        refine ⟨o * (b / t), mul_mem ho hb', ?_⟩
        field_simp
        ring
    intro x hx
    obtain ⟨o, ho, rfl⟩ := hpow _ x hx
    have hN : algebraMap K L (Algebra.norm K t) = ∏ σ : L ≃ₐ[K] L, σ t := Algebra.norm_eq_prod_automorphisms K t
    have hq : t ^ Fintype.card (L ≃ₐ[K] L) = (∏ σ : L ≃ₐ[K] L, t / σ t) * algebraMap K L (Algebra.norm K t) := by
      rw [hN, ← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [div_mul_cancel₀ _ (hσt0 σ)]
    rw [hq, ← mul_assoc]
    refine Submodule.mem_span_singleton.2 ⟨⟨o * ∏ σ : L ≃ₐ[K] L, t / σ t,
      mul_mem ho (Subalgebra.prod_mem O fun σ _ => htσt σ)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]

end Foliation.Curves.GlobalStep
