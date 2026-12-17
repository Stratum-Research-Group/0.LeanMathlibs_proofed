import Foliation.Curves.GlobalStep.GaloisStableIdealFromBase

namespace Foliation.AllRanks.Local.FrameFreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Polynomial Pointwise Curves.GlobalStep

universe u

def InvariantIdealDescends : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (A : Subalgebra k K), IsAffineChart A →
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
  ∀ (At : Subalgebra k L), (At : Set L) = integralClosureInField A →
  ∀ (G : Set L), G.Finite → G ⊆ At → (∃ g ∈ G, g ≠ 0) → (∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G) →
  ∃ (SA : Set K), SA.Finite ∧ SA ⊆ A ∧ (∃ f ∈ SA, f ≠ 0) ∧
    normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)) = normalizedBlowup (spec At) (fun R => spanIn R G) ∧
    (∀ f : Fin (Fintype.card (L ≃ₐ[K] L)) → K, (∀ i, f i ∈ A ∧ algebraMap K L (f i) ∈ (Submodule.span At G : Set L)) →
      (∏ i, f i) ∈ spanIn A SA) ∧
    (∀ f ∈ SA, algebraMap K L f ∈ ((Submodule.span At G ^ Fintype.card (L ≃ₐ[K] L) : Submodule At L) : Set L)) ∧
    (∀ t ∈ Submodule.span At G, Algebra.norm K t ∈ spanIn A SA)

theorem invariantIdealDescends : InvariantIdealDescends.{u} := by
  intro k K _ _ _ _ A hA L _ _ _ _ _ _ At hAt G hGf hGA hG0 hG
  classical
  have := perfectBaseField_of_charZero' k
  set n := Fintype.card (L ≃ₐ[K] L) with hn
  have hnpos : 0 < n := Fintype.card_pos
  let Jt : Submodule At L := Submodule.span At G
  let SA0 : Set K := {x | x ∈ A ∧ algebraMap K L x ∈ (Jt ^ n : Submodule At L)}
  obtain ⟨hAn, -, -, -⟩ := Localizations.isNoetherian_isNormal_finiteType_of_isChart hA
  obtain ⟨SA, hSA0, hSAf, hSAspan⟩ := Localizations.exists_finite_subset_spanIn_eq k (A := A) (S := SA0) hAn (fun x hx => hx.1)
  have hSAA : SA ⊆ A := fun x hx => (hSA0 hx).1
  have hAAt : ∀ a ∈ A, algebraMap K L a ∈ At := fun a ha => by
    rw [← SetLike.mem_coe, hAt]; exact algebraMap_mem_integralClosureInField' A ha
  have hSA0span : ∀ x ∈ SA0, x ∈ spanIn A SA := fun x hx => by
    rw [hSAspan]; exact Submodule.subset_span hx
  have hnorm : ∀ t ∈ Jt, Algebra.norm K t ∈ SA0 := fun t ht =>
    ⟨norm_mem_of_coe_eq_integralClosureInField hA hAt (mem_of_mem_span_of_subset hGA ht), algebraMap_norm_mem_span_pow_card hAt hG ht⟩
  obtain ⟨f0, hf0SA, hf00⟩ : ∃ f ∈ SA, f ≠ 0 := by
    obtain ⟨g, hgG, hg0⟩ := hG0
    have hN := hSA0span _ (hnorm g (Submodule.subset_span hgG))
    have hN0 : Algebra.norm K g ≠ 0 := Algebra.norm_ne_zero_iff.2 hg0
    by_contra hcon
    push_neg at hcon
    have hle : Submodule.span A SA ≤ ⊥ := by
      rw [Submodule.span_le]; intro x hx; rw [SetLike.mem_coe, Submodule.mem_bot]; exact hcon x hx
    exact hN0 (by have := hle hN; rwa [Submodule.mem_bot] at this)
  refine ⟨SA, hSAf, hSAA, ⟨f0, hf0SA, hf00⟩, ?_, ?_, fun f hf => (hSA0 hf).2,
    fun t ht => hSA0span _ (hnorm t ht)⟩
  ·
    have hAtc : IsAffineChart At := isChart_of_coe_eq_integralClosureInField hA At hAt
    set W : Model k L := spec At
    have hWv : IsNormalVariety W := (ChartProperties.normalVarietyProperties k).spec_var hAtc
    let I : IdealSheaf k L := fun R => spanIn R G
    let I' : IdealSheaf k L := fun R => spanIn R (algebraMap K L '' SA)
    have hSAtAt : algebraMap K L '' SA ⊆ At := by rintro _ ⟨x, hx, rfl⟩; exact hAAt x (hSAA hx)
    have hI : IsCoherentIdeal W I := (ChartProperties.idealSheafAxioms k).loc fun R hR =>
      ⟨At, G, hAtc, hR, ⟨hGA, fun _ _ => rfl⟩, hG0⟩
    have hI' : IsCoherentIdeal W I' := (ChartProperties.idealSheafAxioms k).loc fun R hR =>
      ⟨At, algebraMap K L '' SA, hAtc, hR, ⟨hSAtAt, fun _ _ => rfl⟩,
        ⟨algebraMap K L f0, ⟨f0, hf0SA, rfl⟩, (_root_.map_ne_zero _).2 hf00⟩⟩
    have hIn : IsCoherentIdeal W (powIdeal I n) := ((ChartProperties.idealSheafAxioms k).ops hI hI).2.2.1 n
    have hpow : normalizedBlowup W (powIdeal I n) = normalizedBlowup W I := (ChartProperties.normalizedBlowupProperties k).pow hWv hI hnpos
    rw [← hpow]
    refine (ChartProperties.normalizedBlowupProperties k).icl hWv hI' hIn fun R hR => ?_
    have hAtR : At ≤ R := Localizations.le_of_mem_spec hR
    have hX : (powIdeal I n R : Set L) = (Submodule.span R (G ^ n) : Set L) := by
      show ((Submodule.span R (spanIn R G) ^ n : Submodule R L) : Set L) = _
      rw [spanIn, Submodule.span_eq, Submodule.span_pow]
    have hic := (ChartProperties.integralClosureAxioms k)
    have h1 : algebraMap K L '' SA ⊆ powIdeal I n R := by
      rintro _ ⟨x, hx, rfl⟩
      have hx0 := (hSA0 hx).2
      rw [hX]
      change algebraMap K L x ∈ (Jt ^ n : Submodule At L) at hx0
      rw [Submodule.span_pow] at hx0
      exact Localizations.mem_span_of_le hAtR hx0
    have h2 : powIdeal I n R ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (algebraMap K L '' SA) := by
      intro y hy
      rw [hX] at hy
      refine (hic.val).2 fun O hO hRO => ?_
      obtain ⟨t, ht, hG'⟩ := exists_mem_span_pow_card_mem_spanIn_norm (K := K) At hGf hG0 hG O hO
      have hNO : algebraMap K L (Algebra.norm K t) ∈ spanIn O (algebraMap K L '' SA) :=
        algebraMap_mem_spanIn_image (fun a ha => hRO (hAtR (hAAt a ha))) (hSA0span _ (hnorm t ht))
      have hyO := Localizations.mem_span_of_le hRO hy
      change y ∈ Submodule.span O (algebraMap K L '' SA)
      refine (Submodule.span_le.2 fun x hx => ?_) hyO
      have := hG' x hx
      change x ∈ Submodule.span O {algebraMap K L (Algebra.norm K t)} at this
      exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 hNO)) this
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal R (I' R) = Desingularization.LogRegularModels.integralClosureIdeal R (algebraMap K L '' SA) := (hic.span).2.1
    rw [e1]
    refine Set.Subset.antisymm (hic.mono le_rfl (fun y hy => ?_)) (hic.mono le_rfl h2)
    exact (hic.span).2.2.1 (Submodule.subset_span (h1 hy))
  · intro f hf
    apply hSA0span
    refine ⟨Subalgebra.prod_mem A fun i _ => (hf i).1, ?_⟩
    rw [_root_.map_prod]
    have := prod_mem_submodule_pow_card Jt Finset.univ (fun i => algebraMap K L (f i)) fun i _ => (hf i).2
    rwa [Finset.card_univ, Fintype.card_fin] at this

section Key
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem exists_mem_span_norm_div_pow_isUnitIn [CharZero k] [FiniteDimensional K L] [IsGalois K L]
    (At : Subalgebra k L) {G : Set L} (hGf : G.Finite) (hG : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G)
    (O : Subalgebra k L) [IsLocalRing O] {g0 : L} (hg0G : g0 ∈ G) (hg00 : g0 ≠ 0)
    (hdivO : ∀ x ∈ G, x / g0 ∈ O) :
    ∃ t : L, t ∈ Submodule.span At G ∧
      IsUnitIn O (algebraMap K L (Algebra.norm K t) / g0 ^ Fintype.card (L ≃ₐ[K] L)) := by
  classical
  have : Infinite k := CharZero.infinite k
  obtain ⟨m, e, he⟩ := hGf.fin_embedding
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
  refine ⟨t, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ => ?_
    have : e i * cl ^ (i : ℕ) = (⟨cl ^ (i : ℕ), pow_mem (Subalgebra.algebraMap_mem At c) _⟩ : At) • e i := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (heG i))
  · have hN : algebraMap K L (Algebra.norm K t) = ∏ σ : L ≃ₐ[K] L, σ t := Algebra.norm_eq_prod_automorphisms K t
    have hq : algebraMap K L (Algebra.norm K t) / g0 ^ Fintype.card (L ≃ₐ[K] L) =
        ∏ σ : L ≃ₐ[K] L, ∑ i, u σ i * cl ^ (i : ℕ) := by
      rw [hN, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [hσt σ, mul_div_cancel_left₀ _ hg00]
    rw [hq]
    refine ⟨O.prod_mem fun σ _ => (hc σ).1, Finset.prod_ne_zero_iff.2 fun σ _ => (hc σ).2.1, ?_⟩
    rw [← Finset.prod_inv_distrib]; exact O.prod_mem fun σ _ => (hc σ).2.2

end Key

end Foliation.AllRanks.Local.FrameFreeCharts
