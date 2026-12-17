import Foliation.AllRanks.Global.InvariantIdeals.EtaleLogDerivationFreeness
import Foliation.AllRanks.Global.InvariantIdeals.LatticeUnderFiniteExtension
import Foliation.Curves.GaloisCharts.DivisorialValuationRestriction
import Foliation.AllRanks.Global.Stages.NormalizationEtaleBaseChange

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification
open Statement.RationalCharts
open Statement.CompleteModels

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section OSpanLemmas

theorem zero_mem_derivationSpan' (O : Set E) (S : Set (Derivation k E E)) : (0 : Derivation k E E) ∈ derivationSpan O S :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

theorem add_mem_derivationSpan (O : Set E) (S : Set (Derivation k E E)) {θ₁ θ₂ : Derivation k E E}
    (h₁ : θ₁ ∈ derivationSpan O S) (h₂ : θ₂ ∈ derivationSpan O S) : θ₁ + θ₂ ∈ derivationSpan O S := by
  obtain ⟨n, c, δ, hc, hδ, rfl⟩ := h₁
  obtain ⟨m, d, η, hd, hη, rfl⟩ := h₂
  refine ⟨n + m, Fin.append c d, Fin.append δ η, fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hc j
    · rw [Fin.append_right]; exact hd j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hδ j
    · rw [Fin.append_right]; exact hη j
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

theorem smul_mem_derivationSpan (O : Set E) (S : Set (Derivation k E E)) (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O)
    {a : E} (ha : a ∈ O) {θ : Derivation k E E} (h : θ ∈ derivationSpan O S) : a • θ ∈ derivationSpan O S := by
  obtain ⟨n, c, δ, hc, hδ, rfl⟩ := h
  refine ⟨n, fun i => a * c i, δ, fun i => hmul a ha (c i) (hc i), hδ, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul]

theorem derivationSpan_derivationSpan_subset (O O' : Set E) (S S' : Set (Derivation k E E)) (hO : O' ⊆ O)
    (hmul : ∀ a ∈ O, ∀ b ∈ O, a * b ∈ O) (hSS' : S ⊆ S') : derivationSpan O (derivationSpan O' S) ⊆ derivationSpan O S' := by
  rintro θ ⟨n, c, η, hc, hη, rfl⟩
  have hterm : ∀ i, c i • η i ∈ derivationSpan O S' := by
    intro i
    obtain ⟨m, d, δ, hd, hδ, he⟩ := hη i
    refine ⟨m, fun j => c i * d j, δ, fun j => hmul _ (hc i) _ (hO (hd j)), fun j => hSS' (hδ j), ?_⟩
    rw [he, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [smul_smul]
  exact Finset.sum_induction _ (fun θ => θ ∈ derivationSpan O S') (fun _ _ h₁ h₂ => add_mem_derivationSpan O S' h₁ h₂)
    (zero_mem_derivationSpan' O S') (fun i _ => hterm i)

theorem derivationSpan_mono (O : Set E) {S S' : Set (Derivation k E E)} (h : S ⊆ S') : derivationSpan O S ⊆ derivationSpan O S' := by
  rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
  exact ⟨n, c, δ, hc, fun i => h (hδ i), rfl⟩

end OSpanLemmas

theorem mul_mem_valuationRingIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) :
    ∀ a ∈ valuationRingIn K' μ, ∀ b ∈ valuationRingIn K' μ, a * b ∈ valuationRingIn K' μ := by
  rintro a ⟨ha, hav⟩ b ⟨hb, hbv⟩
  refine ⟨K'.mul_mem ha hb, ?_⟩
  have : (⟨a * b, K'.mul_mem ha hb⟩ : K') = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, AddValuation.map_mul]
  exact add_nonneg hav hbv

theorem nonneg_of_nsmul_nonneg_withTop {e : ℕ} (he : 0 < e) {a : WithTop ℤ} (h : 0 ≤ e • a) : 0 ≤ a := by
  cases a with
  | top => exact le_top
  | coe n =>
    rw [← WithTop.coe_nsmul] at h
    have h' : (0 : ℤ) ≤ e • n := by exact_mod_cast h
    rw [nsmul_eq_mul] at h'
    have he' : (0 : ℤ) < e := by exact_mod_cast he
    have hn : (0 : ℤ) ≤ n := by
      by_contra hn
      push Not at hn
      nlinarith
    exact_mod_cast hn

theorem pos_of_nsmul_pos_withTop {e : ℕ} (he : 0 < e) {a : WithTop ℤ} (h : 0 < e • a) : 0 < a := by
  cases a with
  | top => exact WithTop.coe_lt_top 0
  | coe n =>
    rw [← WithTop.coe_nsmul] at h
    have h' : (0 : ℤ) < e • n := by exact_mod_cast h
    rw [nsmul_eq_mul] at h'
    have he' : (0 : ℤ) < e := by exact_mod_cast he
    have hn : (0 : ℤ) < n := by
      by_contra hn
      push Not at hn
      nlinarith
    exact_mod_cast hn

theorem isIntegral_of_isAlgebraic_of_le (K L : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKL : K ≤ L) (x : E) :
    IsIntegral L x :=
  IsIntegral.map_of_comp_eq (IntermediateField.inclusion hKL).toRingHom (RingHom.id E) rfl
    (hK.isAlgebraic x).isIntegral

theorem top_fg_fractionFieldIn (C : Subalgebra k E) (hfg : C.FG) (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) :
    (⊤ : IntermediateField k (fractionFieldIn C)).FG := by
  have hch := isChart_chartInFraction C hfg hnorm
  obtain ⟨t, ht⟩ := hch.1
  refine ⟨t, eq_top_iff.2 (fun x _ => ?_)⟩
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hch.2.1 x
  have hle : chartInFraction C ≤ (IntermediateField.adjoin k (t : Set (fractionFieldIn C))).toSubalgebra := by
    rw [← ht]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
  exact (IntermediateField.adjoin k (t : Set (fractionFieldIn C))).div_mem (hle ha) (hle hb)

theorem latticesInValuationSpans_of_le [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (C C' : Subalgebra k E) (P : Set E)
    (hCC' : C ≤ C') (hfg : C.FG) (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (hKC : K ≤ fractionFieldIn C)
    (hP : P ⊆ C) (hPG2 : LatticesInValuationSpans K F C P) (hT : foliationLogDerivationExtensions K F C P ⊆ foliationLogDerivationExtensions K F C' P) : LatticesInValuationSpans K F C' P := by
  intro μ hμ
  have hfr : fractionFieldIn C ≤ fractionFieldIn C' := fractionFieldIn_le_of_le hCC'
  have hμdiv := hμ.1
  letI : Algebra (fractionFieldIn C) (fractionFieldIn C') := (IntermediateField.inclusion hfr).toRingHom.toAlgebra
  haveI : IsScalarTower k (fractionFieldIn C) (fractionFieldIn C') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (fractionFieldIn C) (fractionFieldIn C') := by
    obtain ⟨A'', ⟨t'', ht''⟩, _, hfr'', -⟩ := hμdiv.2.2
    let ι : fractionFieldIn C' →ₐ[fractionFieldIn C] E :=
      { toRingHom := ((fractionFieldIn C').val : fractionFieldIn C' →+* E)
        commutes' := fun _ => rfl }
    have hint : ∀ x ∈ (t'' : Set (fractionFieldIn C')), IsIntegral (fractionFieldIn C) x := by
      intro x _
      have h1 : IsIntegral (fractionFieldIn C) (ι x) := isIntegral_of_isAlgebraic_of_le K (fractionFieldIn C) hK hKC (x : E)
      exact (isIntegral_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 h1
    haveI : FiniteDimensional (fractionFieldIn C) (IntermediateField.adjoin (fractionFieldIn C) (t'' : Set (fractionFieldIn C'))) :=
      IntermediateField.finiteDimensional_adjoin hint
    have htop : IntermediateField.adjoin (fractionFieldIn C) (t'' : Set (fractionFieldIn C')) = ⊤ := by
      refine eq_top_iff.2 (fun x _ => ?_)
      obtain ⟨p, hp, q, hq, _, rfl⟩ := hfr'' x
      have hle : A'' ≤ (IntermediateField.adjoin (fractionFieldIn C)
          (t'' : Set (fractionFieldIn C'))).toSubalgebra.restrictScalars k := by
        rw [← ht'', Algebra.adjoin_le_iff]
        intro z hz
        exact IntermediateField.subset_adjoin (fractionFieldIn C) _ hz
      exact (IntermediateField.adjoin (fractionFieldIn C) (t'' : Set (fractionFieldIn C'))).div_mem (hle hp) (hle hq)
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := fractionFieldIn C) (E := fractionFieldIn C')).toLinearEquiv.finiteDimensional
  have hKfg := top_fg_fractionFieldIn C hfg hnorm
  obtain ⟨e, he, ν₀, hdiv₀, hspec⟩ := Curves.GaloisCharts.exists_divisorial_restrict_eq_nsmul hKfg μ hμdiv
  have hval : ∀ (w : E) (hw1 : w ∈ fractionFieldIn C) (hw2 : w ∈ fractionFieldIn C'), μ ⟨w, hw2⟩ = e • ν₀ ⟨w, hw1⟩ :=
    fun w hw1 _ => hspec ⟨w, hw1⟩
  have hO : valuationRingIn (fractionFieldIn C) ν₀ ⊆ valuationRingIn (fractionFieldIn C') μ := by
    rintro w ⟨hw, hv⟩
    refine ⟨hfr hw, ?_⟩
    rw [hval w hw (hfr hw)]
    exact nsmul_nonneg hv e
  have hcent : IsDivisorialCenteredOver (fractionFieldIn C) C P ν₀ := by
    refine ⟨hdiv₀, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h2, hv⟩ := hμ.2.1 x (hCC' hx)
      have h1 : x ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C hx
      refine ⟨h1, nonneg_of_nsmul_nonneg_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
    · obtain ⟨h2, hv⟩ := hμ.2.2 x hx
      have h1 : x ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C (hP hx)
      refine ⟨h1, pos_of_nsmul_pos_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
  have hL := (lmu_finiteExtension k E K hK F (fractionFieldIn C) (fractionFieldIn C') hKC hfr ν₀ μ hdiv₀ hμdiv
    ⟨e, he, fun x => hspec x⟩).1
  intro θ hθ
  rw [hL] at hθ
  exact derivationSpan_derivationSpan_subset _ _ _ _ hO (mul_mem_valuationRingIn (fractionFieldIn C') μ) hT
    (derivationSpan_mono _ (hPG2 ν₀ hcent) hθ)

theorem base_le_of_isAdmissibleCover {A A₁ : Subalgebra k E} {P : Set E} (h₁ : IsAdmissibleCover A A₁ P) : A ≤ A₁ := by
  obtain ⟨-, L₁, hL₁, -, rfl, -⟩ := h₁
  exact le_normalizationIn A L₁ hL₁

theorem etaleBaseChangeGoodCover_unfolded : ∀ (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E), Algebra.IsAlgebraic K E → ∀ F : Submodule K (Derivation k K K),
  ∀ (A A₁ : Subalgebra k E) (P : Set E), A.FG → K ≤ fractionFieldIn A → P ⊆ A → (∃ f ∈ P, f ≠ 0) →
    IsGoodAdmissibleCover K F A A₁ P →
  ∀ A' : Subalgebra k E, IsEtaleOver A A' → IsIntegrallyClosed A' →
    IsEtaleOver A₁ (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) ∧ IsGoodAdmissibleCover K F A' (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P ∧
    foliationLogDerivationExtensions K F (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁)) P =
      derivationSpan (normalizationIn A' (fractionFieldIn A' ⊔ fractionFieldIn A₁) : Set E) (foliationLogDerivationExtensions K F A₁ P) := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood A' hA' hA'n
  obtain ⟨het, hadm'⟩ := Stages.EtaleBaseChange.normEtBCSt (k := k) (E := E) inferInstance A A' A₁ P hA hPA hgood.1 hA' hA'n
  obtain ⟨hfg₁, hnorm₁⟩ := admissibleCover_fg_integrallyClosed hA hgood.1
  have hKA₁ : K ≤ fractionFieldIn A₁ := hKA.trans (fractionFieldIn_le_of_le (base_le_of_isAdmissibleCover hgood.1))
  have hPA₁ : P ⊆ A₁ := fun x hx => base_le_of_isAdmissibleCover hgood.1 (hPA hx)
  have hstep := foliationLogDerivationExtensions_etale_eq_span K hK F A₁ _ P hfg₁ hKA₁ hPA₁ het
  refine ⟨het, ⟨hadm', (foliationLogDerivations_etale_free_projective K hK F A₁ _ P hfg₁ hKA₁ hPA₁ het).1 _ hgood.2.1, ?_⟩, hstep⟩
  exact latticesInValuationSpans_of_le K hK F A₁ _ P het.1 hfg₁ hnorm₁ hKA₁ hPA₁ hgood.2.2
    (fun θ hθ => foliationLogDerivationExtensions_subset_of_isEtaleOver K F A₁ _ P hPA₁ het θ hθ)

end Foliation.AllRanks.Global.InvariantIdeals
