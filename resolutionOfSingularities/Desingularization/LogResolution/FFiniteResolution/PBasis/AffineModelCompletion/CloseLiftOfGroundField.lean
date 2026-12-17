import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.ApproximateRingHom
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

def ExistsCloseLiftOfGroundField : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      (∀ i, (τ₁ i : Ω) ∈ A₁) → (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ ∈ A₂, 0 < w ζ → w ζ < 1 → ∀ δ : ℝ≥0, 0 < δ →
    ∃ A₂' : Subalgebra κ₂ Ω, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂' ∧ A₂ ≤ A₂' ∧
      ∃ ψ : κ₁ →+* Ω, (∀ a, ψ a ∈ adicSeriesSet w A₂' ζ) ∧ ∀ a : κ₁, w (ψ a - a) ≤ δ

theorem existsApproxRingHomModPow_of_existsCloseLiftOfGroundField (hK : ExistsCloseLiftOfGroundField.{u} p) : ExistsApproxRingHomModPow.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1 j hj0 hj
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hζne : ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ0; exact lt_irrefl _ hζ0
  have hwj : 0 < w (j : Ω) := (Valuation.pos_iff w).2 (fun h => hj0 (Subtype.ext h))
  obtain ⟨m0, hm0⟩ := NNReal.exists_pow_lt_of_lt_one hwj hζ1
  have hm : w ζ ^ (m0 + 1) < w (j : Ω) :=
    lt_of_le_of_lt (pow_le_pow_right_of_le_one' hζ1.le (Nat.le_succ m0)) hm0
  set m := m0 + 1 with hmdef
  set M := 3 * p * m with hMdef
  have hpm : m ≤ p * m := Nat.le_mul_of_pos_left m (by omega)
  have h3 : 3 * p * m = 3 * (p * m) := by ring
  have hmp : m * p = p * m := Nat.mul_comm _ _
  set E := M + m * p + 1 with hEdef
  set ε : ℝ≥0 := w ζ ^ E with hεdef
  have hε0 : 0 < ε := pow_pos hζ0 _
  have hεM : ε ≤ w ζ ^ M := pow_le_pow_right_of_le_one' hζ1.le (by omega)
  have hεm : ε < w ζ ^ m := pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 (by omega)
  have hε1 : ε ≤ 1 := pow_le_one₀ (zero_le) hζ1.le
  have hεp : ε ^ (p - 1) < w ζ ^ (m * p) := by
    rw [hεdef, ← pow_mul]
    refine pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 ?_
    have : E ≤ E * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨baseAlgebra, hA0, hA20, ψ, hψS, hψc⟩ := hK Ω w hc κ₁ L₁ κ₂ L₂ hC τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ
    hnn hφ A₁ A₂ hA₁ hA₂ hτ1 hτ2 hDA ζ hζ hζ0 hζ1 ε hε0
  obtain ⟨t, ht⟩ := hA₁.1
  set t' : Finset Ω := t ∪ Finset.univ.image (fun i => (τ₁ i : Ω)) with ht'def
  have ht'A : ∀ x ∈ t', x ∈ A₁ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rw [← ht]; exact Algebra.subset_adjoin h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hτ1 i
  have hAL : ∀ a ∈ A₁, a ∈ L₁ := fun a ha => (hA₁.2.2 a).2 ⟨a, ha, 1, A₁.one_mem, by simp⟩
  have hcl : InValuationClosure w (L₁ : Set Ω) (L₂ : Set Ω) := hC.1.1.2.2.2.2.1
  have happ : ∀ x : t', ∃ y, y ∈ L₂ ∧ w ((x : Ω) - y) ≤ ε ∧ ((x : Ω) ∈ L₂ → y = x) := by
    intro x
    by_cases h : (x : Ω) ∈ L₂
    · exact ⟨x, h, by simp, fun _ => rfl⟩
    · obtain ⟨b, hb, hbw⟩ := hcl x (hAL _ (ht'A _ x.2)) ε hε0
      exact ⟨b, hb, hbw.le, fun h' => absurd h' h⟩
  choose y hyL hyw hyx using happ
  have hx1 : ∀ x : t', w (x : Ω) ≤ 1 := fun x => hA₁.2.1 _ (ht'A _ x.2)
  have hy1 : ∀ x : t', w (y x) ≤ 1 := by
    intro x
    have : y x = (x : Ω) - ((x : Ω) - y x) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le (hx1 x) ((hyw x).trans hε1))
  set A1 : Subalgebra κ₂ Ω := baseAlgebra ⊔ Algebra.adjoin κ₂ ((Finset.univ.image y : Finset Ω) : Set Ω) with hA1def
  have hA1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A1 := isAffineModel_sup_adjoin w hA0 _ (by
    intro z hz; obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨hyL x, hy1 x⟩)
  have h01 : baseAlgebra ≤ A1 := le_sup_left
  have hyA1 : ∀ x, y x ∈ A1 := fun x =>
    (le_sup_right : _ ≤ A1) (Algebra.subset_adjoin (by simp))
  have hζ1' : ζ ∈ A1 := h01 (hA20 hζ)
  let xg : t' → Ω := fun x => x
  have hrange : (MvPolynomial.aeval (R := κ₁) xg).range = A₁ := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ht'A _ x.2)
    · rw [← ht]; exact Algebra.adjoin_mono (fun z hz => ⟨⟨z, Finset.mem_union_left _ hz⟩, rfl⟩)
  have hmemA : ∀ P, MvPolynomial.aeval (R := κ₁) xg P ∈ A₁ := fun P => hrange ▸ ⟨P, rfl⟩
  let aevA : MvPolynomial t' κ₁ →+* A₁ :=
    ((MvPolynomial.aeval (R := κ₁) xg).codRestrict A₁ hmemA).toRingHom
  have haevA : ∀ P, ((aevA P : A₁) : Ω) = MvPolynomial.aeval (R := κ₁) xg P := fun P => rfl
  have hsurj : Function.Surjective aevA := by
    intro a
    have : (a : Ω) ∈ (MvPolynomial.aeval (R := κ₁) xg).range := hrange ▸ a.2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, Subtype.ext (by rw [haevA]; exact hP)⟩
  obtain ⟨S, hS⟩ : (RingHom.ker aevA).FG := IsNoetherian.noetherian _
  let E0 : MvPolynomial t' κ₁ →+* Ω := MvPolynomial.eval₂Hom ψ y
  have hψ1 : ∀ c, w (ψ c) ≤ 1 := fun c => valuation_le_one_of_mem_adicSeriesSet w (hψS c)
  have hk1 : ∀ c : κ₁, w (algebraMap κ₁ Ω c) ≤ 1 := fun c => hA₁.2.1 _ (A₁.algebraMap_mem c)
  have hclose : ∀ P, w (E0 P) ≤ 1 ∧ w (E0 P - ((aevA P : A₁) : Ω)) ≤ ε := by
    intro P
    have h := eval₂_le_one_and_sub_le_of_close w ψ (algebraMap κ₁ Ω) y xg ε hψ1 hk1 hy1 hx1 (fun c => hψc c)
      (fun x => by rw [← Valuation.map_neg, neg_sub]; exact hyw x) P
    refine ⟨h.1, ?_⟩
    rw [haevA, MvPolynomial.aeval_def]; exact h.2.2
  have hE0S : ∀ (B : Subalgebra κ₂ Ω) (hB : ∀ f ∈ B, w f ≤ 1) (hζB : ζ ∈ B), A1 ≤ B →
      ∀ P, E0 P ∈ adicSeriesSubring w B hB ζ hζB := by
    intro B hB hζB hle P
    refine MvPolynomial.eval₂_mem (fun i _ => adicSeriesSet_mono w (h01.trans hle) (hψS _)) (fun x => ?_)
    exact mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w (hle (hyA1 x)))
  have hB1 := hA1.2.1
  have hrel : ∀ f ∈ S, ∃ g ∈ A1, ∃ h ∈ A1, w h = 1 ∧ w g ≤ w ζ ^ M ∧ ∃ x' ∈ adicSeriesSet w A1 ζ,
      E0 f = g / h + ζ ^ M * x' := by
    intro f hf
    have hker : f ∈ RingHom.ker aevA := hS ▸ Ideal.subset_span hf
    have h0 : ((aevA f : A₁) : Ω) = 0 := by rw [RingHom.mem_ker.1 hker]; rfl
    have hw : w (E0 f) ≤ ε := by have := (hclose f).2; rwa [h0, sub_zero] at this
    obtain ⟨c, ⟨g, hg, h, hh, hwh, rfl⟩, x', hx', e⟩ := exists_eq_add_pow_mul_of_mem_adicSeriesSet w hζ1' hζ0 (hE0S A1 hB1 hζ1' le_rfl f) M
    refine ⟨g, hg, h, hh, hwh, ?_, x', hx', e⟩
    have hgw : w (g / h) = w g := by rw [map_div₀, hwh, div_one]
    rw [← hgw]
    have : g / h = E0 f - ζ ^ M * x' := by rw [e]; ring
    rw [this]
    refine (w.map_sub _ _).trans (max_le (hw.trans hεM) ?_)
    rw [map_mul, map_pow]
    calc w ζ ^ M * w x' ≤ w ζ ^ M * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w hx') (zero_le)
      _ = _ := mul_one _
  choose! gR hgR hR hhR hwhR hwgR xR hxR heR using hrel
  obtain ⟨Pj, hPj⟩ := hsurj j
  set J := E0 Pj with hJdef
  have hJw : w J = w (j : Ω) := by
    have h := (hclose Pj).2
    rw [hPj] at h
    have hlt : w (J - j) < w (j : Ω) := lt_of_le_of_lt h (lt_trans hεm hm)
    have : J = (J - j) + j := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ hlt]
  obtain ⟨cj, ⟨gj, hgj, hj', hhj, hwhj, rfl⟩, xj, hxj, ej⟩ :=
    exists_eq_add_pow_mul_of_mem_adicSeriesSet w hζ1' hζ0 (hE0S A1 hB1 hζ1' le_rfl Pj) (m + 1)
  have hsmall : w (ζ ^ (m + 1) * xj) < w (j : Ω) := by
    rw [map_mul, map_pow]
    calc w ζ ^ (m + 1) * w xj ≤ w ζ ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w hxj) (zero_le)
      _ = w ζ ^ (m + 1) := mul_one _
      _ ≤ w ζ ^ m := pow_le_pow_right_of_le_one' hζ1.le (Nat.le_succ m)
      _ < _ := hm
  have hgjw : w gj = w (j : Ω) := by
    have : gj / hj' = J - ζ ^ (m + 1) * xj := by rw [hJdef, ej]; ring
    have h2 := congrArg w this
    rw [map_div₀, hwhj, div_one, Valuation.map_sub_eq_of_lt_left _ (by rw [hJw]; exact hsmall), hJw] at h2
    exact h2
  have hgj0 : gj ≠ 0 := fun h => by rw [h, map_zero] at hgjw; rw [← hgjw] at hwj; exact lt_irrefl _ hwj
  have hhj0 : hj' ≠ 0 := fun h => by rw [h, map_zero] at hwhj; exact zero_ne_one hwhj
  set eJ := ζ ^ m / gj with heJ
  have heJ1 : w eJ ≤ 1 := by
    rw [heJ, map_div₀, map_pow, hgjw]
    exact (div_le_one₀ hwj).2 hm.le
  have hA1L : ∀ z ∈ A1, z ∈ L₂ := fun z hz => (hA1.2.2 z).2 ⟨z, hz, 1, A1.one_mem, by simp⟩
  have hζL : ζ ∈ L₂ := hA1L ζ hζ1'
  set T : Finset Ω := S.image (fun f => gR f / ζ ^ M) ∪ {eJ} with hTdef
  have hT : ∀ z ∈ T, z ∈ L₂ ∧ w z ≤ 1 := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      refine ⟨div_mem (hA1L _ (hgR f hf)) (pow_mem hζL M), ?_⟩
      rw [map_div₀, map_pow]; exact (div_le_one₀ (pow_pos hζ0 M)).2 (hwgR f hf)
    · rw [Finset.mem_singleton.1 h]
      exact ⟨div_mem (pow_mem hζL m) (hA1L _ hgj), heJ1⟩
  set A' : Subalgebra κ₂ Ω := A1 ⊔ Algebra.adjoin κ₂ (T : Set Ω) with hA'def
  have hA' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A' := isAffineModel_sup_adjoin w hA1 T hT
  have h1' : A1 ≤ A' := le_sup_left
  have hTA : ∀ z ∈ T, z ∈ A' := fun z hz => (le_sup_right : _ ≤ A') (Algebra.subset_adjoin hz)
  have hle : A₂ ≤ A' := hA20.trans (h01.trans h1')
  have hB' := hA'.2.1
  have hζ' : ζ ∈ A' := hle hζ
  let E0S : MvPolynomial t' κ₁ →+* adicSeriesSubring w A' hA'.2.1 ζ (hle hζ) :=
    E0.codRestrict _ (hE0S A' hA'.2.1 (hle hζ) h1')
  have hE0Sv : ∀ P, ((E0S P : adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)) : Ω) = E0 P := fun P => rfl
  let gq := (Ideal.Quotient.mk (Ideal.span {adicParameter w A' hA'.2.1 (hle hζ) ^ M})).comp E0S
  have hker : RingHom.ker aevA ≤ RingHom.ker gq := by
    rw [← hS, Ideal.span_le]
    intro f hf
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton']
    have hmem : gR f / ζ ^ M / hR f + xR f ∈ adicSeriesSet w A' ζ := by
      refine add_mem_adicSeriesSet w (mem_adicSeriesSet_of_mem_centerLocalization w hB' ⟨_, hTA _ ?_, hR f, h1' (hhR f hf), hwhR f hf, rfl⟩)
        (adicSeriesSet_mono w h1' (hxR f hf))
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    have hh0 : hR f ≠ 0 := fun h => by have := hwhR f hf; rw [h, map_zero] at this; exact zero_ne_one this
    show (gR f / ζ ^ M / hR f + xR f) * ζ ^ M = E0 f
    rw [heR f hf]
    field_simp
  let φ₀ := aevA.liftOfSurjective hsurj ⟨gq, hker⟩
  have hφ₀ : ∀ P, φ₀ (aevA P) = Ideal.Quotient.mk _ (E0S P) := fun P =>
    RingHom.liftOfSurjective_comp_apply aevA hsurj ⟨gq, hker⟩ P
  refine ⟨A', hA', hle, m, M, by omega, le_rfl, φ₀, ?_, ?_, ε, hεp, ?_⟩
  · intro i c hc'
    have hxi : (τ₁ i : Ω) ∈ t' := Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    have hX : aevA (MvPolynomial.X ⟨_, hxi⟩) = ⟨(τ₁ i : Ω), hτ1 i⟩ :=
      Subtype.ext (by rw [haevA, MvPolynomial.aeval_X])
    rw [← hX, hφ₀]
    congr 1
    apply Subtype.ext
    rw [hE0Sv, hc']
    show (τ₁ i : Ω) = MvPolynomial.eval₂ ψ y (MvPolynomial.X ⟨_, hxi⟩)
    rw [MvPolynomial.eval₂_X, hyx _ (by rw [(hτ i).1]; exact (τ₂ i).2)]
  · have hJ0 : J ≠ 0 := fun h => by rw [h, map_zero] at hJw; rw [← hJw] at hwj; exact lt_irrefl _ hwj
    set u := 1 + (ζ * eJ * hj') * xj with hudef
    have hcen : ζ * eJ * hj' ∈ A' := A'.mul_mem (A'.mul_mem hζ' (hTA _ (Finset.mem_union_right _ (by simp))))
      (h1' hhj)
    have hu : u ∈ adicSeriesSet w A' ζ :=
      add_mem_adicSeriesSet w (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w A'.one_mem))
        (mul_mem_adicSeriesSet w hB' hζ' (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w hcen)) (adicSeriesSet_mono w h1' hxj))
    have hlt : w ((ζ * eJ * hj') * xj) < 1 := by
      rw [map_mul, map_mul, map_mul, hwhj, mul_one]
      calc w ζ * w eJ * w xj ≤ w ζ * 1 * 1 :=
            mul_le_mul' (mul_le_mul_of_nonneg_left heJ1 (zero_le)) (valuation_le_one_of_mem_adicSeriesSet w (adicSeriesSet_mono w h1' hxj))
        _ < 1 := by rw [mul_one, mul_one]; exact hζ1
    have hu1 : w u = 1 := by
      rw [hudef, add_comm, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]
    have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
    have huinv := inv_mem_adicSeriesSet w hB' hζ' hζ0 hζ1 hu hu1
    have hJu : J = gj / hj' * u := by
      rw [hJdef, ej, hudef, heJ]; field_simp; ring
    have hq : ζ ^ m / J = eJ * hj' * u⁻¹ := by
      rw [hJu, heJ]; field_simp
    have hqS : ζ ^ m / J ∈ adicSeriesSet w A' ζ := by
      rw [hq]
      exact mul_mem_adicSeriesSet w hB' hζ' (mul_mem_adicSeriesSet w hB' hζ'
        (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w (hTA _ (Finset.mem_union_right _ (by simp)))))
        (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w (h1' hhj)))) huinv
    refine ⟨E0S Pj, by rw [← hPj, hφ₀], ⟨⟨_, hqS⟩, Subtype.ext ?_⟩⟩
    show ζ ^ m = J * (ζ ^ m / J)
    field_simp
  · intro a
    obtain ⟨P, rfl⟩ := hsurj a
    exact ⟨E0S P, (hφ₀ P).symm, (hclose P).2⟩

theorem existsApproxRingHomToSeries_of_existsCloseLiftOfGroundField (hK : ExistsCloseLiftOfGroundField.{u} p) : ExistsApproxRingHomToSeries.{u} p := existsApproxRingHomToSeries_of_existsApproxRingHomModPow p (existsApproxRingHomModPow_of_existsCloseLiftOfGroundField p hK)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow
